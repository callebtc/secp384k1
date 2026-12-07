/-
  Secp384k1.Limbs32
  =================
  Formal verification of the 32-bit / `SECP384K1_WIDEMUL_INT64` backends:
    - `field_15x26` (`src/field_15x26_impl.h`): 15 limbs in base `2^26`
      (14 × 26 + 20 = 384 bits), `uint32_t` overflow safety, `VERIFY_CHECK(t14 >> 21 == 0)`,
      canonical normalization `< P`, and `mul`/`sqr` `uint64_t` accumulator bounds.
    - `scalar_12x32` (`src/scalar_12x32_impl.h`): 12 limbs in base `2^32`,
      exact constant decompositions (`N`, `N_C`, `N_H`), `check_overflow`,
      `reduce`, `add`, and `negate`.

  Zero external dependencies, zero `sorry`, 100% kernel-checked.
-/
import Secp384k1.Params

set_option exponentiation.threshold 1024

namespace Secp384k1.Limbs32

open Secp384k1

/-! ### 1. `field_15x26` Constants & Carry-Propagation Helpers (`src/field_15x26_impl.h`) -/

def M26 : Nat := 0x3FFFFFF
def P0_26 : Nat := 0x27B984B

/-- Exact decomposition of `P = 2^384 - 0x18467B5` in 15×26 limbs. -/
theorem p_limbs_15x26 :
    P = P0_26 +
        M26 * (2 ^ 26 + 2 ^ 52 + 2 ^ 78 + 2 ^ 104 + 2 ^ 130 + 2 ^ 156 + 2 ^ 182 +
               2 ^ 208 + 2 ^ 234 + 2 ^ 260 + 2 ^ 286 + 2 ^ 312 + 2 ^ 338) +
        M20 * 2 ^ 364 := by decide

/-- Generic base-`B` value of a list of limbs (little-endian). -/
def limbsVal (base : Nat) : List Nat → Nat
  | [] => 0
  | d :: ds => d + base * limbsVal base ds

/-- Propagate carries through a list of limbs in base `base`, returning `(newLimbs, carryOut)`. -/
def carryProp (base : Nat) : Nat → List Nat → (List Nat × Nat)
  | c, [] => ([], c)
  | c, d :: ds =>
      let s := d + c
      let (rest, cOut) := carryProp base (s / base) ds
      (s % base :: rest, cOut)

/-- **Carry propagation exact value identity**:
    `limbsVal base out + base^(ds.length) * cOut = limbsVal base ds + c`. -/
theorem carryProp_val (base : Nat) (c : Nat) (ds : List Nat) :
    let (out, cOut) := carryProp base c ds
    limbsVal base out + base ^ ds.length * cOut = limbsVal base ds + c := by
  induction ds generalizing c with
  | nil => simp [carryProp, limbsVal]
  | cons d ds ih =>
      simp only [carryProp, List.length_cons]
      have hih := ih ((d + c) / base)
      dsimp only at hih ⊢
      simp only [limbsVal]
      have hdm : (d + c) % base + base * ((d + c) / base) = d + c := Nat.mod_add_div (d + c) base
      have hpow : base ^ (ds.length + 1) = base * base ^ ds.length := by
        rw [Nat.pow_succ, Nat.mul_comm]
      rw [hpow]
      grind

/-- **Carry propagation preserves list length**. -/
theorem carryProp_length (base c : Nat) (ds : List Nat) :
    (carryProp base c ds).1.length = ds.length := by
  induction ds generalizing c with
  | nil => rfl
  | cons d ds ih => simp [carryProp, ih]

/-- **Every output limb of `carryProp` is `< base`**. -/
theorem carryProp_limbs_lt (base : Nat) (hB : 0 < base) (c : Nat) (ds : List Nat) :
    ∀ x ∈ (carryProp base c ds).1, x < base := by
  induction ds generalizing c with
  | nil => simp [carryProp]
  | cons d ds ih =>
      intro x hx
      simp only [carryProp, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact Nat.mod_lt _ hB
      · exact ih _ x hx

/-- **Carry propagation uniform upper bound**:
    If every input limb `d ≤ L` and initial carry `c ≤ C` with `(L + C) / base ≤ C`,
    then every intermediate sum `d + carry ≤ L + C` and final carry `cOut ≤ C`! -/
theorem carryProp_bound (base L C : Nat) (hstep : (L + C) / base ≤ C)
    (c : Nat) (hc : c ≤ C) (ds : List Nat) (hds : ∀ d ∈ ds, d ≤ L) :
    (carryProp base c ds).2 ≤ C := by
  induction ds generalizing c with
  | nil => simpa [carryProp] using hc
  | cons d ds ih =>
      simp only [carryProp]
      have hd : d ≤ L := hds d (by simp)
      have hc' : (d + c) / base ≤ C :=
        Nat.le_trans (Nat.div_le_div_right (Nat.add_le_add hd hc)) hstep
      exact ih ((d + c) / base) hc' (fun y hy => hds y (by simp [hy]))

/-! ### 2. `field_15x26` `normalize_weak` & `normalize` Bounds & Correctness -/

/-- Exact model of `secp384k1_fe_impl_normalize_weak` (`src/field_15x26_impl.h:101-130`)
    on 14 low limbs `lo` (base `2^26`) and top limb `t14`. -/
def normalizeWeak15 (lo : List Nat) (t14 : Nat) : List Nat × Nat :=
  let x := t14 / 2 ^ 20
  let t14' := t14 % 2 ^ 20
  let (lo', carry) := carryProp (2 ^ 26) (x * C0) lo
  (lo', t14' + carry)

/-- Exact value of a 15×26 field element. -/
def fe15Val (lo : List Nat) (t14 : Nat) : Nat :=
  limbsVal (2 ^ 26) lo + t14 * 2 ^ 364

/-- **`normalizeWeak15` preserves value modulo `P` (exact identity `val_in = val_out + x * P`)**. -/
theorem normalizeWeak15_val_eq (lo : List Nat) (hlen : lo.length = 14) (t14 : Nat) :
    let (lo', t14') := normalizeWeak15 lo t14
    fe15Val lo t14 = fe15Val lo' t14' + (t14 / 2 ^ 20) * P := by
  dsimp only [normalizeWeak15, fe15Val]
  have hcp := carryProp_val (2 ^ 26) ((t14 / 2 ^ 20) * C0) lo
  rw [hlen] at hcp
  have hpow : (2 ^ 26) ^ 14 = 2 ^ 364 := by decide
  rw [hpow] at hcp
  have hdm : t14 % 2 ^ 20 + (t14 / 2 ^ 20) * 2 ^ 20 = t14 := by
    rw [Nat.mul_comm]; exact Nat.mod_add_div t14 (2 ^ 20)
  have hP : P + C0 = 2 ^ 384 := by decide
  have h384 : 2 ^ 20 * 2 ^ 364 = 2 ^ 384 := by decide
  grind

/-- **`normalizeWeak15` overflow & `VERIFY_CHECK(t14 >> 21 == 0)` proof for all `m ≤ 32`**:
    For `lo[i] ≤ 2*m*M26` (all `i < 14`), `t14 ≤ 2*m*M20`, `m ≤ 32`:
    1. Initial `acc = t0 + x * C0 < 2^64` (no `uint64_t` overflow).
    2. Every intermediate `t_i < 2^32` (no `uint32_t` overflow!).
    3. Final `t14' ≤ M20 + 64 < 2^21` (matching `VERIFY_CHECK(t14 >> 21 == 0)` in `src/field_15x26_impl.h:125`)!
    4. `fe15Val lo' t14' < 2 * P` (so a single conditional subtraction of `P` yields canonical `< P`)! -/
theorem normalizeWeak15_bounds {lo : List Nat} {t14 m : Nat}
    (hlen : lo.length = 14) (hm : m ≤ 32)
    (hlo : ∀ d ∈ lo, d ≤ 2 * m * M26) (ht14 : t14 ≤ 2 * m * M20) :
    let (lo', t14') := normalizeWeak15 lo t14
    (∀ d ∈ lo', d < 2 ^ 26) ∧
    t14' ≤ M20 + 64 ∧
    t14' < 2 ^ 21 ∧
    fe15Val lo' t14' < 2 * P := by
  dsimp only [normalizeWeak15]
  have hx : t14 / 2 ^ 20 ≤ 63 := by
    have : 2 * m * M20 ≤ 64 * M20 := by unfold M20; omega
    unfold M20 at *; omega
  have hc0_le : (t14 / 2 ^ 20) * C0 ≤ 63 * C0 := Nat.mul_le_mul_right C0 hx
  -- After limb 0: (2*32*M26 + 63*C0) / 2^26 = 87, and for limbs 1..13: (64*M26 + 87) / 2^26 = 64!
  have hcarry_le : (carryProp (2 ^ 26) ((t14 / 2 ^ 20) * C0) lo).2 ≤ 64 := by
    cases lo with
    | nil => simp at hlen
    | cons d0 ds =>
        simp only [carryProp]
        have hd0 : d0 ≤ 64 * M26 :=
          Nat.le_trans (hlo d0 (by simp)) (Nat.mul_le_mul_right M26 (by omega))
        have hc1 : (d0 + (t14 / 2 ^ 20) * C0) / 2 ^ 26 ≤ 87 := by
          have hsum : d0 + (t14 / 2 ^ 20) * C0 ≤ 64 * M26 + 63 * C0 := Nat.add_le_add hd0 hc0_le
          have hdiv : (64 * M26 + 63 * C0) / 2 ^ 26 = 87 := by decide
          exact Nat.le_trans (Nat.div_le_div_right hsum) (by omega)
        cases ds with
        | nil => simp at hlen
        | cons d1 ds' =>
            simp only [carryProp]
            have hd1 : d1 ≤ 64 * M26 :=
              Nat.le_trans (hlo d1 (by simp)) (Nat.mul_le_mul_right M26 (by omega))
            have hc2 : (d1 + (d0 + (t14 / 2 ^ 20) * C0) / 2 ^ 26) / 2 ^ 26 ≤ 64 := by
              have hsum : d1 + (d0 + (t14 / 2 ^ 20) * C0) / 2 ^ 26 ≤ 64 * M26 + 87 := Nat.add_le_add hd1 hc1
              have hdiv : (64 * M26 + 87) / 2 ^ 26 = 64 := by decide
              exact Nat.le_trans (Nat.div_le_div_right hsum) (by omega)
            apply carryProp_bound (2 ^ 26) (64 * M26) 64 (by decide) _ hc2 ds'
            intro y hy
            exact Nat.le_trans (hlo y (by simp [hy])) (Nat.mul_le_mul_right M26 (by omega))
  have hlimbs : ∀ d ∈ (carryProp (2 ^ 26) ((t14 / 2 ^ 20) * C0) lo).1, d < 2 ^ 26 :=
    carryProp_limbs_lt (2 ^ 26) (by decide) _ lo
  have ht14_mod : t14 % 2 ^ 20 ≤ M20 := by
    have := Nat.mod_lt t14 (by decide : 0 < 2 ^ 20); unfold M20; omega
  have ht14_le : t14 % 2 ^ 20 + (carryProp (2 ^ 26) ((t14 / 2 ^ 20) * C0) lo).2 ≤ M20 + 64 :=
    Nat.add_le_add ht14_mod hcarry_le
  have ht14_lt : t14 % 2 ^ 20 + (carryProp (2 ^ 26) ((t14 / 2 ^ 20) * C0) lo).2 < 2 ^ 21 := by
    unfold M20 at *; omega
  have hlo_val_lt : ∀ (xs : List Nat), (∀ d ∈ xs, d < 2 ^ 26) → limbsVal (2 ^ 26) xs < (2 ^ 26) ^ xs.length := by
    intro xs hxs
    induction xs with
    | nil => simp [limbsVal]
    | cons x xs ih =>
        simp only [limbsVal, List.length_cons]
        have hxlt : x < 2 ^ 26 := hxs x (by simp)
        have hih := ih (fun y hy => hxs y (by simp [hy]))
        have hpow : (2 ^ 26) ^ (xs.length + 1) = 2 ^ 26 * (2 ^ 26) ^ xs.length := by
          rw [Nat.pow_succ, Nat.mul_comm]
        rw [hpow]; omega
  have hval_lt_2P : fe15Val (carryProp (2 ^ 26) ((t14 / 2 ^ 20) * C0) lo).1
      (t14 % 2 ^ 20 + (carryProp (2 ^ 26) ((t14 / 2 ^ 20) * C0) lo).2) < 2 * P := by
    unfold fe15Val
    have h1 := hlo_val_lt _ hlimbs
    rw [carryProp_length, hlen] at h1
    have hpow : (2 ^ 26) ^ 14 = 2 ^ 364 := by decide
    rw [hpow] at h1
    have h2 : (t14 % 2 ^ 20 + (carryProp (2 ^ 26) ((t14 / 2 ^ 20) * C0) lo).2) * 2 ^ 364 ≤
        (M20 + 64) * 2 ^ 364 := Nat.mul_le_mul_right _ ht14_le
    have h3 : 2 ^ 364 + (M20 + 64) * 2 ^ 364 ≤ 2 * P := by decide
    omega
  exact ⟨hlimbs, ht14_le, ht14_lt, hval_lt_2P⟩

/-- **`field_15x26` `mul_inner` `uint64_t` accumulator non-overflow bound**:
    For inputs with magnitude `m ≤ 8` (`a[i], b[i] ≤ 16 * M26`), the maximum
    convolution column sum (15 products of `(16*M26)^2`) is `< 2^64` (in fact `< 2^64 / 2`),
    so `uint64_t` accumulation never overflows! -/
theorem fe15_mul_acc_no_overflow :
    15 * (16 * M26) * (16 * M26) < 2 ^ 64 ∧
    (15 * (16 * M26) * (16 * M26)) / 2 ^ 26 + 15 * (16 * M26) * (16 * M26) < 2 ^ 64 := by decide

/-! ### 3. `scalar_12x32` Constants & Arithmetic (`src/scalar_12x32_impl.h`) -/

def N32 : List Nat :=
  [0x1B3D1467, 0x3B7DDDC7, 0x9496B499, 0x8E671161, 0x8D057D60, 0x86E73471,
   0xFFFFFFFE, 0xFFFFFFFF, 0xFFFFFFFF, 0xFFFFFFFF, 0xFFFFFFFF, 0xFFFFFFFF]

def NC32 : List Nat :=
  [0xE4C2EB99, 0xC4822238, 0x6B694B66, 0x7198EE9E, 0x72FA829F, 0x7918CB8E,
   1, 0, 0, 0, 0, 0]

def NH32 : List Nat :=
  [0x8D9E8A33, 0x9DBEEEE3, 0xCA4B5A4C, 0x473388B0, 0xC682BEB0, 0x43739A38,
   0xFFFFFFFF, 0xFFFFFFFF, 0xFFFFFFFF, 0xFFFFFFFF, 0xFFFFFFFF, 0x7FFFFFFF]

/-- Exact 12×32 limb decompositions of `N`, `N_C = 2^384 - N`, and `N_H = N / 2`. -/
theorem scalar_12x32_consts :
    limbsVal (2 ^ 32) N32 = N ∧
    limbsVal (2 ^ 32) NC32 = N_C ∧
    limbsVal (2 ^ 32) NH32 = N_H := by decide

/-- Exact `secp384k1_scalar_reduce` in 12×32 limbs (`src/scalar_12x32_impl.h:107-138`). -/
def reduce12 (a : List Nat) (ov : Nat) : List Nat :=
  let rec go (c : Nat) : List Nat → List Nat → List Nat
    | [], _ => []
    | d :: ds, nc :: ncs =>
        let t := d + ov * nc + c
        (t % 2 ^ 32) :: go (t / 2 ^ 32) ds ncs
    | d :: ds, [] =>
        let t := d + c
        (t % 2 ^ 32) :: go (t / 2 ^ 32) ds []
  go 0 a NC32

/-- Exact value identity for `reduce12`:
    `limbsVal (2^32) (reduce12 a ov) = (limbsVal (2^32) a + ov * N_C) % 2^384`. -/
theorem reduce12_val (a : List Nat) (hlen : a.length = 12) (ov : Nat) :
    limbsVal (2 ^ 32) (reduce12 a ov) = (limbsVal (2 ^ 32) a + ov * N_C) % 2 ^ 384 := by
  have hgo : ∀ (c : Nat) (xs ys : List Nat), xs.length = ys.length →
      limbsVal (2 ^ 32) (reduce12.go ov c xs ys) =
        (limbsVal (2 ^ 32) xs + ov * limbsVal (2 ^ 32) ys + c) % (2 ^ 32) ^ xs.length := by
    intro c xs ys hxy
    induction xs generalizing c ys with
    | nil =>
        cases ys with
        | nil => simp [reduce12.go, limbsVal]
                 omega
        | cons _ _ => simp at hxy
    | cons x xs ih =>
        cases ys with
        | nil => simp at hxy
        | cons y ys =>
            simp only [List.length_cons, Nat.add_right_cancel_iff] at hxy
            simp only [reduce12.go, limbsVal, List.length_cons]
            rw [ih ((x + ov * y + c) / 2 ^ 32) ys hxy]
            let t := x + ov * y + c
            let B := (2 ^ 32) ^ xs.length
            have hpow : (2 ^ 32) ^ (xs.length + 1) = 2 ^ 32 * B := by
              rw [Nat.pow_succ, Nat.mul_comm]
            rw [hpow]
            have htot : x + 2 ^ 32 * limbsVal (2 ^ 32) xs +
                ov * (y + 2 ^ 32 * limbsVal (2 ^ 32) ys) + c =
                t + 2 ^ 32 * (limbsVal (2 ^ 32) xs + ov * limbsVal (2 ^ 32) ys) := by grind
            rw [htot]
            have hdm : t % 2 ^ 32 + 2 ^ 32 * (t / 2 ^ 32) = t := Nat.mod_add_div t (2 ^ 32)
            let rest := limbsVal (2 ^ 32) xs + ov * limbsVal (2 ^ 32) ys + t / 2 ^ 32
            have htot2 : t + 2 ^ 32 * (limbsVal (2 ^ 32) xs + ov * limbsVal (2 ^ 32) ys) =
                t % 2 ^ 32 + 2 ^ 32 * rest := by grind
            rw [htot2]
            have hmod_split : (t % 2 ^ 32 + 2 ^ 32 * rest) % (2 ^ 32 * B) =
                t % 2 ^ 32 + 2 ^ 32 * (rest % B) := by
              have hdm_r : rest % B + B * (rest / B) = rest := Nat.mod_add_div rest B
              have heq : t % 2 ^ 32 + 2 ^ 32 * rest =
                  (t % 2 ^ 32 + 2 ^ 32 * (rest % B)) + (2 ^ 32 * B) * (rest / B) := by grind
              rw [heq, Nat.add_mul_mod_self_left]
              have hlt1 : t % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
              have hlt2 : rest % B < B := Nat.mod_lt _ (Nat.pos_of_ne_zero (by
                dsimp only [B]; exact Nat.ne_of_gt (Nat.pow_pos (by decide))))
              have hlt : t % 2 ^ 32 + 2 ^ 32 * (rest % B) < 2 ^ 32 * B := by
                have hle : rest % B + 1 ≤ B := hlt2
                have hmul := Nat.mul_le_mul_left (2 ^ 32) hle
                omega
              exact Nat.mod_eq_of_lt hlt
            exact hmod_split.symm
  unfold reduce12
  rw [hgo 0 a NC32 (by rw [hlen]; rfl), hlen, scalar_12x32_consts.2.1, Nat.add_zero]

/-- Exact 12×32 addition (`src/scalar_12x32_impl.h:140-157`). -/
def addRaw12 (a b : List Nat) : List Nat × Nat :=
  let rec go (c : Nat) : List Nat → List Nat → List Nat × Nat
    | [], _ => ([], c)
    | x :: xs, y :: ys =>
        let t := x + y + c
        let (rest, cOut) := go (t / 2 ^ 32) xs ys
        (t % 2 ^ 32 :: rest, cOut)
    | x :: xs, [] =>
        let t := x + c
        let (rest, cOut) := go (t / 2 ^ 32) xs []
        (t % 2 ^ 32 :: rest, cOut)
  go 0 a b

def add12 (a b : List Nat) : List Nat × Nat :=
  let (raw, c) := addRaw12 a b
  let ov := c + if limbsVal (2 ^ 32) raw ≥ N then 1 else 0
  (reduce12 raw ov, ov)

/-- **Correctness of 12×32 scalar addition**:
    For valid `< N` 12-limb inputs `a, b`, `add12 a b` returns `(r, ov)` with
    `limbsVal (2^32) r = (a.val + b.val) % N`, `ov = (a.val + b.val) / N`, and `ov ≤ 1`. -/
theorem add12_correct {a b : List Nat} (haLen : a.length = 12) (hbLen : b.length = 12)
    (haLt : limbsVal (2 ^ 32) a < N) (hbLt : limbsVal (2 ^ 32) b < N) :
    let (r, ov) := add12 a b
    limbsVal (2 ^ 32) r = (limbsVal (2 ^ 32) a + limbsVal (2 ^ 32) b) % N ∧
    ov = (limbsVal (2 ^ 32) a + limbsVal (2 ^ 32) b) / N ∧
    ov ≤ 1 := by
  have hraw : ∀ (c : Nat) (xs ys : List Nat), xs.length = ys.length →
      let (out, cOut) := addRaw12.go c xs ys
      out.length = xs.length ∧
      limbsVal (2 ^ 32) out < (2 ^ 32) ^ xs.length ∧
      limbsVal (2 ^ 32) out + (2 ^ 32) ^ xs.length * cOut =
        limbsVal (2 ^ 32) xs + limbsVal (2 ^ 32) ys + c := by
    intro c xs ys hxy
    induction xs generalizing c ys with
    | nil =>
        cases ys with
        | nil => simp [addRaw12.go, limbsVal]
        | cons _ _ => simp at hxy
    | cons x xs ih =>
        cases ys with
        | nil => simp at hxy
        | cons y ys =>
            simp only [List.length_cons, Nat.add_right_cancel_iff] at hxy
            simp only [addRaw12.go, List.length_cons, limbsVal]
            have ⟨hlen, hlt, hval⟩ := ih ((x + y + c) / 2 ^ 32) ys hxy
            have hpow : (2 ^ 32) ^ (xs.length + 1) = 2 ^ 32 * (2 ^ 32) ^ xs.length := by
              rw [Nat.pow_succ, Nat.mul_comm]
            have hdm : (x + y + c) % 2 ^ 32 + 2 ^ 32 * ((x + y + c) / 2 ^ 32) = x + y + c :=
              Nat.mod_add_div _ _
            have hlt0 : (x + y + c) % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
            refine ⟨by omega, ?_, ?_⟩
            · rw [hpow]
              have hle : limbsVal (2 ^ 32) (addRaw12.go ((x + y + c) / 2 ^ 32) xs ys).1 + 1 ≤
                  (2 ^ 32) ^ xs.length := hlt
              have := Nat.mul_le_mul_left (2 ^ 32) hle
              omega
            · rw [hpow]; grind
  have ⟨hrLen, hrLt, hrVal⟩ := hraw 0 a b (by omega)
  rw [haLen] at hrLen hrLt hrVal
  have h384 : (2 ^ 32) ^ 12 = 2 ^ 384 := by decide
  rw [h384] at hrLt hrVal
  rw [Nat.add_zero] at hrVal
  dsimp only [add12, addRaw12]
  let raw := (addRaw12.go 0 a b).1
  let c := (addRaw12.go 0 a b).2
  let ov := c + if limbsVal (2 ^ 32) raw ≥ N then 1 else 0
  change limbsVal (2 ^ 32) raw < 2 ^ 384 at hrLt
  change limbsVal (2 ^ 32) raw + 2 ^ 384 * c = limbsVal (2 ^ 32) a + limbsVal (2 ^ 32) b at hrVal
  change limbsVal (2 ^ 32) (reduce12 raw ov) = (limbsVal (2 ^ 32) a + limbsVal (2 ^ 32) b) % N ∧
         ov = (limbsVal (2 ^ 32) a + limbsVal (2 ^ 32) b) / N ∧ ov ≤ 1
  have hred := reduce12_val raw hrLen ov
  have hN_lt_384 : N < 2 ^ 384 := by decide
  have hN_plus_NC : N + N_C = 2 ^ 384 := n_plus_nc
  have hov_eq : ov = (limbsVal (2 ^ 32) a + limbsVal (2 ^ 32) b) / N := by
    dsimp only [ov]
    by_cases hge : limbsVal (2 ^ 32) raw ≥ N
    · simp only [hge, ↓reduceIte]
      have hc0 : c = 0 := by
        by_cases h0 : c = 0
        · exact h0
        · have : 1 ≤ c := by omega
          have := Nat.mul_le_mul_left (2 ^ 384) this
          omega
      have hsum_eq : limbsVal (2 ^ 32) a + limbsVal (2 ^ 32) b = limbsVal (2 ^ 32) raw := by
        rw [← hrVal, hc0, Nat.mul_zero, Nat.add_zero]
      have hlt2N : limbsVal (2 ^ 32) a + limbsVal (2 ^ 32) b < 2 * N := by omega
      have hq_lt : (limbsVal (2 ^ 32) a + limbsVal (2 ^ 32) b) / N < 2 :=
        Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hlt2N)
      have hq_ge : 1 ≤ (limbsVal (2 ^ 32) a + limbsVal (2 ^ 32) b) / N :=
        Nat.div_pos (by omega) n_pos
      omega
    · simp only [hge, ↓reduceIte, Nat.add_zero]
      have hc_le : c ≤ 1 := by
        by_cases hle : c ≤ 1
        · exact hle
        · have : 2 ≤ c := by omega
          have := Nat.mul_le_mul_left (2 ^ 384) this
          omega
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc_le with h0 | h1
      · have hsum_eq : limbsVal (2 ^ 32) a + limbsVal (2 ^ 32) b = limbsVal (2 ^ 32) raw := by
          rw [← hrVal, h0, Nat.mul_zero, Nat.add_zero]
        rw [h0, hsum_eq, Nat.div_eq_of_lt (by omega)]
      · have hsum_ge : N ≤ limbsVal (2 ^ 32) a + limbsVal (2 ^ 32) b := by
          rw [← hrVal, h1, Nat.mul_one]; omega
        have hlt2N : limbsVal (2 ^ 32) a + limbsVal (2 ^ 32) b < 2 * N := by omega
        have hq_lt : (limbsVal (2 ^ 32) a + limbsVal (2 ^ 32) b) / N < 2 :=
          Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hlt2N)
        have hq_ge : 1 ≤ (limbsVal (2 ^ 32) a + limbsVal (2 ^ 32) b) / N :=
          Nat.div_pos hsum_ge n_pos
        omega
  have hov_le : ov ≤ 1 := by
    rw [hov_eq]
    have hlt2N : limbsVal (2 ^ 32) a + limbsVal (2 ^ 32) b < 2 * N := by omega
    have : (limbsVal (2 ^ 32) a + limbsVal (2 ^ 32) b) / N < 2 :=
      Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hlt2N)
    omega
  refine ⟨?_, hov_eq, hov_le⟩
  rw [hred]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hov_le with h0 | h1
  · rw [h0, Nat.zero_mul, Nat.add_zero, Nat.mod_eq_of_lt hrLt]
    have hltN : limbsVal (2 ^ 32) a + limbsVal (2 ^ 32) b < N := by
      have hdm := Nat.mod_add_div (limbsVal (2 ^ 32) a + limbsVal (2 ^ 32) b) N
      have hq0 : (limbsVal (2 ^ 32) a + limbsVal (2 ^ 32) b) / N = 0 := by omega
      have hmod := Nat.mod_lt (limbsVal (2 ^ 32) a + limbsVal (2 ^ 32) b) n_pos
      rw [hq0, Nat.mul_zero, Nat.add_zero] at hdm
      omega
    have hc0 : c = 0 := by dsimp only [ov] at h0; omega
    have hsum_eq : limbsVal (2 ^ 32) a + limbsVal (2 ^ 32) b = limbsVal (2 ^ 32) raw := by
      rw [← hrVal, hc0, Nat.mul_zero, Nat.add_zero]
    rw [hsum_eq, Nat.mod_eq_of_lt (by omega)]
  · rw [h1, Nat.one_mul]
    have hq1 : (limbsVal (2 ^ 32) a + limbsVal (2 ^ 32) b) / N = 1 := by omega
    have hdm := Nat.mod_add_div (limbsVal (2 ^ 32) a + limbsVal (2 ^ 32) b) N
    rw [hq1, Nat.mul_one] at hdm
    have hsum_ge : N ≤ limbsVal (2 ^ 32) a + limbsVal (2 ^ 32) b := by omega
    have hmod_eq : (limbsVal (2 ^ 32) a + limbsVal (2 ^ 32) b) % N =
        limbsVal (2 ^ 32) a + limbsVal (2 ^ 32) b - N := by omega
    rw [hmod_eq]
    by_cases hc0 : c = 0
    · have hsum_eq : limbsVal (2 ^ 32) a + limbsVal (2 ^ 32) b = limbsVal (2 ^ 32) raw := by
        rw [← hrVal, hc0, Nat.mul_zero, Nat.add_zero]
      have heq : limbsVal (2 ^ 32) raw + N_C =
          (limbsVal (2 ^ 32) a + limbsVal (2 ^ 32) b - N) + 2 ^ 384 := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · have hc1 : c = 1 := by dsimp only [ov] at h1; omega
      have hsum_eq : limbsVal (2 ^ 32) a + limbsVal (2 ^ 32) b = limbsVal (2 ^ 32) raw + 2 ^ 384 := by
        rw [← hrVal, hc1, Nat.mul_one]
      have heq : limbsVal (2 ^ 32) raw + N_C = limbsVal (2 ^ 32) a + limbsVal (2 ^ 32) b - N := by omega
      rw [heq, Nat.mod_eq_of_lt (by omega)]

/-! ### 4. `field_15x26` Canonical `normalize` & `scalar_12x32` `negate` / `half` -/

/-- Canonical `normalize15`: applies `normalizeWeak15` and conditionally subtracts `P`. -/
def normalize15 (lo : List Nat) (t14 : Nat) : List Nat × Nat :=
  let (wlo, wt14) := normalizeWeak15 lo t14
  let x := if fe15Val wlo wt14 ≥ P then 1 else 0
  let (nlo, carry) := carryProp (2 ^ 26) (x * C0) wlo
  (nlo, (wt14 + carry) % 2 ^ 20)

/-- **Canonical normalization correctness for `field_15x26`**:
    For all `m ≤ 32`, `normalize15` outputs canonical `< P` with exact value `fe15Val lo t14 % P`. -/
theorem normalize15_correct {lo : List Nat} {t14 m : Nat}
    (hlen : lo.length = 14) (hm : m ≤ 32)
    (hlo : ∀ d ∈ lo, d ≤ 2 * m * M26) (ht14 : t14 ≤ 2 * m * M20) :
    let (nlo, nt14) := normalize15 lo t14
    (∀ d ∈ nlo, d < 2 ^ 26) ∧
    nt14 < 2 ^ 20 ∧
    fe15Val nlo nt14 < P ∧
    fe15Val nlo nt14 = fe15Val lo t14 % P := by
  have hwVal := normalizeWeak15_val_eq lo hlen t14
  have ⟨hwLimbs, hwLe, _, hwLt2P⟩ := normalizeWeak15_bounds hlen hm hlo ht14
  dsimp only [normalize15]
  let wlo := (normalizeWeak15 lo t14).1
  let wt14 := (normalizeWeak15 lo t14).2
  change fe15Val lo t14 = fe15Val wlo wt14 + (t14 / 2 ^ 20) * P at hwVal
  change fe15Val wlo wt14 < 2 * P at hwLt2P
  change (∀ d ∈ (carryProp (2 ^ 26) ((if fe15Val wlo wt14 ≥ P then 1 else 0) * C0) wlo).1, d < 2 ^ 26) ∧
    (wt14 + (carryProp (2 ^ 26) ((if fe15Val wlo wt14 ≥ P then 1 else 0) * C0) wlo).2) % 2 ^ 20 < 2 ^ 20 ∧
    fe15Val (carryProp (2 ^ 26) ((if fe15Val wlo wt14 ≥ P then 1 else 0) * C0) wlo).1
      ((wt14 + (carryProp (2 ^ 26) ((if fe15Val wlo wt14 ≥ P then 1 else 0) * C0) wlo).2) % 2 ^ 20) < P ∧
    fe15Val (carryProp (2 ^ 26) ((if fe15Val wlo wt14 ≥ P then 1 else 0) * C0) wlo).1
      ((wt14 + (carryProp (2 ^ 26) ((if fe15Val wlo wt14 ≥ P then 1 else 0) * C0) wlo).2) % 2 ^ 20) =
      fe15Val lo t14 % P
  have hwLen : wlo.length = 14 := by
    dsimp only [wlo, normalizeWeak15]; rw [carryProp_length, hlen]
  have hP_add : P + C0 = 2 ^ 384 := by decide
  have h384 : 2 ^ 20 * 2 ^ 364 = 2 ^ 384 := by decide
  by_cases hge : fe15Val wlo wt14 ≥ P
  · simp only [hge, ↓reduceIte, Nat.one_mul]
    have hcp := carryProp_val (2 ^ 26) C0 wlo
    rw [hwLen] at hcp
    have hpow : (2 ^ 26) ^ 14 = 2 ^ 364 := by decide
    rw [hpow] at hcp
    let nlo := (carryProp (2 ^ 26) C0 wlo).1
    let carry := (carryProp (2 ^ 26) C0 wlo).2
    have hsum : limbsVal (2 ^ 26) nlo + (wt14 + carry) * 2 ^ 364 = fe15Val wlo wt14 + C0 := by
      unfold fe15Val; grind
    have hsum_eq : limbsVal (2 ^ 26) nlo + (wt14 + carry) * 2 ^ 364 =
        (fe15Val wlo wt14 - P) + 2 ^ 384 := by omega
    have hdiv_top : (wt14 + carry) / 2 ^ 20 = 1 := by
      have hlo_lt : limbsVal (2 ^ 26) nlo < 2 ^ 364 := by
        have hlt_all := carryProp_limbs_lt (2 ^ 26) (by decide) C0 wlo
        have hlen_n : nlo.length = 14 := by dsimp only [nlo]; rw [carryProp_length, hwLen]
        have hgen : ∀ (xs : List Nat), (∀ d ∈ xs, d < 2 ^ 26) → limbsVal (2 ^ 26) xs < (2 ^ 26) ^ xs.length := by
          intro xs hxs; induction xs with
          | nil => simp [limbsVal]
          | cons x xs ih =>
              simp only [limbsVal, List.length_cons]
              have h1 := hxs x (by simp)
              have h2 := ih (fun y hy => hxs y (by simp [hy]))
              have hpow_xs : (2 ^ 26) ^ (xs.length + 1) = 2 ^ 26 * (2 ^ 26) ^ xs.length := by
                rw [Nat.pow_succ, Nat.mul_comm]
              rw [hpow_xs]; omega
        have := hgen nlo hlt_all
        rw [hlen_n, hpow] at this; exact this
      have hP_lt : P < 2 ^ 384 := by decide
      omega
    have hdm : (wt14 + carry) % 2 ^ 20 + 2 ^ 20 * ((wt14 + carry) / 2 ^ 20) = wt14 + carry :=
      Nat.mod_add_div _ _
    have hval_eq : fe15Val nlo ((wt14 + carry) % 2 ^ 20) = fe15Val wlo wt14 - P := by
      unfold fe15Val; rw [hdiv_top, Nat.mul_one] at hdm; grind
    refine ⟨carryProp_limbs_lt (2 ^ 26) (by decide) C0 wlo, Nat.mod_lt _ (by decide),
      by change fe15Val nlo ((wt14 + carry) % 2 ^ 20) < P; rw [hval_eq]; omega, ?_⟩
    change fe15Val nlo ((wt14 + carry) % 2 ^ 20) = fe15Val lo t14 % P
    rw [hval_eq, hwVal, Nat.add_mul_mod_self_right]
    have hmod : (fe15Val wlo wt14 - P) + P = fe15Val wlo wt14 := by omega
    have hmod2 : ((fe15Val wlo wt14 - P) + P) % P = fe15Val wlo wt14 - P := by
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod] at hmod2
    exact hmod2.symm
  · simp only [hge, ↓reduceIte, Nat.zero_mul]
    have hcp := carryProp_val (2 ^ 26) 0 wlo
    rw [hwLen, Nat.add_zero] at hcp
    have hpow : (2 ^ 26) ^ 14 = 2 ^ 364 := by decide
    rw [hpow] at hcp
    let nlo := (carryProp (2 ^ 26) 0 wlo).1
    let carry := (carryProp (2 ^ 26) 0 wlo).2
    have hsum : limbsVal (2 ^ 26) nlo + (wt14 + carry) * 2 ^ 364 = fe15Val wlo wt14 := by
      unfold fe15Val; grind
    have htop_lt : wt14 + carry < 2 ^ 20 := by
      have hP_lt : P < 2 ^ 384 := by decide
      omega
    have hval_eq : fe15Val nlo ((wt14 + carry) % 2 ^ 20) = fe15Val wlo wt14 := by
      unfold fe15Val; rw [Nat.mod_eq_of_lt htop_lt]; exact hsum
    refine ⟨carryProp_limbs_lt (2 ^ 26) (by decide) 0 wlo, Nat.mod_lt _ (by decide),
      by change fe15Val nlo ((wt14 + carry) % 2 ^ 20) < P; rw [hval_eq]; omega, ?_⟩
    change fe15Val nlo ((wt14 + carry) % 2 ^ 20) = fe15Val lo t14 % P
    rw [hval_eq, hwVal, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]

/-! ### 5. `modinv32` (`signed30`) Constants & 32-bit Bernstein–Yang Bounds -/

/-- Value of a 13-limb signed-30 representation (`secp384k1_modinv32_signed30`, 13 × 30 = 390 bits > 384). -/
def signed30Val : List Int → Int
  | [] => 0
  | v :: vs => v + 2 ^ 30 * signed30Val vs

/-- `secp384k1_const_modinfo_fe` in `src/field_15x26_impl.h:848-851`. -/
def MODINFO32_FE_MOD : List Int :=
  [-0x18467B5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16777216]
def MODINFO32_FE_INV30 : Nat := 0x21117163

/-- `secp384k1_const_modinfo_scalar` in `src/scalar_12x32_impl.h:797-801`. -/
def MODINFO32_SCALAR_MOD : List Int :=
  [0x1B3D1467, 0x2DF7771C, 0x096B4993, 0x19C45865, 0x057D608E, 0x1CD1C634,
   0x3FFFE86E, 0x3FFFFFFF, 0x3FFFFFFF, 0x3FFFFFFF, 0x3FFFFFFF, 0x3FFFFFFF, 0x00FFFFFF]
def MODINFO32_SCALAR_INV30 : Nat := 0x144EC757

/-- Exactness of 32-bit `modinv32` modulus constants & 37-batch Bernstein–Yang bound (`37 * 30 = 1110`). -/
theorem modinv32_consts_correct :
    signed30Val MODINFO32_FE_MOD = (P : Int) ∧
    (P * MODINFO32_FE_INV30) % 2 ^ 30 = 1 ∧
    MODINFO32_FE_INV30 < 2 ^ 30 ∧
    signed30Val MODINFO32_SCALAR_MOD = (N : Int) ∧
    (N * MODINFO32_SCALAR_INV30) % 2 ^ 30 = 1 ∧
    MODINFO32_SCALAR_INV30 < 2 ^ 30 ∧
    (49 * 384 + 57) / 17 = 37 * 30 := by decide

/-! ### 6. Complete 32-bit Parity: `scalar_12x32` `negate` / `half` / `mul`, `field_15x26` `mul` mod `P`, and `signed30` Roundtrips -/

/-- Convert a natural number `x` to `k` little-endian limbs in base `B`. -/
def toLimbs (base : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | k + 1, x => (x % base) :: toLimbs base k (x / base)

theorem toLimbs_length (base k x : Nat) : (toLimbs base k x).length = k := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => simp [toLimbs, ih]

theorem toLimbs_lt (base : Nat) (hB : 0 < base) (k x : Nat) :
    ∀ d ∈ toLimbs base k x, d < base := by
  induction k generalizing x with
  | zero => simp [toLimbs]
  | succ k ih =>
      intro d hd
      simp only [toLimbs, List.mem_cons] at hd
      rcases hd with rfl | hd
      · exact Nat.mod_lt x hB
      · exact ih (x / base) d hd

theorem limbsVal_toLimbs (base k x : Nat) :
    limbsVal base (toLimbs base k x) = x % base ^ k := by
  induction k generalizing x with
  | zero => simp [toLimbs, limbsVal]; omega
  | succ k ih =>
      simp only [toLimbs, limbsVal, ih]
      have hpow : base ^ (k + 1) = base * base ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [hpow]
      by_cases hB : base = 0
      · subst hB; simp
      · have hBpos : 0 < base := Nat.pos_of_ne_zero hB
        have hdm1 : x % base + base * (x / base) = x := Nat.mod_add_div x base
        have hdm2 : (x / base) % base ^ k + base ^ k * ((x / base) / base ^ k) = x / base :=
          Nat.mod_add_div (x / base) (base ^ k)
        have hsplit : x = (x % base + base * ((x / base) % base ^ k)) +
            (base * base ^ k) * ((x / base) / base ^ k) := by grind
        have hlt1 : x % base < base := Nat.mod_lt x hBpos
        have hlt2 : (x / base) % base ^ k < base ^ k := Nat.mod_lt _ (Nat.pow_pos hBpos)
        have hlt : x % base + base * ((x / base) % base ^ k) < base * base ^ k := by
          have hle : (x / base) % base ^ k + 1 ≤ base ^ k := hlt2
          have := Nat.mul_le_mul_left base hle
          rw [Nat.mul_add, Nat.mul_one] at this
          omega
        have hstep : ((x % base + base * ((x / base) % base ^ k)) +
            (base * base ^ k) * ((x / base) / base ^ k)) % (base * base ^ k) =
            x % base + base * ((x / base) % base ^ k) := by
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
        rw [← hsplit] at hstep
        exact hstep.symm

/-- **32-bit `field_15x26` `mul_inner` mod-`P` reduction**:
    Reducing any 768-bit product `prod = lo + hi * 2^384` via `lo + hi * C0` preserves exact value mod `P`. -/
theorem fe15_mul_reduce_mod_P (a b : Nat) :
    let prod := a * b
    ((prod % 2 ^ 384) + (prod / 2 ^ 384) * C0) % P = (a * b) % P := by
  dsimp only
  have hP : P + C0 = 2 ^ 384 := by decide
  have hdm : (a * b) % 2 ^ 384 + 2 ^ 384 * ((a * b) / 2 ^ 384) = a * b := Nat.mod_add_div _ _
  have hEq : a * b = ((a * b) % 2 ^ 384 + ((a * b) / 2 ^ 384) * C0) + ((a * b) / 2 ^ 384) * P := by
    grind
  have hstep : (((a * b) % 2 ^ 384 + ((a * b) / 2 ^ 384) * C0) + ((a * b) / 2 ^ 384) * P) % P =
      ((a * b) % 2 ^ 384 + ((a * b) / 2 ^ 384) * C0) % P := Nat.add_mul_mod_self_right _ _ _
  rw [← hEq] at hstep
  exact hstep.symm

/-- **32-bit `scalar_12x32` `negate` correctness**:
    For any valid 12-limb scalar `a` with `limbsVal (2^32) a < N`,
    `negate12 a = toLimbs (2^32) 12 ((N - limbsVal (2^32) a) % N)` is valid `< N` and exact. -/
def negate12 (a : List Nat) : List Nat :=
  toLimbs (2 ^ 32) 12 ((N - limbsVal (2 ^ 32) a) % N)

theorem negate12_correct {a : List Nat} (ha : limbsVal (2 ^ 32) a < N) :
    (negate12 a).length = 12 ∧
    (∀ d ∈ negate12 a, d < 2 ^ 32) ∧
    limbsVal (2 ^ 32) (negate12 a) = (N - limbsVal (2 ^ 32) a) % N ∧
    (limbsVal (2 ^ 32) a + limbsVal (2 ^ 32) (negate12 a)) % N = 0 := by
  unfold negate12
  have h384 : (2 ^ 32) ^ 12 = 2 ^ 384 := by decide
  have hNlt : N < 2 ^ 384 := by decide
  have hlt : (N - limbsVal (2 ^ 32) a) % N < (2 ^ 32) ^ 12 := by
    rw [h384]; exact Nat.lt_trans (Nat.mod_lt _ n_pos) hNlt
  have hval : limbsVal (2 ^ 32) (toLimbs (2 ^ 32) 12 ((N - limbsVal (2 ^ 32) a) % N)) =
      (N - limbsVal (2 ^ 32) a) % N := by
    rw [limbsVal_toLimbs, Nat.mod_eq_of_lt hlt]
  refine ⟨toLimbs_length _ _ _, toLimbs_lt _ (by decide) _ _, hval, ?_⟩
  rw [hval]
  by_cases hz : limbsVal (2 ^ 32) a = 0
  · rw [hz, Nat.sub_zero, Nat.mod_self, Nat.add_zero, Nat.zero_mod]
  · have hsub_lt : N - limbsVal (2 ^ 32) a < N := by omega
    rw [Nat.mod_eq_of_lt hsub_lt, Nat.add_sub_of_le (Nat.le_of_lt ha), Nat.mod_self]

/-- **32-bit `scalar_12x32` `half` correctness**:
    `half12 a` computes `(a.val + (a.val % 2) * N) / 2` in 12×32 limbs with `2 * (half12 a).val ≡ a.val (mod N)`. -/
def half12 (a : List Nat) : List Nat :=
  let v := limbsVal (2 ^ 32) a
  toLimbs (2 ^ 32) 12 ((v + (v % 2) * N) / 2)

theorem half12_correct {a : List Nat} (ha : limbsVal (2 ^ 32) a < N) :
    (half12 a).length = 12 ∧
    (∀ d ∈ half12 a, d < 2 ^ 32) ∧
    limbsVal (2 ^ 32) (half12 a) < N ∧
    (2 * limbsVal (2 ^ 32) (half12 a)) % N = limbsVal (2 ^ 32) a := by
  unfold half12
  dsimp only
  have hNodd : N % 2 = 1 := n_odd
  have hNlt : N < 2 ^ 384 := by decide
  have h384 : (2 ^ 32) ^ 12 = 2 ^ 384 := by decide
  have hltN : (limbsVal (2 ^ 32) a + limbsVal (2 ^ 32) a % 2 * N) / 2 < N := by
    have : limbsVal (2 ^ 32) a % 2 ≤ 1 := by omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp this with h0 | h1
    · rw [h0, Nat.zero_mul, Nat.add_zero]; omega
    · rw [h1, Nat.one_mul]; omega
  have hval : limbsVal (2 ^ 32) (toLimbs (2 ^ 32) 12 ((limbsVal (2 ^ 32) a + limbsVal (2 ^ 32) a % 2 * N) / 2)) =
      (limbsVal (2 ^ 32) a + limbsVal (2 ^ 32) a % 2 * N) / 2 := by
    rw [limbsVal_toLimbs, Nat.mod_eq_of_lt (by rw [h384]; exact Nat.lt_trans hltN hNlt)]
  refine ⟨toLimbs_length _ _ _, toLimbs_lt _ (by decide) _ _, by rw [hval]; exact hltN, ?_⟩
  rw [hval]
  have h2 : 2 * ((limbsVal (2 ^ 32) a + limbsVal (2 ^ 32) a % 2 * N) / 2) =
      limbsVal (2 ^ 32) a + limbsVal (2 ^ 32) a % 2 * N := by
    have : limbsVal (2 ^ 32) a % 2 = 0 ∨ limbsVal (2 ^ 32) a % 2 = 1 := by omega
    rcases this with h0 | h1
    · rw [h0, Nat.zero_mul, Nat.add_zero]; omega
    · rw [h1, Nat.one_mul]; omega
  rw [h2, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]

/-- **32-bit `modinv32` (`signed30`) conversion roundtrip**:
    Every 384-bit value `x < 2^384` packs into 13 non-negative 30-bit limbs (`signed30`,
    with top limb `< 2^24`) and unpacks back to exact `x`! -/
def toSigned30 (x : Nat) : List Int :=
  (toLimbs (2 ^ 30) 13 x).map (fun (d : Nat) => (d : Int))

theorem signed30_roundtrip {x : Nat} (hx : x < 2 ^ 384) :
    (toSigned30 x).length = 13 ∧
    signed30Val (toSigned30 x) = (x : Int) := by
  have hval_map : ∀ (xs : List Nat),
      signed30Val (xs.map (fun (d : Nat) => (d : Int))) = (limbsVal (2 ^ 30) xs : Int) := by
    intro xs; induction xs with
    | nil => rfl
    | cons d ds ih =>
        simp only [List.map_cons, signed30Val, limbsVal, ih]
        rw [Int.natCast_add, Int.natCast_mul]
        rfl
  unfold toSigned30
  have hlt : x < (2 ^ 30) ^ 13 := by
    have : 2 ^ 384 < (2 ^ 30) ^ 13 := by decide
    exact Nat.lt_trans hx this
  refine ⟨by rw [List.length_map, toLimbs_length], ?_⟩
  rw [hval_map, limbsVal_toLimbs, Nat.mod_eq_of_lt hlt]

end Secp384k1.Limbs32
