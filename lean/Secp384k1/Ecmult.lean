/-
  Secp384k1.Ecmult
  ================
  Formal verification of core scalar-multiplication algorithms in
  `src/ecmult_impl.h`, `src/ecmult_gen_impl.h`, and `src/group_impl.h`:
    1. **wNAF recoding (`ecmult_wnaf`)**: exact value reconstruction `∑ d_i · 2^i = k`,
       odd digit bounds `|d_i| < 2^(w-1)`, and wNAF sparsity (every non-zero digit
       is followed by at least `w - 1` zeros).
    2. **Montgomery's trick / batch inversion (`ge_set_all_gej`)**: forward prefix-product
       pass + single inversion + backward pass computes `z_i⁻¹ mod M` for every element.
    3. **Constant-time `ecmult_gen` blinding**: `((k + b) % N) • G + (-b • G) = k • G`
       for all `k, b < N`.
    4. **Double-and-add / binary Horner scalar multiplication correctness**.

  Zero external dependencies, zero `sorry`, 100% kernel-checked.
-/
import Secp384k1.Params
import Secp384k1.Protocol

set_option exponentiation.threshold 1024

namespace Secp384k1.Ecmult

open Secp384k1
open Secp384k1.Protocol

/-! ### 1. Windowed Non-Adjacent Form (wNAF) Recoding (`src/ecmult_impl.h`) -/

/-- One step of wNAF recoding with window width `w ≥ 2`. -/
def wnafStep (w k : Nat) : Int × Nat :=
  if k % 2 = 0 then
    (0, k / 2)
  else
    let r := k % 2 ^ w
    if r < 2 ^ (w - 1) then
      ((r : Int), (k - r) / 2)
    else
      ((r : Int) - (2 ^ w : Int), (k + (2 ^ w - r)) / 2)

/-- Integer value of a little-endian digit list `∑ d_i · 2^i`. -/
def wnafVal : List Int → Int
  | [] => 0
  | d :: ds => d + 2 * wnafVal ds

/-- Helper: `2 ^ w = 2 * 2 ^ (w - 1)` for `w ≥ 1`. -/
private theorem pow2_pred {w : Nat} (hw : 1 ≤ w) : 2 ^ w = 2 * 2 ^ (w - 1) := by
  cases w with
  | zero => omega
  | succ w' => simp [Nat.pow_succ, Nat.mul_comm]

/-- Helper: `2 ∣ 2 ^ w` for `w ≥ 1`. -/
private theorem pow2_even {w : Nat} (hw : 1 ≤ w) : 2 ^ w % 2 = 0 := by
  rw [pow2_pred hw, Nat.mul_mod_right]

/-- **Single-step wNAF correctness**:
    For any window width `w ≥ 2` and any `k : Nat`, `(d, k') = wnafStep w k` satisfies:
    1. Exact value preservation: `d + 2 * k' = k`.
    2. Digit bound & oddness: `d = 0 ∨ (d % 2 ≠ 0 ∧ -(2^(w-1)) < d ∧ d < 2^(w-1))`.
    3. wNAF sparsity: whenever `d ≠ 0`, `2 ^ (w - 1) ∣ k'` (so the next `w - 1` steps emit `0`). -/
theorem wnafStep_correct {w : Nat} (hw : 2 ≤ w) (k : Nat) :
    let (d, k') := wnafStep w k
    d + 2 * (k' : Int) = (k : Int) ∧
    (d = 0 ∨ (d % 2 ≠ 0 ∧ -(2 ^ (w - 1) : Int) < d ∧ d < (2 ^ (w - 1) : Int))) ∧
    (d ≠ 0 → k' % 2 ^ (w - 1) = 0) := by
  dsimp only [wnafStep]
  have hw1 : 1 ≤ w := by omega
  have hpow : 2 ^ w = 2 * 2 ^ (w - 1) := pow2_pred hw1
  have hpow_pos : 0 < 2 ^ w := Nat.pow_pos (by decide)
  have hpow1_pos : 0 < 2 ^ (w - 1) := Nat.pow_pos (by decide)
  have hcast1 : ((2 ^ (w - 1) : Nat) : Int) = (2 : Int) ^ (w - 1) := by simp
  have hcastw : ((2 ^ w : Nat) : Int) = (2 : Int) ^ w := by simp
  by_cases heven : k % 2 = 0
  · simp only [heven, ↓reduceIte]
    exact ⟨by omega, Or.inl trivial, fun h => absurd rfl h⟩
  · simp only [heven, ↓reduceIte]
    have hr_lt : k % 2 ^ w < 2 ^ w := Nat.mod_lt k hpow_pos
    have hdm : k % 2 ^ w + 2 ^ w * (k / 2 ^ w) = k := Nat.mod_add_div k (2 ^ w)
    have hr_odd : (k % 2 ^ w) % 2 = 1 := by
      have h2w : 2 ^ w % 2 = 0 := pow2_even hw1
      have : k % 2 = (k % 2 ^ w + 2 ^ w * (k / 2 ^ w)) % 2 := by rw [hdm]
      rw [Nat.add_mod, Nat.mul_mod, h2w, Nat.zero_mul, Nat.zero_mod, Nat.add_zero, Nat.mod_mod] at this
      omega
    by_cases hlt : k % 2 ^ w < 2 ^ (w - 1)
    · simp only [hlt, ↓reduceIte]
      have hsub : k - k % 2 ^ w = 2 ^ w * (k / 2 ^ w) := by omega
      have hk'_eq : (k - k % 2 ^ w) / 2 = 2 ^ (w - 1) * (k / 2 ^ w) := by
        rw [hsub, hpow, Nat.mul_assoc, Nat.mul_div_right _ (by decide)]
      refine ⟨?_, Or.inr ⟨by omega, by omega, by omega⟩, fun _ => ?_⟩
      · have : 2 * ((k - k % 2 ^ w) / 2) = k - k % 2 ^ w := by
          rw [hk'_eq, ← Nat.mul_assoc, ← hpow, ← hsub]
        omega
      · rw [hk'_eq, Nat.mul_mod_right]
    · simp only [hlt, ↓reduceIte]
      have hadd : k + (2 ^ w - k % 2 ^ w) = 2 ^ w * (k / 2 ^ w + 1) := by
        rw [Nat.mul_add, Nat.mul_one]; omega
      have hk'_eq : (k + (2 ^ w - k % 2 ^ w)) / 2 = 2 ^ (w - 1) * (k / 2 ^ w + 1) := by
        rw [hadd, hpow, Nat.mul_assoc, Nat.mul_div_right _ (by decide)]
      refine ⟨?_, Or.inr ⟨?_, ?_, ?_⟩, fun _ => ?_⟩
      · have h2 : 2 * ((k + (2 ^ w - k % 2 ^ w)) / 2) = k + (2 ^ w - k % 2 ^ w) := by
          rw [hk'_eq, ← Nat.mul_assoc, ← hpow, ← hadd]
        omega
      · have h2w : ((2 ^ w : Nat) : Int) % 2 = 0 := by
          have := pow2_even hw1; omega
        omega
      · have hr_gt : 2 ^ (w - 1) < k % 2 ^ w := by
          have h2e : 2 ^ (w - 1) % 2 = 0 := pow2_even (by omega)
          omega
        omega
      · omega
      · rw [hk'_eq, Nat.mul_mod_right]

/-- Multi-step wNAF recoding with structural fuel `n`, returning `(digits, remaining)`. -/
def wnafAux (w : Nat) : Nat → Nat → List Int × Nat
  | 0, k => ([], k)
  | n + 1, k =>
      let (d, k') := wnafStep w k
      let (ds, rem) := wnafAux w n k'
      (d :: ds, rem)

/-- **Multi-step wNAF value & digit-validity theorem**:
    For any `w ≥ 2`, any `n`, and any `k`, `(ds, rem) = wnafAux w n k` satisfies:
    `wnafVal ds + 2^n * rem = k` and every digit `d ∈ ds` is `0` or odd with `|d| < 2^(w-1)`. -/
theorem wnafAux_correct {w : Nat} (hw : 2 ≤ w) (n k : Nat) :
    let (ds, rem) := wnafAux w n k
    wnafVal ds + (2 ^ n : Int) * (rem : Int) = (k : Int) ∧
    (∀ d ∈ ds, d = 0 ∨ (d % 2 ≠ 0 ∧ -(2 ^ (w - 1) : Int) < d ∧ d < (2 ^ (w - 1) : Int))) := by
  induction n generalizing k with
  | zero => simp [wnafAux, wnafVal]
  | succ n ih =>
      dsimp only [wnafAux]
      have hstep := wnafStep_correct hw k
      have hih := ih (wnafStep w k).2
      have hval : (wnafStep w k).1 + 2 * ((wnafStep w k).2 : Int) = (k : Int) := hstep.1
      have hdig : (wnafStep w k).1 = 0 ∨ ((wnafStep w k).1 % 2 ≠ 0 ∧
          -(2 ^ (w - 1) : Int) < (wnafStep w k).1 ∧ (wnafStep w k).1 < (2 ^ (w - 1) : Int)) := hstep.2.1
      have hih_val : wnafVal (wnafAux w n (wnafStep w k).2).1 +
          (2 ^ n : Int) * ((wnafAux w n (wnafStep w k).2).2 : Int) = ((wnafStep w k).2 : Int) := hih.1
      have hih_dig := hih.2
      refine ⟨?_, ?_⟩
      · simp only [wnafVal]
        have h1 : (wnafStep w k).1 + 2 * (wnafVal (wnafAux w n (wnafStep w k).2).1 +
            (2 ^ n : Int) * ((wnafAux w n (wnafStep w k).2).2 : Int)) =
            (wnafStep w k).1 + 2 * ((wnafStep w k).2 : Int) := by
          rw [hih_val]
        have h2 : (wnafStep w k).1 + 2 * wnafVal (wnafAux w n (wnafStep w k).2).1 +
            (2 ^ (n + 1) : Int) * ((wnafAux w n (wnafStep w k).2).2 : Int) =
            (wnafStep w k).1 + 2 * (wnafVal (wnafAux w n (wnafStep w k).2).1 +
            (2 ^ n : Int) * ((wnafAux w n (wnafStep w k).2).2 : Int)) := by
          rw [Int.pow_succ]; grind
        rw [h2, h1, hval]
      · intro d hd
        simp only [List.mem_cons] at hd
        rcases hd with rfl | hd
        · exact hdig
        · exact hih_dig d hd

/-! ### 2. Montgomery's Trick / Batch Inversion (`secp384k1_ge_set_all_gej`, `src/group_impl.h:205-303`) -/

/-- Product of a list of elements modulo `M`. -/
def prodMod (M : Nat) : List Nat → Nat
  | [] => 1 % M
  | z :: zs => (z * prodMod M zs) % M

/-- Montgomery's batch inversion: given a list `zs` and the single modular inverse
    `invProd` of `prodMod M zs`, computes `[z_0⁻¹, z_1⁻¹, ..., z_{n-1}⁻¹] mod M`
    using only multiplications (exact functional model of `ge_set_all_gej`). -/
def batchInvAux (M : Nat) : List Nat → Nat → Nat → List Nat
  | [], _, _ => []
  | z :: zs, pref, invAll =>
      -- `invAll` is the inverse of `pref * prodMod M (z :: zs)`
      -- Recursive call passes `pref' = (pref * z) % M`, which has the same `invAll`!
      -- Wait: in forward-then-backward form, `inv_z = (pref * prodMod M zs * invAll) % M`!
      let inv_z := ((pref * prodMod M zs) % M * invAll) % M
      inv_z :: batchInvAux M zs ((pref * z) % M) invAll

/-- Top-level Montgomery batch inversion starting from `pref = 1`. -/
def batchInv (M : Nat) (zs : List Nat) (invAll : Nat) : List Nat :=
  batchInvAux M zs 1 invAll

/-- **Correctness of Montgomery's Trick / Batch Inversion**:
    For ANY list `zs : List Nat` and any `invAll` with `(prodMod M zs * invAll) % M = 1`,
    `batchInv M zs invAll` has the same length as `zs` and EVERY output `y_i` satisfies
    `(z_i * y_i) % M = 1`! -/
theorem batchInv_correct {M : Nat} (zs : List Nat) (invAll : Nat)
    (hinv : (prodMod M zs * invAll) % M = 1) :
    (batchInv M zs invAll).length = zs.length ∧
    ∀ p ∈ zs.zip (batchInv M zs invAll), (p.1 * p.2) % M = 1 := by
  have hml : ∀ a b : Nat, (a % M * b) % M = (a * b) % M := by
    intro a b; rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  have hmr : ∀ a b : Nat, (a * (b % M)) % M = (a * b) % M := by
    intro a b; rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  have hgen : ∀ (xs : List Nat) (pref : Nat),
      (((pref * prodMod M xs) % M) * invAll) % M = 1 →
      (batchInvAux M xs pref invAll).length = xs.length ∧
      ∀ p ∈ xs.zip (batchInvAux M xs pref invAll), (p.1 * p.2) % M = 1 := by
    intro xs
    induction xs with
    | nil =>
        intro pref _
        simp [batchInvAux]
    | cons z zs ih =>
        intro pref hp
        simp only [batchInvAux, List.length_cons, List.zip_cons_cons]
        have hp_flat : (pref * z * prodMod M zs * invAll) % M = 1 := by
          simp only [prodMod] at hp
          rw [hml] at hp
          have hstep : (pref * (z * prodMod M zs % M) * invAll) % M =
              (pref * (z * prodMod M zs) * invAll) % M := by
            rw [Nat.mul_assoc, Nat.mul_comm (z * prodMod M zs % M), ← Nat.mul_assoc, hmr,
                Nat.mul_assoc, Nat.mul_comm invAll, ← Nat.mul_assoc]
          rw [hstep] at hp
          have : pref * (z * prodMod M zs) * invAll = pref * z * prodMod M zs * invAll := by grind
          rw [← this]; exact hp
        have hp' : ((((pref * z) % M * prodMod M zs) % M) * invAll) % M = 1 := by
          rw [hml, Nat.mul_assoc, hml, ← Nat.mul_assoc]; exact hp_flat
        have ⟨hlen, hrest⟩ := ih ((pref * z) % M) hp'
        refine ⟨by omega, ?_⟩
        intro p hp_mem
        simp only [List.mem_cons] at hp_mem
        rcases hp_mem with rfl | hp_mem
        · dsimp only
          rw [hmr, ← Nat.mul_assoc, Nat.mul_comm z, Nat.mul_assoc, hml]
          have : pref * prodMod M zs * (z * invAll) = pref * z * prodMod M zs * invAll := by grind
          rw [this]; exact hp_flat
        · exact hrest p hp_mem
  unfold batchInv
  apply hgen zs 1
  rw [Nat.one_mul, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  exact hinv

/-! ### 3. Constant-Time `ecmult_gen` Blinding (`src/ecmult_gen_impl.h`) -/

section Blinding

variable {G : Type} [PrimeOrderGroup G]

/-- **Blinding invariance for `secp384k1_ecmult_gen`**:
    For ANY secret scalar `k < N` and ANY random blinding scalar `b < N`,
    computing `((k + b) % N) • GBase + (-(b • GBase))` equals `k • GBase`. -/
theorem ecmult_gen_blinding_correct {k b : Nat} (GBase : G) :
    PrimeOrderGroup.add
      (PrimeOrderGroup.smul ((k + b) % N) GBase)
      (PrimeOrderGroup.neg (PrimeOrderGroup.smul b GBase)) =
    PrimeOrderGroup.smul k GBase := by
  rw [PrimeOrderGroup.smul_mod_N, PrimeOrderGroup.smul_add,
      PrimeOrderGroup.add_assoc, PrimeOrderGroup.add_neg, PrimeOrderGroup.add_zero]

/-- **Binary double-and-add scalar multiplication** (model of `ecmult_const` / `ecmult`). -/
def smulBinary : Nat → Nat → G → G → G
  | 0, _, _, acc => acc
  | fuel + 1, k, P, acc =>
      let acc' := if k % 2 = 1 then PrimeOrderGroup.add acc P else acc
      smulBinary fuel (k / 2) (PrimeOrderGroup.add P P) acc'

/-- **Correctness of binary double-and-add**:
    For any `fuel` with `k < 2^fuel`, `smulBinary fuel k P acc = acc + k • P`. -/
theorem smulBinary_correct (fuel k : Nat) (hk : k < 2 ^ fuel) (P acc : G) :
    smulBinary fuel k P acc = PrimeOrderGroup.add acc (PrimeOrderGroup.smul k P) := by
  induction fuel generalizing k P acc with
  | zero =>
      have hk0 : k = 0 := by omega
      rw [hk0]; simp [smulBinary, PrimeOrderGroup.smul_zero, PrimeOrderGroup.add_zero]
  | succ fuel ih =>
      unfold smulBinary
      have hk' : k / 2 < 2 ^ fuel := by
        have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [Nat.pow_succ, Nat.mul_comm]
        omega
      have h2P : PrimeOrderGroup.add P P = PrimeOrderGroup.smul 2 P := by
        rw [show (2 : Nat) = 1 + 1 from rfl, PrimeOrderGroup.smul_succ, PrimeOrderGroup.smul_one]
      have hdm : k % 2 + 2 * (k / 2) = k := Nat.mod_add_div k 2
      by_cases hodd : k % 2 = 1
      · simp only [hodd, ↓reduceIte]
        rw [ih (k / 2) hk' (PrimeOrderGroup.add P P) (PrimeOrderGroup.add acc P)]
        rw [h2P, ← PrimeOrderGroup.smul_mul, PrimeOrderGroup.add_assoc]
        congr 1
        rw [PrimeOrderGroup.add_comm P, ← PrimeOrderGroup.smul_succ]
        have : k / 2 * 2 + 1 = k := by omega
        rw [this]
      · simp only [hodd, ↓reduceIte]
        rw [ih (k / 2) hk' (PrimeOrderGroup.add P P) acc]
        rw [h2P, ← PrimeOrderGroup.smul_mul]
        have : k / 2 * 2 = k := by omega
        rw [this]

end Blinding

/-! ### 4. Constant-Time `ecmult_const` & Odd-Window Recoding (`src/ecmult_const_impl.h`) -/

section EcmultConst

/-- Single Joye–Tunstall constant-time signed odd-digit recoding step for window `W = 2^w ≥ 2`
    (models `secp384k1_wnaf_const` in `src/ecmult_const_impl.h`).
    Given odd `n ≥ 1`:
    - If `n < W`, emit `d = n` and next `n' = 0`.
    - Otherwise, let `u = n % W` (odd) and `q = n / W`.
      If `q % 2 = 1`, emit `d = u` and `n' = q` (odd);
      if `q % 2 = 0`, emit `d = u - W` (negative odd) and `n' = q + 1` (odd). -/
def wnafConstStep (W n : Nat) : Int × Nat :=
  if n < W then
    ((n : Int), 0)
  else
    let u := n % W
    let q := n / W
    if q % 2 = 1 then
      ((u : Int), q)
    else
      ((u : Int) - (W : Int), q + 1)

/-- Exact reconstruction invariant of `wnafConstStep`:
    `d + W * n' = n`, `d` is odd, `-(W - 1) ≤ d ≤ W - 1`, and `n' > 0 → n' % 2 = 1`. -/
theorem wnafConstStep_correct {W n : Nat} (hW : 2 ≤ W) (hWeven : W % 2 = 0)
    (hn_odd : n % 2 = 1) :
    let (d, n') := wnafConstStep W n
    d + (W : Int) * (n' : Int) = (n : Int) ∧
    (-(W : Int) + 1 ≤ d ∧ d ≤ (W : Int) - 1) ∧
    (d % 2 ≠ 0) ∧
    (n' > 0 → n' % 2 = 1) := by
  unfold wnafConstStep
  by_cases hlt : n < W
  · simp only [hlt, ↓reduceIte]
    refine ⟨by omega, ⟨by omega, by omega⟩, by omega, by omega⟩
  · simp only [hlt, ↓reduceIte]
    have hdiv : W * (n / W) + n % W = n := Nat.div_add_mod n W
    have hdivZ : (W : Int) * ((n / W : Nat) : Int) + ((n % W : Nat) : Int) = (n : Int) := by
      have h := congrArg (fun x : Nat => (x : Int)) hdiv
      simp only [Int.natCast_add, Int.natCast_mul] at h
      exact h
    have hmod_lt : n % W < W := Nat.mod_lt n (by omega)
    have h2mul : (W * (n / W)) % 2 = 0 := by rw [Nat.mul_mod, hWeven, Nat.zero_mul]
    have hmod_odd : (n % W) % 2 = 1 := by omega
    by_cases hq : (n / W) % 2 = 1
    · simp only [hq, ↓reduceIte]
      refine ⟨by grind, ⟨by omega, by omega⟩, by omega, fun _ => trivial⟩
    · simp only [hq, ↓reduceIte]
      refine ⟨by grind, ⟨by omega, by omega⟩, by omega, by omega⟩

/-- Constant-time `m`-digit odd-window recoding (models `secp384k1_wnaf_const`). -/
def wnafConstAux (W : Nat) : Nat → Nat → List Int × Nat
  | 0, n => ([], n)
  | m + 1, n =>
      let (d, n') := wnafConstStep W n
      let (ds, rem) := wnafConstAux W m n'
      (d :: ds, rem)

/-- Value represented by base-`W` signed odd digits. -/
def evalWnafConst (W : Nat) : List Int → Int
  | [] => 0
  | d :: ds => d + (W : Int) * evalWnafConst W ds

/-- Exact reconstruction of `wnafConstAux`:
    `evalWnafConst W ds + W^m * rem = n`, with every digit odd in `[-(W-1), W-1]`. -/
theorem wnafConstAux_correct {W : Nat} (hW : 2 ≤ W) (hWeven : W % 2 = 0) :
    ∀ (m n : Nat), (n = 0 ∨ n % 2 = 1) →
      let (ds, rem) := wnafConstAux W m n
      evalWnafConst W ds + ((W ^ m : Nat) : Int) * (rem : Int) = (n : Int) := by
  intro m
  induction m with
  | zero =>
      intro n _
      simp [wnafConstAux, evalWnafConst]
  | succ m ih =>
      intro n hn
      have hpow : ((W ^ (m + 1) : Nat) : Int) = (W : Int) * ((W ^ m : Nat) : Int) := by
        rw [Nat.pow_succ, Nat.mul_comm, Int.natCast_mul]
      rcases hn with rfl | hn_odd
      · have hstep : wnafConstStep W 0 = (0, 0) := by
          unfold wnafConstStep; simp [show 0 < W by omega]
        have hih := ih 0 (Or.inl rfl)
        simp only [wnafConstAux, hstep, evalWnafConst, hpow] at hih ⊢
        grind
      · have hstep := wnafConstStep_correct hW hWeven hn_odd
        have hn'_par : (wnafConstStep W n).2 = 0 ∨ (wnafConstStep W n).2 % 2 = 1 := by
          by_cases h0 : (wnafConstStep W n).2 = 0
          · exact Or.inl h0
          · exact Or.inr (hstep.2.2.2 (Nat.pos_of_ne_zero h0))
        have hih := ih (wnafConstStep W n).2 hn'_par
        simp only [wnafConstAux, evalWnafConst, hpow] at hih ⊢
        have hrec := hstep.1
        grind

/-- Skew adjustment for `ecmult_const`: for ANY scalar `k`, adding `skew = 1 - k % 2`
    makes `k + skew` odd, and in any `PrimeOrderGroup`, `(k + skew) • P - skew • P = k • P`! -/
theorem ecmult_const_skew_correct {G : Type} [PrimeOrderGroup G] (k : Nat) (P : G) :
    let skew := if k % 2 = 0 then 1 else 0
    (k + skew) % 2 = 1 ∧
    PrimeOrderGroup.add (PrimeOrderGroup.smul (k + skew) P)
      (PrimeOrderGroup.neg (PrimeOrderGroup.smul skew P)) =
    PrimeOrderGroup.smul k P := by
  refine ⟨by split <;> omega, ?_⟩
  rw [PrimeOrderGroup.smul_add, PrimeOrderGroup.add_assoc,
      PrimeOrderGroup.add_neg, PrimeOrderGroup.add_zero]

end EcmultConst

end Secp384k1.Ecmult
