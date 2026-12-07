import Secp384k1.Params

set_option exponentiation.threshold 1024

namespace Secp384k1.Scalar6x64

/-- 6-limb radix-64 representation of a scalar in `Z_n`,
    matching `secp384k1_scalar` in `src/scalar_6x64.h`. -/
structure Scalar6x64 where
  d0 : Nat
  d1 : Nat
  d2 : Nat
  d3 : Nat
  d4 : Nat
  d5 : Nat
  deriving DecidableEq, Repr

/-- Integer value represented by a 6x64 scalar. -/
def Scalar6x64.val (a : Scalar6x64) : Nat :=
  a.d0
  + a.d1 * 2^64
  + a.d2 * 2^128
  + a.d3 * 2^192
  + a.d4 * 2^256
  + a.d5 * 2^320

/-- All 6 limbs fit in `uint64_t`. -/
def Scalar6x64.Limbs64 (a : Scalar6x64) : Prop :=
  a.d0 < 2^64 ∧ a.d1 < 2^64 ∧ a.d2 < 2^64 ∧
  a.d3 < 2^64 ∧ a.d4 < 2^64 ∧ a.d5 < 2^64

/-- Canonical valid scalar: 64-bit limbs and value strictly `< N`. -/
def Scalar6x64.Valid (a : Scalar6x64) : Prop :=
  a.Limbs64 ∧ a.val < N

theorem Scalar6x64.val_lt_pow384 {a : Scalar6x64} (h : a.Limbs64) : a.val < 2^384 := by
  rcases h with ⟨h0, h1, h2, h3, h4, h5⟩
  unfold Scalar6x64.val
  omega

/-- Exact model of `secp384k1_scalar_check_overflow` (`src/scalar_6x64_impl.h:71`). -/
def checkOverflow (a : Scalar6x64) : Bool :=
  let no  := a.d5 < N5
  let no  := no || (a.d4 < N4)
  let no  := no || (a.d3 < N3)
  let yes := (a.d3 > N3) && !no
  let no  := no || ((a.d2 < N2) && !yes)
  let yes := yes || ((a.d2 > N2) && !no)
  let no  := no || ((a.d1 < N1) && !yes)
  let yes := yes || ((a.d1 > N1) && !no)
  let yes := yes || ((a.d0 >= N0) && !no)
  yes

/-- `checkOverflow a` is `true` iff `a.val ≥ N`. -/
theorem checkOverflow_iff {a : Scalar6x64} (h : a.Limbs64) :
    checkOverflow a = true ↔ a.val ≥ N := by
  rcases h with ⟨h0, h1, h2, h3, h4, h5⟩
  have hval : a.val = a.d0 + 2^64 * (a.d1 + 2^64 * (a.d2 + 2^64 * (a.d3 + 2^64 * (a.d4 + 2^64 * a.d5)))) := by
    unfold Scalar6x64.val; omega
  have hN : N = N0 + 2^64 * (N1 + 2^64 * (N2 + 2^64 * (N3 + 2^64 * (N4 + 2^64 * N5)))) := by decide
  rw [hval, hN]
  have step : ∀ (x y c d B : Nat), x < B → y < B → (x + B * c ≥ y + B * d ↔ c > d ∨ (c = d ∧ x ≥ y)) := by
    intro x y c d B hx hy; constructor <;> intro h
    · by_cases hcd : c > d
      · exact Or.inl hcd
      · right
        have hle : c ≤ d := by omega
        have heq : c = d := by
          by_cases hlt : c < d
          · have := Nat.mul_le_mul_left B hlt
            rw [Nat.mul_succ] at this; omega
          · omega
        exact ⟨heq, by subst heq; omega⟩
    · rcases h with hgt | ⟨heq, hxy⟩
      · have hle : d + 1 ≤ c := hgt
        have := Nat.mul_le_mul_left B hle
        rw [Nat.mul_add, Nat.mul_one] at this; omega
      · subst heq; omega
  have hB : 2^64 = 18446744073709551616 := by decide
  have step_gt : ∀ (x y c d B : Nat), x < B → y < B → (x + B * c > y + B * d ↔ c > d ∨ (c = d ∧ x > y)) := by
    intro x y c d B hx hy; constructor <;> intro h
    · by_cases hcd : c > d
      · exact Or.inl hcd
      · right
        have hle : c ≤ d := by omega
        have heq : c = d := by
          by_cases hlt : c < d
          · have := Nat.mul_le_mul_left B hlt
            rw [Nat.mul_succ] at this; omega
          · omega
        exact ⟨heq, by subst heq; omega⟩
    · rcases h with hgt | ⟨heq, hxy⟩
      · have hle : d + 1 ≤ c := hgt
        have := Nat.mul_le_mul_left B hle
        rw [Nat.mul_add, Nat.mul_one] at this; omega
      · subst heq; omega
  have m0 : N0 < 2^64 := by decide
  have m1 : N1 < 2^64 := by decide
  have m2 : N2 < 2^64 := by decide
  have m3 : N3 < 2^64 := by decide
  have m4 : N4 < 2^64 := by decide
  have m5 : N5 < 2^64 := by decide
  have eq_chain :
      (a.d0 + 2^64 * (a.d1 + 2^64 * (a.d2 + 2^64 * (a.d3 + 2^64 * (a.d4 + 2^64 * a.d5)))) ≥
       N0 + 2^64 * (N1 + 2^64 * (N2 + 2^64 * (N3 + 2^64 * (N4 + 2^64 * N5))))) ↔
      (a.d5 = N5 ∧ a.d4 = N4 ∧
        (a.d3 > N3 ∨ (a.d3 = N3 ∧
          (a.d2 > N2 ∨ (a.d2 = N2 ∧
            (a.d1 > N1 ∨ (a.d1 = N1 ∧ a.d0 ≥ N0))))))) := by
    rw [step _ _ _ _ _ h0 m0, step_gt _ _ _ _ _ h1 m1, step_gt _ _ _ _ _ h2 m2,
        step_gt _ _ _ _ _ h3 m3, step_gt _ _ _ _ _ h4 m4]
    have e4 : a.d4 + 2^64 * a.d5 = N4 + 2^64 * N5 ↔ a.d5 = N5 ∧ a.d4 = N4 := by omega
    have e3 : a.d3 + 2^64 * (a.d4 + 2^64 * a.d5) = N3 + 2^64 * (N4 + 2^64 * N5) ↔ a.d5 = N5 ∧ a.d4 = N4 ∧ a.d3 = N3 := by
      constructor
      · intro he; have : a.d3 = N3 := by omega
        have : a.d4 + 2^64 * a.d5 = N4 + 2^64 * N5 := by omega
        exact ⟨(e4.mp this).1, (e4.mp this).2, ‹a.d3 = N3›⟩
      · rintro ⟨h5', h4', h3'⟩; rw [h5', h4', h3']
    have e2 : a.d2 + 2^64 * (a.d3 + 2^64 * (a.d4 + 2^64 * a.d5)) = N2 + 2^64 * (N3 + 2^64 * (N4 + 2^64 * N5)) ↔
        a.d5 = N5 ∧ a.d4 = N4 ∧ a.d3 = N3 ∧ a.d2 = N2 := by
      constructor
      · intro he; have : a.d2 = N2 := by omega
        have : a.d3 + 2^64 * (a.d4 + 2^64 * a.d5) = N3 + 2^64 * (N4 + 2^64 * N5) := by omega
        have ⟨r5, r4, r3⟩ := e3.mp this
        exact ⟨r5, r4, r3, ‹a.d2 = N2›⟩
      · rintro ⟨h5', h4', h3', h2'⟩; rw [h5', h4', h3', h2']
    have e1 : a.d1 + 2^64 * (a.d2 + 2^64 * (a.d3 + 2^64 * (a.d4 + 2^64 * a.d5))) =
        N1 + 2^64 * (N2 + 2^64 * (N3 + 2^64 * (N4 + 2^64 * N5))) ↔
        a.d5 = N5 ∧ a.d4 = N4 ∧ a.d3 = N3 ∧ a.d2 = N2 ∧ a.d1 = N1 := by
      constructor
      · intro he; have : a.d1 = N1 := by omega
        have : a.d2 + 2^64 * (a.d3 + 2^64 * (a.d4 + 2^64 * a.d5)) = N2 + 2^64 * (N3 + 2^64 * (N4 + 2^64 * N5)) := by omega
        have ⟨r5, r4, r3, r2⟩ := e2.mp this
        exact ⟨r5, r4, r3, r2, ‹a.d1 = N1›⟩
      · rintro ⟨h5', h4', h3', h2', h1'⟩; rw [h5', h4', h3', h2', h1']
    rw [e4, e3, e2, e1]
    have h5le : a.d5 ≤ N5 := by unfold N5; omega
    have h4le : a.d4 ≤ N4 := by unfold N4; omega
    grind
  rw [eq_chain]
  unfold checkOverflow
  have h5le : a.d5 ≤ N5 := by unfold N5; omega
  have h4le : a.d4 ≤ N4 := by unfold N4; omega
  clear hval hN step step_gt hB m0 m1 m2 m3 m4 m5 eq_chain h0 h1 h2 h3 h4 h5
  grind

/-- Exact model of `secp384k1_scalar_is_high` (`src/scalar_6x64_impl.h:271`). -/
def isHigh (a : Scalar6x64) : Bool :=
  let no  := a.d5 < NH5
  let yes := (a.d5 > NH5) && !no
  let no  := no || ((a.d4 < NH4) && !yes)
  let no  := no || ((a.d3 < NH3) && !yes)
  let no  := no || ((a.d2 < NH2) && !yes)
  let yes := yes || ((a.d2 > NH2) && !no)
  let no  := no || ((a.d1 < NH1) && !yes)
  let yes := yes || ((a.d1 > NH1) && !no)
  let yes := yes || ((a.d0 > NH0) && !no)
  yes

/-- `isHigh a` is `true` iff `a.val > N / 2`. -/
theorem isHigh_iff {a : Scalar6x64} (h : a.Limbs64) :
    isHigh a = true ↔ a.val > N_H := by
  rcases h with ⟨h0, h1, h2, h3, h4, h5⟩
  have hval : a.val = a.d0 + 2^64 * (a.d1 + 2^64 * (a.d2 + 2^64 * (a.d3 + 2^64 * (a.d4 + 2^64 * a.d5)))) := by
    unfold Scalar6x64.val; omega
  have hNH : N_H = NH0 + 2^64 * (NH1 + 2^64 * (NH2 + 2^64 * (NH3 + 2^64 * (NH4 + 2^64 * NH5)))) := by decide
  rw [hval, hNH]
  have step_gt : ∀ (x y c d B : Nat), x < B → y < B → (x + B * c > y + B * d ↔ c > d ∨ (c = d ∧ x > y)) := by
    intro x y c d B hx hy; constructor <;> intro h
    · by_cases hcd : c > d
      · exact Or.inl hcd
      · right
        have hle : c ≤ d := by omega
        have heq : c = d := by
          by_cases hlt : c < d
          · have := Nat.mul_le_mul_left B hlt
            rw [Nat.mul_succ] at this; omega
          · omega
        exact ⟨heq, by subst heq; omega⟩
    · rcases h with hgt | ⟨heq, hxy⟩
      · have hle : d + 1 ≤ c := hgt
        have := Nat.mul_le_mul_left B hle
        rw [Nat.mul_add, Nat.mul_one] at this; omega
      · subst heq; omega
  have m0 : NH0 < 2^64 := by decide
  have m1 : NH1 < 2^64 := by decide
  have m2 : NH2 < 2^64 := by decide
  have m3 : NH3 < 2^64 := by decide
  have m4 : NH4 < 2^64 := by decide
  have eq_chain :
      (a.d0 + 2^64 * (a.d1 + 2^64 * (a.d2 + 2^64 * (a.d3 + 2^64 * (a.d4 + 2^64 * a.d5)))) >
       NH0 + 2^64 * (NH1 + 2^64 * (NH2 + 2^64 * (NH3 + 2^64 * (NH4 + 2^64 * NH5))))) ↔
      (a.d5 > NH5 ∨ (a.d5 = NH5 ∧ a.d4 = NH4 ∧ a.d3 = NH3 ∧
        (a.d2 > NH2 ∨ (a.d2 = NH2 ∧
          (a.d1 > NH1 ∨ (a.d1 = NH1 ∧ a.d0 > NH0)))))) := by
    rw [step_gt _ _ _ _ _ h0 m0, step_gt _ _ _ _ _ h1 m1, step_gt _ _ _ _ _ h2 m2,
        step_gt _ _ _ _ _ h3 m3, step_gt _ _ _ _ _ h4 m4]
    have e4 : a.d4 + 2^64 * a.d5 = NH4 + 2^64 * NH5 ↔ a.d5 = NH5 ∧ a.d4 = NH4 := by omega
    have e3 : a.d3 + 2^64 * (a.d4 + 2^64 * a.d5) = NH3 + 2^64 * (NH4 + 2^64 * NH5) ↔ a.d5 = NH5 ∧ a.d4 = NH4 ∧ a.d3 = NH3 := by
      constructor
      · intro he; have : a.d3 = NH3 := by omega
        have : a.d4 + 2^64 * a.d5 = NH4 + 2^64 * NH5 := by omega
        exact ⟨(e4.mp this).1, (e4.mp this).2, ‹a.d3 = NH3›⟩
      · rintro ⟨h5', h4', h3'⟩; rw [h5', h4', h3']
    have e2 : a.d2 + 2^64 * (a.d3 + 2^64 * (a.d4 + 2^64 * a.d5)) = NH2 + 2^64 * (NH3 + 2^64 * (NH4 + 2^64 * NH5)) ↔
        a.d5 = NH5 ∧ a.d4 = NH4 ∧ a.d3 = NH3 ∧ a.d2 = NH2 := by
      constructor
      · intro he; have : a.d2 = NH2 := by omega
        have : a.d3 + 2^64 * (a.d4 + 2^64 * a.d5) = NH3 + 2^64 * (NH4 + 2^64 * NH5) := by omega
        have ⟨r5, r4, r3⟩ := e3.mp this
        exact ⟨r5, r4, r3, ‹a.d2 = NH2›⟩
      · rintro ⟨h5', h4', h3', h2'⟩; rw [h5', h4', h3', h2']
    have e1 : a.d1 + 2^64 * (a.d2 + 2^64 * (a.d3 + 2^64 * (a.d4 + 2^64 * a.d5))) =
        NH1 + 2^64 * (NH2 + 2^64 * (NH3 + 2^64 * (NH4 + 2^64 * NH5))) ↔
        a.d5 = NH5 ∧ a.d4 = NH4 ∧ a.d3 = NH3 ∧ a.d2 = NH2 ∧ a.d1 = NH1 := by
      constructor
      · intro he; have : a.d1 = NH1 := by omega
        have : a.d2 + 2^64 * (a.d3 + 2^64 * (a.d4 + 2^64 * a.d5)) = NH2 + 2^64 * (NH3 + 2^64 * (NH4 + 2^64 * NH5)) := by omega
        have ⟨r5, r4, r3, r2⟩ := e2.mp this
        exact ⟨r5, r4, r3, r2, ‹a.d1 = NH1›⟩
      · rintro ⟨h5', h4', h3', h2', h1'⟩; rw [h5', h4', h3', h2', h1']
    rw [e4, e3, e2, e1]
    have h4le : a.d4 ≤ NH4 := by unfold NH4; omega
    have h3le : a.d3 ≤ NH3 := by unfold NH3; omega
    grind
  rw [eq_chain]
  unfold isHigh
  have h4le : a.d4 ≤ NH4 := by unfold NH4; omega
  have h3le : a.d3 ≤ NH3 := by unfold NH3; omega
  clear hval hNH step_gt m0 m1 m2 m3 m4 eq_chain h0 h1 h2 h3 h4 h5
  grind

/-- Exact model of `secp384k1_scalar_reduce` (`src/scalar_6x64_impl.h:86`). -/
def reduce (r : Scalar6x64) (overflow : Nat) : Scalar6x64 :=
  let t0 := r.d0 + overflow * NC0
  let t1 := t0 / 2^64 + r.d1 + overflow * NC1
  let t2 := t1 / 2^64 + r.d2 + overflow * NC2
  let t3 := t2 / 2^64 + r.d3 + overflow * NC3
  let t4 := t3 / 2^64 + r.d4
  let t5 := t4 / 2^64 + r.d5
  ⟨t0 % 2^64, t1 % 2^64, t2 % 2^64, t3 % 2^64, t4 % 2^64, t5 % 2^64⟩

/-- Exact arithmetic identity for `reduce`. -/
private theorem mod64_lt (x : Nat) : x % 2^64 < 2^64 := Nat.mod_lt x (by decide)
private theorem mod64_add_div (x : Nat) : x % 2^64 + (x / 2^64) * 2^64 = x := by omega

theorem reduce_val (r : Scalar6x64) (overflow : Nat) :
    (reduce r overflow).Limbs64 ∧
    (reduce r overflow).val = (r.val + overflow * N_C) % 2^384 := by
  let t0 := r.d0 + overflow * NC0
  let t1 := t0 / 2^64 + r.d1 + overflow * NC1
  let t2 := t1 / 2^64 + r.d2 + overflow * NC2
  let t3 := t2 / 2^64 + r.d3 + overflow * NC3
  let t4 := t3 / 2^64 + r.d4
  let t5 := t4 / 2^64 + r.d5
  have hsum : (t0 % 2^64) + (t1 % 2^64) * 2^64 + (t2 % 2^64) * 2^128 +
      (t3 % 2^64) * 2^192 + (t4 % 2^64) * 2^256 + (t5 % 2^64) * 2^320 + (t5 / 2^64) * 2^384 =
      r.val + overflow * N_C := by
    have e0 := mod64_add_div t0
    have e1 := mod64_add_div t1
    have e2 := mod64_add_div t2
    have e3 := mod64_add_div t3
    have e4 := mod64_add_div t4
    have e5 := mod64_add_div t5
    have q0 : t0 = r.d0 + overflow * NC0 := rfl
    have q1 : t1 = t0 / 2^64 + r.d1 + overflow * NC1 := rfl
    have q2 : t2 = t1 / 2^64 + r.d2 + overflow * NC2 := rfl
    have q3 : t3 = t2 / 2^64 + r.d3 + overflow * NC3 := rfl
    have q4 : t4 = t3 / 2^64 + r.d4 := rfl
    have q5 : t5 = t4 / 2^64 + r.d5 := rfl
    have hnc := nc_limbs_eq
    unfold Scalar6x64.val
    clear_value t0 t1 t2 t3 t4 t5
    rw [hnc]
    unfold NC0 NC1 NC2 NC3 at *
    omega
  change (⟨t0 % 2^64, t1 % 2^64, t2 % 2^64, t3 % 2^64, t4 % 2^64, t5 % 2^64⟩ : Scalar6x64).Limbs64 ∧
         (⟨t0 % 2^64, t1 % 2^64, t2 % 2^64, t3 % 2^64, t4 % 2^64, t5 % 2^64⟩ : Scalar6x64).val = (r.val + overflow * N_C) % 2^384
  refine ⟨⟨mod64_lt _, mod64_lt _, mod64_lt _, mod64_lt _, mod64_lt _, mod64_lt _⟩, ?_⟩
  change (t0 % 2^64) + (t1 % 2^64) * 2^64 + (t2 % 2^64) * 2^128 +
         (t3 % 2^64) * 2^192 + (t4 % 2^64) * 2^256 + (t5 % 2^64) * 2^320 = (r.val + overflow * N_C) % 2^384
  have hlt : (t0 % 2^64) + (t1 % 2^64) * 2^64 + (t2 % 2^64) * 2^128 +
      (t3 % 2^64) * 2^192 + (t4 % 2^64) * 2^256 + (t5 % 2^64) * 2^320 < 2^384 := by
    have m0 := mod64_lt t0; have m1 := mod64_lt t1; have m2 := mod64_lt t2
    have m3 := mod64_lt t3; have m4 := mod64_lt t4; have m5 := mod64_lt t5
    clear_value t0 t1 t2 t3 t4 t5; omega
  rw [← hsum, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]

/-- Exact model of `secp384k1_scalar_add` (`src/scalar_6x64_impl.h:111`). -/
def add (a b : Scalar6x64) : Scalar6x64 × Nat :=
  let t0 := a.d0 + b.d0
  let t1 := t0 / 2^64 + a.d1 + b.d1
  let t2 := t1 / 2^64 + a.d2 + b.d2
  let t3 := t2 / 2^64 + a.d3 + b.d3
  let t4 := t3 / 2^64 + a.d4 + b.d4
  let t5 := t4 / 2^64 + a.d5 + b.d5
  let raw : Scalar6x64 := ⟨t0 % 2^64, t1 % 2^64, t2 % 2^64, t3 % 2^64, t4 % 2^64, t5 % 2^64⟩
  let carry := t5 / 2^64
  let ov := carry + if checkOverflow raw then 1 else 0
  (reduce raw ov, ov)

/-- Correctness & validity of `secp384k1_scalar_add`:
    `overflow ∈ {0, 1}`, result is `Valid`, and `(add a b).1.val = (a.val + b.val) % N`. -/
theorem add_correct {a b : Scalar6x64} (ha : a.Valid) (hb : b.Valid) :
    let (r, ov) := add a b
    r.Valid ∧ r.val = (a.val + b.val) % N ∧ ov ≤ 1 ∧ ov = (a.val + b.val) / N := by
  rcases ha with ⟨⟨a0, a1, a2, a3, a4, a5⟩, hav⟩
  rcases hb with ⟨⟨b0, b1, b2, b3, b4, b5⟩, hbv⟩
  unfold add
  let t0 := a.d0 + b.d0
  let t1 := t0 / 2^64 + a.d1 + b.d1
  let t2 := t1 / 2^64 + a.d2 + b.d2
  let t3 := t2 / 2^64 + a.d3 + b.d3
  let t4 := t3 / 2^64 + a.d4 + b.d4
  let t5 := t4 / 2^64 + a.d5 + b.d5
  let raw : Scalar6x64 := ⟨t0 % 2^64, t1 % 2^64, t2 % 2^64, t3 % 2^64, t4 % 2^64, t5 % 2^64⟩
  have hraw_limbs : raw.Limbs64 :=
    ⟨mod64_lt _, mod64_lt _, mod64_lt _, mod64_lt _, mod64_lt _, mod64_lt _⟩
  have hraw_sum : raw.val + (t5 / 2^64) * 2^384 = a.val + b.val := by
    have e0 := mod64_add_div t0
    have e1 := mod64_add_div t1
    have e2 := mod64_add_div t2
    have e3 := mod64_add_div t3
    have e4 := mod64_add_div t4
    have e5 := mod64_add_div t5
    have q0 : t0 = a.d0 + b.d0 := rfl
    have q1 : t1 = t0 / 2^64 + a.d1 + b.d1 := rfl
    have q2 : t2 = t1 / 2^64 + a.d2 + b.d2 := rfl
    have q3 : t3 = t2 / 2^64 + a.d3 + b.d3 := rfl
    have q4 : t4 = t3 / 2^64 + a.d4 + b.d4 := rfl
    have q5 : t5 = t4 / 2^64 + a.d5 + b.d5 := rfl
    unfold raw Scalar6x64.val; dsimp only
    clear_value t0 t1 t2 t3 t4 t5
    omega
  have hchk := checkOverflow_iff hraw_limbs
  have hred := reduce_val raw (t5 / 2^64 + if checkOverflow raw then 1 else 0)
  have hnc := n_plus_nc
  have hraw_lt : raw.val < 2^384 := Scalar6x64.val_lt_pow384 hraw_limbs
  have hov_eq : t5 / 2^64 + (if checkOverflow raw then 1 else 0) = (a.val + b.val) / N := by
    clear_value t0 t1 t2 t3 t4 t5 raw
    by_cases hco : checkOverflow raw = true
    · have hge : raw.val ≥ N := hchk.mp hco
      simp only [hco, ↓reduceIte]
      unfold N at *; omega
    · have hlt : raw.val < N := by
        have := mt hchk.mpr hco; omega
      simp only [hco, Bool.false_eq_true, ↓reduceIte]
      unfold N at *; omega
  have hov_le : t5 / 2^64 + (if checkOverflow raw then 1 else 0) ≤ 1 := by
    rw [hov_eq]; clear_value t0 t1 t2 t3 t4 t5 raw; unfold N at *; omega
  change (reduce raw (t5 / 2^64 + if checkOverflow raw then 1 else 0)).Valid ∧
         (reduce raw (t5 / 2^64 + if checkOverflow raw then 1 else 0)).val = (a.val + b.val) % N ∧
         t5 / 2^64 + (if checkOverflow raw then 1 else 0) ≤ 1 ∧
         t5 / 2^64 + (if checkOverflow raw then 1 else 0) = (a.val + b.val) / N
  have hres_eq : (raw.val + ((a.val + b.val) / N) * N_C) % 2^384 = (a.val + b.val) % N := by
    have hq_le : (a.val + b.val) / N ≤ 1 := by rw [← hov_eq]; exact hov_le
    clear_value t0 t1 t2 t3 t4 t5 raw
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hq_le with h0 | h1
    · rw [h0]; unfold N N_C at *; omega
    · rw [h1]; unfold N N_C at *; omega
  refine ⟨⟨hred.1, ?_⟩, ?_, hov_le, hov_eq⟩
  · rw [hred.2, hov_eq, hres_eq]; exact Nat.mod_lt _ n_pos
  · rw [hred.2, hov_eq, hres_eq]

/-- Exact model of `secp384k1_scalar_negate` (`src/scalar_6x64_impl.h:207`). -/
def negate (a : Scalar6x64) : Scalar6x64 :=
  if a.d0 == 0 && a.d1 == 0 && a.d2 == 0 && a.d3 == 0 && a.d4 == 0 && a.d5 == 0 then
    ⟨0, 0, 0, 0, 0, 0⟩
  else
    let t0 := (2^64 - 1 - a.d0) + (N0 + 1)
    let t1 := t0 / 2^64 + (2^64 - 1 - a.d1) + N1
    let t2 := t1 / 2^64 + (2^64 - 1 - a.d2) + N2
    let t3 := t2 / 2^64 + (2^64 - 1 - a.d3) + N3
    let t4 := t3 / 2^64 + (2^64 - 1 - a.d4) + N4
    let t5 := t4 / 2^64 + (2^64 - 1 - a.d5) + N5
    ⟨t0 % 2^64, t1 % 2^64, t2 % 2^64, t3 % 2^64, t4 % 2^64, t5 % 2^64⟩

/-- Correctness & validity of `secp384k1_scalar_negate`. -/
theorem negate_correct {a : Scalar6x64} (ha : a.Valid) :
    (negate a).Valid ∧ (negate a).val = (N - a.val) % N := by
  rcases ha with ⟨⟨a0, a1, a2, a3, a4, a5⟩, hav⟩
  unfold negate
  by_cases hz : (a.d0 == 0 && a.d1 == 0 && a.d2 == 0 && a.d3 == 0 && a.d4 == 0 && a.d5 == 0) = true
  · simp only [hz]
    simp only [Bool.and_eq_true, beq_iff_eq] at hz
    rcases hz with ⟨⟨⟨⟨⟨z0, z1⟩, z2⟩, z3⟩, z4⟩, z5⟩
    simp only [Scalar6x64.Valid, Scalar6x64.Limbs64, Scalar6x64.val, z0, z1, z2, z3, z4, z5]
    refine ⟨⟨⟨by decide, by decide, by decide, by decide, by decide, by decide⟩, by decide⟩, ?_⟩
    simp [Nat.sub_zero]
  · simp only [hz]
    have hnz : a.val > 0 := by
      unfold Scalar6x64.val
      simp only [Bool.and_eq_true, beq_iff_eq] at hz
      have : a.d0 ≠ 0 ∨ a.d1 ≠ 0 ∨ a.d2 ≠ 0 ∨ a.d3 ≠ 0 ∨ a.d4 ≠ 0 ∨ a.d5 ≠ 0 := by grind
      omega
    let t0 := (2^64 - 1 - a.d0) + (N0 + 1)
    let t1 := t0 / 2^64 + (2^64 - 1 - a.d1) + N1
    let t2 := t1 / 2^64 + (2^64 - 1 - a.d2) + N2
    let t3 := t2 / 2^64 + (2^64 - 1 - a.d3) + N3
    let t4 := t3 / 2^64 + (2^64 - 1 - a.d4) + N4
    let t5 := t4 / 2^64 + (2^64 - 1 - a.d5) + N5
    let res : Scalar6x64 := ⟨t0 % 2^64, t1 % 2^64, t2 % 2^64, t3 % 2^64, t4 % 2^64, t5 % 2^64⟩
    have hval : res.val = N - a.val := by
      have e0 := mod64_add_div t0
      have e1 := mod64_add_div t1
      have e2 := mod64_add_div t2
      have e3 := mod64_add_div t3
      have e4 := mod64_add_div t4
      have e5 := mod64_add_div t5
      have q0 : t0 = (2^64 - 1 - a.d0) + (N0 + 1) := rfl
      have q1 : t1 = t0 / 2^64 + (2^64 - 1 - a.d1) + N1 := rfl
      have q2 : t2 = t1 / 2^64 + (2^64 - 1 - a.d2) + N2 := rfl
      have q3 : t3 = t2 / 2^64 + (2^64 - 1 - a.d3) + N3 := rfl
      have q4 : t4 = t3 / 2^64 + (2^64 - 1 - a.d4) + N4 := rfl
      have q5 : t5 = t4 / 2^64 + (2^64 - 1 - a.d5) + N5 := rfl
      have hsum : res.val + (t5 / 2^64) * 2^384 = 2^384 + N - a.val := by
        have hnl := n_limbs_eq
        unfold res Scalar6x64.val at *
        dsimp only at *
        clear_value t0 t1 t2 t3 t4 t5
        omega
      have hres_lt : res.val < 2^384 := by
        have m0 := mod64_lt t0; have m1 := mod64_lt t1; have m2 := mod64_lt t2
        have m3 := mod64_lt t3; have m4 := mod64_lt t4; have m5 := mod64_lt t5
        unfold res Scalar6x64.val; dsimp only
        clear_value t0 t1 t2 t3 t4 t5; omega
      clear_value t0 t1 t2 t3 t4 t5 res
      unfold N at *; omega
    have hlimbs : res.Limbs64 :=
      ⟨mod64_lt _, mod64_lt _, mod64_lt _, mod64_lt _, mod64_lt _, mod64_lt _⟩
    change res.Valid ∧ res.val = (N - a.val) % N
    refine ⟨⟨hlimbs, ?_⟩, ?_⟩
    · rw [hval]; clear_value t0 t1 t2 t3 t4 t5 res; omega
    · rw [hval]; exact (Nat.mod_eq_of_lt (by clear_value t0 t1 t2 t3 t4 t5 res; omega)).symm

/-- Exact model of `secp384k1_scalar_half` (`src/scalar_6x64_impl.h:234`). -/
def half (a : Scalar6x64) : Scalar6x64 :=
  let odd := a.d0 % 2
  let t0 := (a.d0 / 2 + (a.d1 % 2) * 2^63) + odd * (NH0 + 1)
  let t1 := t0 / 2^64 + (a.d1 / 2 + (a.d2 % 2) * 2^63) + odd * NH1
  let t2 := t1 / 2^64 + (a.d2 / 2 + (a.d3 % 2) * 2^63) + odd * NH2
  let t3 := t2 / 2^64 + (a.d3 / 2 + (a.d4 % 2) * 2^63) + odd * NH3
  let t4 := t3 / 2^64 + (a.d4 / 2 + (a.d5 % 2) * 2^63) + odd * NH4
  let t5 := t4 / 2^64 + (a.d5 / 2) + odd * NH5
  ⟨t0 % 2^64, t1 % 2^64, t2 % 2^64, t3 % 2^64, t4 % 2^64, t5⟩

/-- Correctness & validity of `secp384k1_scalar_half`:
    no carry out of `t5` (matching `VERIFY_CHECK`), result is `Valid`,
    and `2 * (half a).val ≡ a.val (mod N)`. -/
theorem half_correct {a : Scalar6x64} (ha : a.Valid) :
    (half a).Valid ∧
    2 * (half a).val = a.val + (a.d0 % 2) * N ∧
    (2 * (half a).val) % N = a.val := by
  rcases ha with ⟨⟨a0, a1, a2, a3, a4, a5⟩, hav⟩
  let odd := a.d0 % 2
  let t0 := (a.d0 / 2 + (a.d1 % 2) * 2^63) + odd * (NH0 + 1)
  let t1 := t0 / 2^64 + (a.d1 / 2 + (a.d2 % 2) * 2^63) + odd * NH1
  let t2 := t1 / 2^64 + (a.d2 / 2 + (a.d3 % 2) * 2^63) + odd * NH2
  let t3 := t2 / 2^64 + (a.d3 / 2 + (a.d4 % 2) * 2^63) + odd * NH3
  let t4 := t3 / 2^64 + (a.d4 / 2 + (a.d5 % 2) * 2^63) + odd * NH4
  let t5 := t4 / 2^64 + (a.d5 / 2) + odd * NH5
  have h2 : 2 * (half a).val = a.val + (a.d0 % 2) * N := by
    have e0 := mod64_add_div t0
    have e1 := mod64_add_div t1
    have e2 := mod64_add_div t2
    have e3 := mod64_add_div t3
    have e4 := mod64_add_div t4
    have q0 : t0 = (a.d0 / 2 + (a.d1 % 2) * 2^63) + odd * (NH0 + 1) := rfl
    have q1 : t1 = t0 / 2^64 + (a.d1 / 2 + (a.d2 % 2) * 2^63) + odd * NH1 := rfl
    have q2 : t2 = t1 / 2^64 + (a.d2 / 2 + (a.d3 % 2) * 2^63) + odd * NH2 := rfl
    have q3 : t3 = t2 / 2^64 + (a.d3 / 2 + (a.d4 % 2) * 2^63) + odd * NH3 := rfl
    have q4 : t4 = t3 / 2^64 + (a.d4 / 2 + (a.d5 % 2) * 2^63) + odd * NH4 := rfl
    have q5 : t5 = t4 / 2^64 + (a.d5 / 2) + odd * NH5 := rfl
    have hnh := nh_limbs_eq
    have h2nh := two_nh_plus_one
    have hodd : odd = a.d0 % 2 := rfl
    have hval_half : (half a).val = t0 % 2^64 + (t1 % 2^64) * 2^64 + (t2 % 2^64) * 2^128 +
        (t3 % 2^64) * 2^192 + (t4 % 2^64) * 2^256 + t5 * 2^320 := rfl
    rw [hval_half]
    clear hval_half hav
    unfold Scalar6x64.val at *
    clear_value t0 t1 t2 t3 t4 t5 odd
    have d0 : a.d0 % 2 + (a.d0 / 2) * 2 = a.d0 := by omega
    have d1 : a.d1 % 2 + (a.d1 / 2) * 2 = a.d1 := by omega
    have d2 : a.d2 % 2 + (a.d2 / 2) * 2 = a.d2 := by omega
    have d3 : a.d3 % 2 + (a.d3 / 2) * 2 = a.d3 := by omega
    have d4 : a.d4 % 2 + (a.d4 / 2) * 2 = a.d4 := by omega
    have d5 : a.d5 % 2 + (a.d5 / 2) * 2 = a.d5 := by omega
    have hodd_val : odd = 0 ∨ odd = 1 := by omega
    rw [← hodd]
    unfold NH0 NH1 NH2 NH3 NH4 NH5 at *
    rcases hodd_val with rfl | rfl <;> omega
  have hval_lt_N : (half a).val < N := by
    clear_value t0 t1 t2 t3 t4 t5 odd
    have : a.d0 % 2 ≤ 1 := by omega
    unfold N at *; omega
  have hlimbs : (half a).Limbs64 := by
    have h5lt : t5 < 2^64 := by
      have hge : t5 * 2^320 ≤ (half a).val := by
        unfold half Scalar6x64.val; dsimp only
        change t5 * 2^320 ≤ t0 % 2^64 + t1 % 2^64 * 2^64 + t2 % 2^64 * 2^128 + t3 % 2^64 * 2^192 + t4 % 2^64 * 2^256 + t5 * 2^320
        clear_value t0 t1 t2 t3 t4 t5 odd; omega
      have hNlt : N < 2^384 := by decide
      clear_value t0 t1 t2 t3 t4 t5 odd; omega
    unfold half Scalar6x64.Limbs64
    dsimp only
    exact ⟨mod64_lt _, mod64_lt _, mod64_lt _, mod64_lt _, mod64_lt _, h5lt⟩
  refine ⟨⟨hlimbs, hval_lt_N⟩, h2, ?_⟩
  rw [h2, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hav]

/-- Exact 3-stage 768-bit reduction matching `secp384k1_scalar_reduce_768` (`src/scalar_6x64_impl.h:377`).
    Works directly on the 12 64-bit limbs of a 768-bit integer `l` (representing `a.val * b.val`). -/
def reduce768 (l : Nat) : Scalar6x64 :=
  let lo6 := l % 2^384
  let hi6 := l / 2^384
  -- Stage 1: Reduce 768 bits into 577: m = l[0..5] + l[6..11] * N_C
  let m := lo6 + hi6 * N_C
  let m_lo := m % 2^384
  let m_hi := m / 2^384
  -- Stage 2: Reduce 577 bits into 386: p = m[0..5] + m[6..9] * N_C
  let p := m_lo + m_hi * N_C
  let p_lo := p % 2^384
  let p6 := p / 2^384
  -- Stage 3: Reduce 386 bits into 384: r_raw = p[0..5] + p6 * N_C
  let r_sum := p_lo + p6 * N_C
  let r_lo := r_sum % 2^384
  let c := r_sum / 2^384
  let raw : Scalar6x64 :=
    ⟨r_lo % 2^64,
     (r_lo / 2^64) % 2^64,
     (r_lo / 2^128) % 2^64,
     (r_lo / 2^192) % 2^64,
     (r_lo / 2^256) % 2^64,
     (r_lo / 2^320) % 2^64⟩
  let ov := c + if checkOverflow raw then 1 else 0
  reduce raw ov

private theorem limbs6_val (x : Nat) (hx : x < 2^384) :
    (⟨x % 2^64, (x / 2^64) % 2^64, (x / 2^128) % 2^64,
      (x / 2^192) % 2^64, (x / 2^256) % 2^64, (x / 2^320) % 2^64⟩ : Scalar6x64).val = x := by
  unfold Scalar6x64.val; dsimp only; omega

/-- Proof of all intermediate C `VERIFY_CHECK` bounds (`m9 ≤ 1`, `p6 ≤ 3`, `c + ov ≤ 1`)
    and exact functional correctness of `secp384k1_scalar_reduce_768` for any `l < 2^768`! -/
theorem reduce768_correct {l : Nat} (hl : l < 2^768) :
    let m := l % 2^384 + (l / 2^384) * N_C
    let p := m % 2^384 + (m / 2^384) * N_C
    let r_sum := p % 2^384 + (p / 2^384) * N_C
    m / 2^576 ≤ 1 ∧
    p / 2^384 ≤ 3 ∧
    r_sum / 2^384 ≤ 1 ∧
    (reduce768 l).Valid ∧
    (reduce768 l).val = l % N := by
  have hnc := n_plus_nc
  let m := l % 2^384 + (l / 2^384) * N_C
  let p := m % 2^384 + (m / 2^384) * N_C
  let r_sum := p % 2^384 + (p / 2^384) * N_C
  have hm_mod : m + (l / 2^384) * N = l := by
    have : l % 2^384 + (l / 2^384) * 2^384 = l := by omega
    calc m + (l / 2^384) * N
        = l % 2^384 + (l / 2^384) * (N_C + N) := by dsimp only [m]; grind
      _ = l % 2^384 + (l / 2^384) * 2^384 := by rw [Nat.add_comm N_C N, hnc]
      _ = l := this
  have hp_mod : p + (m / 2^384) * N = m := by
    have : m % 2^384 + (m / 2^384) * 2^384 = m := by omega
    calc p + (m / 2^384) * N
        = m % 2^384 + (m / 2^384) * (N_C + N) := by dsimp only [p]; grind
      _ = m % 2^384 + (m / 2^384) * 2^384 := by rw [Nat.add_comm N_C N, hnc]
      _ = m := this
  have hr_mod : r_sum + (p / 2^384) * N = p := by
    have : p % 2^384 + (p / 2^384) * 2^384 = p := by omega
    calc r_sum + (p / 2^384) * N
        = p % 2^384 + (p / 2^384) * (N_C + N) := by dsimp only [r_sum]; grind
      _ = p % 2^384 + (p / 2^384) * 2^384 := by rw [Nat.add_comm N_C N, hnc]
      _ = p := this
  have hl_mod : r_sum % N = l % N := by
    rw [← hm_mod, Nat.add_mul_mod_self_right, ← hp_mod, Nat.add_mul_mod_self_right,
        ← hr_mod, Nat.add_mul_mod_self_right]
  have hN_C_val : N_C = 2^384 - N := rfl
  have hN_lt_384 : N < 2^384 := by decide
  have hm_bound : m < 2^384 + 2^384 * N_C := by
    have hhi : l / 2^384 < 2^384 := Nat.div_lt_of_lt_mul (by exact hl)
    have hlo : l % 2^384 < 2^384 := Nat.mod_lt _ (by decide)
    have hmul : (l / 2^384) * N_C ≤ (2^384 - 1) * N_C := Nat.mul_le_mul_right N_C (by omega)
    dsimp only [m]
    clear hm_mod hp_mod hr_mod hl_mod
    clear_value p r_sum
    unfold N_C N at *; omega
  have hm9 : m / 2^576 ≤ 1 := by
    have hlt2 : 2^384 + 2^384 * N_C < 2 * 2^576 := by decide
    exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (Nat.lt_trans hm_bound hlt2))
  have hm_hi : m / 2^384 ≤ N_C := by
    have heq : 2^384 + 2^384 * N_C = (N_C + 1) * 2^384 := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm, Nat.add_comm]
    have hlt' : m < 2^384 * (N_C + 1) := by rw [Nat.mul_comm, ← heq]; exact hm_bound
    exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul hlt')
  have hp_bound : p < 2^384 + N_C * N_C := by
    have hlo : m % 2^384 < 2^384 := Nat.mod_lt _ (by decide)
    have hmul : (m / 2^384) * N_C ≤ N_C * N_C := Nat.mul_le_mul_right N_C hm_hi
    dsimp only [p]
    exact Nat.add_lt_add_of_lt_of_le hlo hmul
  have hp6 : p / 2^384 ≤ 3 := by
    have hlt4 : 2^384 + N_C * N_C < 2^384 * 4 := by decide
    exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (Nat.lt_trans hp_bound hlt4))
  have hr_bound : r_sum < 2^384 + 3 * N_C := by
    have hmul : (p / 2^384) * N_C ≤ 3 * N_C := Nat.mul_le_mul_right N_C hp6
    have hlo : p % 2^384 < 2^384 := Nat.mod_lt _ (by decide)
    dsimp only [r_sum]
    exact Nat.add_lt_add_of_lt_of_le hlo hmul
  have hr_lt_2N : r_sum < 2 * N := by
    have hlt : 2^384 + 3 * N_C < 2 * N := by decide
    exact Nat.lt_trans hr_bound hlt
  have hc_le : r_sum / 2^384 ≤ 1 := by
    have hlt : 2^384 + 3 * N_C < 2^384 * 2 := by decide
    exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (Nat.lt_trans hr_bound hlt))
  -- Now finish with raw + reduce
  let r_lo := r_sum % 2^384
  have hr_lo_lt : r_lo < 2^384 := Nat.mod_lt _ (by decide)
  let raw : Scalar6x64 :=
    ⟨r_lo % 2^64, (r_lo / 2^64) % 2^64, (r_lo / 2^128) % 2^64,
     (r_lo / 2^192) % 2^64, (r_lo / 2^256) % 2^64, (r_lo / 2^320) % 2^64⟩
  have hraw_limbs : raw.Limbs64 :=
    ⟨mod64_lt _, mod64_lt _, mod64_lt _, mod64_lt _, mod64_lt _, mod64_lt _⟩
  have hraw_val : raw.val = r_lo := limbs6_val r_lo hr_lo_lt
  have hchk := checkOverflow_iff hraw_limbs
  have hred := reduce_val raw (r_sum / 2^384 + if checkOverflow raw then 1 else 0)
  have hdiv_r : r_lo + (r_sum / 2^384) * 2^384 = r_sum := by
    dsimp only [r_lo]; rw [Nat.mul_comm, Nat.mod_add_div]
  have hov : r_sum / 2^384 + (if checkOverflow raw then 1 else 0) = r_sum / N := by
    clear_value m p r_sum r_lo raw
    by_cases hco : checkOverflow raw = true
    · have hge : r_lo ≥ N := by rw [← hraw_val]; exact hchk.mp hco
      simp only [hco, ↓reduceIte]
      have hq0 : r_sum / 2^384 = 0 := by
        by_cases hne : r_sum / 2^384 = 0
        · exact hne
        · have hge1 : 1 ≤ r_sum / 2^384 := by omega
          have hmul : 2^384 ≤ (r_sum / 2^384) * 2^384 := by
            simpa using Nat.mul_le_mul_right (2^384) hge1
          omega
      have : r_sum = r_lo := by rw [← hdiv_r, hq0, Nat.zero_mul, Nat.add_zero]
      have hqN : r_sum / N = 1 := by
        have hlt2 : r_sum / N < 2 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hr_lt_2N)
        have hge1 : 1 ≤ r_sum / N := Nat.div_pos (by omega) n_pos
        omega
      omega
    · have hlt : r_lo < N := by rw [← hraw_val]; have := mt hchk.mpr hco; omega
      simp only [hco, Bool.false_eq_true, ↓reduceIte]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc_le with h0 | h1
      · have : r_sum = r_lo := by rw [← hdiv_r, h0, Nat.zero_mul, Nat.add_zero]
        rw [h0, Nat.div_eq_of_lt (by omega)]
      · have hgeN : N ≤ r_sum := by
          rw [← hdiv_r, h1, Nat.one_mul]
          exact Nat.le_trans (Nat.le_of_lt hN_lt_384) (Nat.le_add_left _ _)
        have hlt2 : r_sum / N < 2 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hr_lt_2N)
        have hge1 : 1 ≤ r_sum / N := Nat.div_pos hgeN n_pos
        omega
  have hmod_r : (r_lo + (r_sum / N) * N_C) % 2^384 = r_sum % N := by
    clear_value m p r_sum r_lo raw
    have hq_le : r_sum / N ≤ 1 := by
      have : r_sum / N < 2 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hr_lt_2N)
      omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hq_le with h0 | h1
    · have hr_lt_N : r_sum < N := by
        have hdm := Nat.div_add_mod r_sum N
        have hlt := Nat.mod_lt r_sum n_pos
        rw [h0] at hdm; omega
      have hr_lt_384 : r_sum < 2^384 := Nat.lt_trans hr_lt_N hN_lt_384
      have hq2 : r_sum / 2^384 = 0 := Nat.div_eq_of_lt hr_lt_384
      have hr_eq : r_lo = r_sum := by rw [← hdiv_r, hq2]; omega
      rw [h0, Nat.zero_mul, Nat.add_zero, hr_eq, Nat.mod_eq_of_lt hr_lt_384, Nat.mod_eq_of_lt hr_lt_N]
    · have hgeN : N ≤ r_sum := by
        have hdm := Nat.div_add_mod r_sum N
        rw [h1] at hdm; omega
      have hsub_lt_N : r_sum - N < N := by omega
      have hsub_lt_384 : r_sum - N < 2^384 := Nat.lt_trans hsub_lt_N hN_lt_384
      have hsub : r_sum % N = r_sum - N := by
        have heq : r_sum = (r_sum - N) + 1 * N := by omega
        calc r_sum % N = ((r_sum - N) + 1 * N) % N := congrArg (· % N) heq
          _ = (r_sum - N) % N := Nat.add_mul_mod_self_right _ _ _
          _ = r_sum - N := Nat.mod_eq_of_lt hsub_lt_N
      rw [h1, Nat.one_mul, hsub]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc_le with c0 | c1
      · have hr_eq : r_lo = r_sum := by rw [← hdiv_r, c0]; omega
        have heq : r_lo + N_C = (r_sum - N) + 1 * 2^384 := by omega
        rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hsub_lt_384]
      · have heq : r_lo + N_C = r_sum - N := by rw [← hdiv_r, c1] at hgeN ⊢; omega
        rw [heq, Nat.mod_eq_of_lt hsub_lt_384]
  change m / 2^576 ≤ 1 ∧ p / 2^384 ≤ 3 ∧ r_sum / 2^384 ≤ 1 ∧
         (reduce raw (r_sum / 2^384 + if checkOverflow raw then 1 else 0)).Valid ∧
         (reduce raw (r_sum / 2^384 + if checkOverflow raw then 1 else 0)).val = l % N
  refine ⟨hm9, hp6, hc_le, ⟨hred.1, ?_⟩, ?_⟩
  · rw [hred.2, hov, hraw_val, hmod_r]; exact Nat.mod_lt _ n_pos
  · rw [hred.2, hov, hraw_val, hmod_r, hl_mod]

/-- Full scalar multiplication `a * b mod N` matching `secp384k1_scalar_mul`. -/
def mul (a b : Scalar6x64) : Scalar6x64 :=
  reduce768 (a.val * b.val)

theorem mul_correct {a b : Scalar6x64} (ha : a.Valid) (hb : b.Valid) :
    (mul a b).Valid ∧ (mul a b).val = (a.val * b.val) % N := by
  have ha_lt : a.val < 2^384 := Scalar6x64.val_lt_pow384 ha.1
  have hb_lt : b.val < 2^384 := Scalar6x64.val_lt_pow384 hb.1
  have hprod : a.val * b.val < 2^768 := by
    calc a.val * b.val < 2^384 * 2^384 := Nat.mul_lt_mul'' ha_lt hb_lt
      _ = 2^768 := by decide
  have h := reduce768_correct hprod
  exact ⟨h.2.2.2.1, h.2.2.2.2⟩

end Secp384k1.Scalar6x64
