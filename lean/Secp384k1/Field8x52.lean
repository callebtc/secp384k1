import Secp384k1.Params

set_option exponentiation.threshold 1024

namespace Secp384k1.Field8x52

/-- 8-limb radix-52 representation of a field element in `F_p`,
    matching `secp384k1_fe` in `src/field_8x52.h`. -/
structure Fe8x52 where
  n0 : Nat
  n1 : Nat
  n2 : Nat
  n3 : Nat
  n4 : Nat
  n5 : Nat
  n6 : Nat
  n7 : Nat
  deriving DecidableEq, Repr

/-- Packed 6x64 storage representation matching `secp384k1_fe_storage`. -/
structure FeStorage where
  s0 : Nat
  s1 : Nat
  s2 : Nat
  s3 : Nat
  s4 : Nat
  s5 : Nat
  deriving DecidableEq, Repr

/-- Integer value represented by an 8x52 field element. -/
def Fe8x52.val (a : Fe8x52) : Nat :=
  a.n0
  + a.n1 * 2^52
  + a.n2 * 2^104
  + a.n3 * 2^156
  + a.n4 * 2^208
  + a.n5 * 2^260
  + a.n6 * 2^312
  + a.n7 * 2^364

/-- Magnitude-`m` bound matching `secp384k1_fe_impl_verify` in `src/field_8x52_impl.h`. -/
def Fe8x52.Bounded (a : Fe8x52) (m : Nat) : Prop :=
  a.n0 ≤ M52 * (2 * m) ∧
  a.n1 ≤ M52 * (2 * m) ∧
  a.n2 ≤ M52 * (2 * m) ∧
  a.n3 ≤ M52 * (2 * m) ∧
  a.n4 ≤ M52 * (2 * m) ∧
  a.n5 ≤ M52 * (2 * m) ∧
  a.n6 ≤ M52 * (2 * m) ∧
  a.n7 ≤ M20 * (2 * m)

/-- Bit-width precondition for `secp384k1_fe_mul_inner` / `secp384k1_fe_sqr_inner`
    (`VERIFY_BITS(a[0..6], 56)`, `VERIFY_BITS(a[7], 24)`). -/
def Fe8x52.MulInput (a : Fe8x52) : Prop :=
  a.n0 < 2^56 ∧ a.n1 < 2^56 ∧ a.n2 < 2^56 ∧ a.n3 < 2^56 ∧
  a.n4 < 2^56 ∧ a.n5 < 2^56 ∧ a.n6 < 2^56 ∧ a.n7 < 2^24

/-- Any field element with magnitude `m ≤ 8` satisfies `MulInput`. -/
theorem Fe8x52.bounded_to_mulInput {a : Fe8x52} {m : Nat} (hm : m ≤ 8) (hb : a.Bounded m) :
    a.MulInput := by
  rcases hb with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  unfold MulInput M52 M20 at *
  omega

/-- Canonical normalized representation: limbs fit in 52/20 bits and value `< P`. -/
def Fe8x52.Normalized (a : Fe8x52) : Prop :=
  a.n0 ≤ M52 ∧ a.n1 ≤ M52 ∧ a.n2 ≤ M52 ∧ a.n3 ≤ M52 ∧
  a.n4 ≤ M52 ∧ a.n5 ≤ M52 ∧ a.n6 ≤ M52 ∧ a.n7 ≤ M20 ∧
  a.val < P

theorem Fe8x52.normalized_to_bounded {a : Fe8x52} (h : a.Normalized) : a.Bounded 1 := by
  rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, _⟩
  unfold Bounded M52 M20 at *
  omega

/-- `2^384 ≡ C0 (mod P)` -/
theorem pow384_mod_P : 2^384 % P = C0 := by decide

/-- `2^416 ≡ R_CONST (mod P)` -/
theorem pow416_mod_P : 2^416 % P = R_CONST := by decide

/-- Helper: `a * 2^384 ≡ a * C0 (mod P)`. -/
theorem mul_pow384_mod_P (x : Nat) : (x * 2^384) % P = (x * C0) % P := by
  rw [Nat.mul_mod, pow384_mod_P, Nat.mul_mod x C0, Nat.mod_eq_of_lt (by decide : C0 < P)]

/-- Helper: `a * 2^416 ≡ a * R_CONST (mod P)`. -/
theorem mul_pow416_mod_P (x : Nat) : (x * 2^416) % P = (x * R_CONST) % P := by
  rw [Nat.mul_mod, pow416_mod_P, Nat.mul_mod x R_CONST, Nat.mod_eq_of_lt (by decide : R_CONST < P)]

/-- Exact model of `secp384k1_fe_impl_normalize_weak` (`src/field_8x52_impl.h:89`). -/
def normalizeWeak (r : Fe8x52) : Fe8x52 :=
  let x  := r.n7 / 2^20
  let t7 := r.n7 % 2^20
  let t0 := r.n0 + x * C0
  let t1 := r.n1 + t0 / 2^52; let t0 := t0 % 2^52
  let t2 := r.n2 + t1 / 2^52; let t1 := t1 % 2^52
  let t3 := r.n3 + t2 / 2^52; let t2 := t2 % 2^52
  let t4 := r.n4 + t3 / 2^52; let t3 := t3 % 2^52
  let t5 := r.n5 + t4 / 2^52; let t4 := t4 % 2^52
  let t6 := r.n6 + t5 / 2^52; let t5 := t5 % 2^52
  let t7 := t7   + t6 / 2^52; let t6 := t6 % 2^52
  ⟨t0, t1, t2, t3, t4, t5, t6, t7⟩

/-- Exact algebraic relation for `normalizeWeak`:
    `a.val = (normalizeWeak a).val + (a.n7 / 2^20) * P`. -/
theorem normalizeWeak_val_eq (a : Fe8x52) :
    (normalizeWeak a).val + (a.n7 / 2^20) * P = a.val := by
  unfold normalizeWeak Fe8x52.val P C0
  dsimp only
  omega

/-- `normalizeWeak` preserves value modulo `P` unconditionally. -/
theorem normalizeWeak_val_mod (a : Fe8x52) :
    (normalizeWeak a).val % P = a.val % P := by
  have h := normalizeWeak_val_eq a
  rw [← h, Nat.add_mul_mod_self_right]

/-- For any magnitude `m ≤ 32` (the maximum allowed in `libsecp384k1`),
    `normalizeWeak` never overflows `uint64_t`, satisfies `VERIFY_CHECK(t7 >> 21 == 0)`,
    and produces a `Bounded 1` result. -/
theorem normalizeWeak_bounds {a : Fe8x52} {m : Nat} (hm : m ≤ 32) (hb : a.Bounded m) :
    let r := normalizeWeak a
    r.n0 ≤ M52 ∧ r.n1 ≤ M52 ∧ r.n2 ≤ M52 ∧ r.n3 ≤ M52 ∧
    r.n4 ≤ M52 ∧ r.n5 ≤ M52 ∧ r.n6 ≤ M52 ∧ r.n7 ≤ M20 + 65 ∧ r.n7 < 2^21 ∧
    a.n0 + (a.n7 / 2^20) * C0 < 2^64 ∧
    r.Bounded 1 := by
  rcases hb with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  unfold normalizeWeak Fe8x52.Bounded M52 M20 C0 at *
  dsimp only at *
  omega

/-- Second carry-propagation pass of `secp384k1_fe_impl_normalize`. -/
def normalizeStep (w : Fe8x52) (x : Nat) : Fe8x52 :=
  let t0 := w.n0 + x * C0
  let t1 := w.n1 + t0 / 2^52; let t0 := t0 % 2^52
  let t2 := w.n2 + t1 / 2^52; let t1 := t1 % 2^52
  let t3 := w.n3 + t2 / 2^52; let t2 := t2 % 2^52
  let t4 := w.n4 + t3 / 2^52; let t3 := t3 % 2^52
  let t5 := w.n5 + t4 / 2^52; let t4 := t4 % 2^52
  let t6 := w.n6 + t5 / 2^52; let t5 := t5 % 2^52
  let t7 := (w.n7 + t6 / 2^52) % 2^20; let t6 := t6 % 2^52
  ⟨t0, t1, t2, t3, t4, t5, t6, t7⟩

/-- Exact model of `secp384k1_fe_impl_normalize` (`src/field_8x52_impl.h:52`). -/
def normalize (r : Fe8x52) : Fe8x52 :=
  let w := normalizeWeak r
  let isGeP : Bool :=
    (w.n7 / 2^20 != 0) ||
    ((w.n7 == M20) && (w.n1 == M52) && (w.n2 == M52) &&
     (w.n3 == M52) && (w.n4 == M52) && (w.n5 == M52) && (w.n6 == M52) && (w.n0 >= P0))
  normalizeStep w (if isGeP then 1 else 0)

private theorem normalizeStep_one {w : Fe8x52} (hge : w.val ≥ P) (hlt : w.val < 2 * P) :
    (normalizeStep w 1).Normalized ∧ (normalizeStep w 1).val = w.val - P := by
  let t0 := w.n0 + C0
  let t1 := w.n1 + t0 / 2^52
  let t2 := w.n2 + t1 / 2^52
  let t3 := w.n3 + t2 / 2^52
  let t4 := w.n4 + t3 / 2^52
  let t5 := w.n5 + t4 / 2^52
  let t6 := w.n6 + t5 / 2^52
  let t7 := w.n7 + t6 / 2^52
  have hstep : normalizeStep w 1 = ⟨t0 % 2^52, t1 % 2^52, t2 % 2^52, t3 % 2^52, t4 % 2^52, t5 % 2^52, t6 % 2^52, t7 % 2^20⟩ := by
    unfold normalizeStep; simp only [Nat.one_mul]; rfl
  have hdm : ∀ x : Nat, x % 2^52 + (x / 2^52) * 2^52 = x := fun x => by omega
  have hchain : (t0 % 2^52) + (t1 % 2^52) * 2^52 + (t2 % 2^52) * 2^104 + (t3 % 2^52) * 2^156 +
      (t4 % 2^52) * 2^208 + (t5 % 2^52) * 2^260 + (t6 % 2^52) * 2^312 + t7 * 2^364 = w.val + C0 := by
    have e0 := hdm t0; have e1 := hdm t1; have e2 := hdm t2; have e3 := hdm t3
    have e4 := hdm t4; have e5 := hdm t5; have e6 := hdm t6
    have eq0 : t0 = w.n0 + C0 := rfl; have eq1 : t1 = w.n1 + t0 / 2^52 := rfl
    have eq2 : t2 = w.n2 + t1 / 2^52 := rfl; have eq3 : t3 = w.n3 + t2 / 2^52 := rfl
    have eq4 : t4 = w.n4 + t3 / 2^52 := rfl; have eq5 : t5 = w.n5 + t4 / 2^52 := rfl
    have eq6 : t6 = w.n6 + t5 / 2^52 := rfl; have eq7 : t7 = w.n7 + t6 / 2^52 := rfl
    unfold Fe8x52.val; clear_value t0 t1 t2 t3 t4 t5 t6 t7; omega
  have hlo_lt : (t0 % 2^52) + (t1 % 2^52) * 2^52 + (t2 % 2^52) * 2^104 + (t3 % 2^52) * 2^156 +
      (t4 % 2^52) * 2^208 + (t5 % 2^52) * 2^260 + (t6 % 2^52) * 2^312 < 2^364 := by
    have m0 := Nat.mod_lt t0 (by decide : 0 < 2^52); have m1 := Nat.mod_lt t1 (by decide : 0 < 2^52)
    have m2 := Nat.mod_lt t2 (by decide : 0 < 2^52); have m3 := Nat.mod_lt t3 (by decide : 0 < 2^52)
    have m4 := Nat.mod_lt t4 (by decide : 0 < 2^52); have m5 := Nat.mod_lt t5 (by decide : 0 < 2^52)
    have m6 := Nat.mod_lt t6 (by decide : 0 < 2^52)
    clear_value t0 t1 t2 t3 t4 t5 t6 t7; omega
  have hP : P + C0 = 2^384 := by decide
  have hcarry : t7 / 2^20 = 1 := by clear_value t0 t1 t2 t3 t4 t5 t6 t7; omega
  have hval : (normalizeStep w 1).val = w.val - P := by
    rw [hstep]; unfold Fe8x52.val; dsimp only
    have h20 : t7 = t7 % 2^20 + 2^20 := by
      have := Nat.mod_add_div t7 (2^20); rw [hcarry, Nat.mul_one] at this; exact this.symm
    have h384 : 2^20 * 2^364 = P + C0 := by decide
    have h1 : (t0 % 2^52) + (t1 % 2^52) * 2^52 + (t2 % 2^52) * 2^104 + (t3 % 2^52) * 2^156 +
        (t4 % 2^52) * 2^208 + (t5 % 2^52) * 2^260 + (t6 % 2^52) * 2^312 + (t7 % 2^20) * 2^364 + P + C0 = w.val + C0 := by
      rw [h20, Nat.add_mul, h384, ← Nat.add_assoc, ← Nat.add_assoc] at hchain
      exact hchain
    exact Nat.eq_sub_of_add_eq (Nat.add_right_cancel h1)
  have hmod52 : ∀ x : Nat, x % 2^52 ≤ M52 := fun x => Nat.le_of_lt_succ (Nat.mod_lt x (by decide))
  have hmod20 : ∀ x : Nat, x % 2^20 ≤ M20 := fun x => Nat.le_of_lt_succ (Nat.mod_lt x (by decide))
  refine ⟨?_, hval⟩
  rw [hstep]
  exact ⟨hmod52 _, hmod52 _, hmod52 _, hmod52 _, hmod52 _, hmod52 _, hmod52 _, hmod20 _, by rw [← hstep, hval]; omega⟩

private theorem normalizeStep_zero {w : Fe8x52}
    (w0 : w.n0 ≤ M52) (w1 : w.n1 ≤ M52) (w2 : w.n2 ≤ M52) (w3 : w.n3 ≤ M52)
    (w4 : w.n4 ≤ M52) (w5 : w.n5 ≤ M52) (w6 : w.n6 ≤ M52) (hlt : w.val < P) :
    normalizeStep w 0 = w ∧ w.Normalized := by
  have h7_lt : w.n7 < 2^20 := by unfold Fe8x52.val P at hlt; omega
  have h0_lt : w.n0 < 2^52 := by unfold M52 at w0; omega
  have h1_lt : w.n1 < 2^52 := by unfold M52 at w1; omega
  have h2_lt : w.n2 < 2^52 := by unfold M52 at w2; omega
  have h3_lt : w.n3 < 2^52 := by unfold M52 at w3; omega
  have h4_lt : w.n4 < 2^52 := by unfold M52 at w4; omega
  have h5_lt : w.n5 < 2^52 := by unfold M52 at w5; omega
  have h6_lt : w.n6 < 2^52 := by unfold M52 at w6; omega
  refine ⟨?_, ⟨w0, w1, w2, w3, w4, w5, w6, by unfold M20; omega, hlt⟩⟩
  unfold normalizeStep
  simp only [Nat.zero_mul, Nat.add_zero,
             Nat.div_eq_of_lt h0_lt, Nat.mod_eq_of_lt h0_lt,
             Nat.div_eq_of_lt h1_lt, Nat.mod_eq_of_lt h1_lt,
             Nat.div_eq_of_lt h2_lt, Nat.mod_eq_of_lt h2_lt,
             Nat.div_eq_of_lt h3_lt, Nat.mod_eq_of_lt h3_lt,
             Nat.div_eq_of_lt h4_lt, Nat.mod_eq_of_lt h4_lt,
             Nat.div_eq_of_lt h5_lt, Nat.mod_eq_of_lt h5_lt,
             Nat.div_eq_of_lt h6_lt, Nat.mod_eq_of_lt h6_lt,
             Nat.mod_eq_of_lt h7_lt]

/-- Proof that `normalize` produces a canonically `Normalized` result equal to `a.val % P`
    for ALL magnitude `m ≤ 32` (including the max allowed size from Issue #9!). -/
theorem normalize_correct {a : Fe8x52} {m : Nat} (hm : m ≤ 32) (hb : a.Bounded m) :
    (normalize a).Normalized ∧ (normalize a).val = a.val % P := by
  have hweak_mod := normalizeWeak_val_mod a
  have hweak_b := normalizeWeak_bounds hm hb
  dsimp only at hweak_b
  rcases hweak_b with ⟨w0, w1, w2, w3, w4, w5, w6, w7_tight, w7, _, _⟩
  generalize hw : normalizeWeak a = w at hweak_mod w0 w1 w2 w3 w4 w5 w6 w7_tight w7
  have hval_lt : w.val < 2 * P := by unfold Fe8x52.val P M52 M20 at *; omega
  have hcond : ((w.n7 / 2^20 != 0) ||
      ((w.n7 == M20) && (w.n1 == M52) && (w.n2 == M52) &&
       (w.n3 == M52) && (w.n4 == M52) && (w.n5 == M52) && (w.n6 == M52) && (w.n0 >= P0))) = decide (w.val ≥ P) := by
    unfold Fe8x52.val P M52 M20 P0 at *
    by_cases h : w.n0 + w.n1 * 2^52 + w.n2 * 2^104 + w.n3 * 2^156 + w.n4 * 2^208 + w.n5 * 2^260 + w.n6 * 2^312 + w.n7 * 2^364 ≥ 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe7b984b
    · simp only [h, decide_true, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, decide_eq_true_eq]
      omega
    · simp only [h, decide_false, Bool.or_eq_false_iff, Bool.and_eq_false_iff, bne_eq_false_iff_eq, beq_eq_false_iff_ne, decide_eq_false_iff_not]
      omega
  unfold normalize
  rw [hw]; dsimp only; rw [hcond]
  by_cases hge : w.val ≥ P
  · simp only [hge, decide_true, ↓reduceIte]
    have ⟨hn, hv⟩ := normalizeStep_one hge hval_lt
    have hmod_sub : w.val % P = w.val - P := by
      have h1 : w.val = (w.val - P) + 1 * P := by omega
      calc w.val % P = ((w.val - P) + 1 * P) % P := congrArg (· % P) h1
        _ = (w.val - P) % P := Nat.add_mul_mod_self_right _ _ _
        _ = w.val - P := Nat.mod_eq_of_lt (by omega)
    exact ⟨hn, by rw [hv, ← hweak_mod, hmod_sub]⟩
  · simp only [hge, decide_false, Bool.false_eq_true, ↓reduceIte]
    have ⟨heq, hn⟩ := normalizeStep_zero w0 w1 w2 w3 w4 w5 w6 (by omega)
    rw [heq]
    exact ⟨hn, by rw [← hweak_mod]; exact (Nat.mod_eq_of_lt (by omega)).symm⟩

/-- Exact model of `secp384k1_fe_impl_normalizes_to_zero` (`src/field_8x52_impl.h:148`). -/
def normalizesToZero (r : Fe8x52) : Bool :=
  let w := normalizeWeak r
  let isZero := (w.n0 == 0) && (w.n1 == 0) && (w.n2 == 0) && (w.n3 == 0) &&
                (w.n4 == 0) && (w.n5 == 0) && (w.n6 == 0) && (w.n7 == 0)
  let isP    := (w.n0 == P0) && (w.n1 == M52) && (w.n2 == M52) && (w.n3 == M52) &&
                (w.n4 == M52) && (w.n5 == M52) && (w.n6 == M52) && (w.n7 == M20)
  isZero || isP

theorem normalizesToZero_iff {a : Fe8x52} {m : Nat} (hm : m ≤ 32) (hb : a.Bounded m) :
    normalizesToZero a = true ↔ a.val % P = 0 := by
  have hweak_mod := normalizeWeak_val_mod a
  have hweak_b := normalizeWeak_bounds hm hb
  dsimp only at hweak_b
  rcases hweak_b with ⟨w0, w1, w2, w3, w4, w5, w6, w7_tight, w7, _, _⟩
  unfold normalizesToZero
  rw [← hweak_mod]
  generalize hw : normalizeWeak a = w at w0 w1 w2 w3 w4 w5 w6 w7_tight w7 ⊢
  dsimp only
  have hlt2P : w.val < 2 * P := by unfold Fe8x52.val P M52 M20 at *; omega
  have hmod0 : w.val % P = 0 ↔ w.val = 0 ∨ w.val = P := by
    constructor
    · intro h
      have hdiv := Nat.div_add_mod w.val P
      have hq : w.val / P < 2 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hlt2P)
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.le_of_lt_succ hq) with h0 | h1
      · left; rw [h0, h] at hdiv; omega
      · right; rw [h1, h] at hdiv; omega
    · rintro (h | h) <;> simp [h]
  rw [hmod0]
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
  unfold Fe8x52.val P P0 M52 M20 at *
  omega

/-- Exact model of `secp384k1_fe_impl_add` (`src/field_8x52_impl.h:338`). -/
def add (a b : Fe8x52) : Fe8x52 :=
  ⟨a.n0 + b.n0, a.n1 + b.n1, a.n2 + b.n2, a.n3 + b.n3,
   a.n4 + b.n4, a.n5 + b.n5, a.n6 + b.n6, a.n7 + b.n7⟩

theorem add_val (a b : Fe8x52) : (add a b).val = a.val + b.val := by
  unfold add Fe8x52.val; dsimp only; omega

theorem add_bounded {a b : Fe8x52} {m1 m2 : Nat} (ha : a.Bounded m1) (hb : b.Bounded m2) :
    (add a b).Bounded (m1 + m2) := by
  rcases ha with ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩
  rcases hb with ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩
  unfold add Fe8x52.Bounded M52 M20 at *
  dsimp only
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- Exact model of `secp384k1_fe_impl_negate_unchecked` (`src/field_8x52_impl.h:308`). -/
def negate (a : Fe8x52) (m : Nat) : Fe8x52 :=
  ⟨P0  * 2 * (m + 1) - a.n0,
   M52 * 2 * (m + 1) - a.n1,
   M52 * 2 * (m + 1) - a.n2,
   M52 * 2 * (m + 1) - a.n3,
   M52 * 2 * (m + 1) - a.n4,
   M52 * 2 * (m + 1) - a.n5,
   M52 * 2 * (m + 1) - a.n6,
   M20 * 2 * (m + 1) - a.n7⟩

/-- Negation never underflows or overflows `uint64_t`, satisfies `Bounded (m + 1)`,
    and `(negate a m).val + a.val = 2 * (m + 1) * P`. -/
theorem negate_correct {a : Fe8x52} {m : Nat} (hm : m ≤ 32) (ha : a.Bounded m) :
    (negate a m).Bounded (m + 1) ∧
    (negate a m).val + a.val = 2 * (m + 1) * P ∧
    P0 * 2 * (m + 1) ≥ a.n0 ∧
    M52 * 2 * (m + 1) < 2^64 := by
  rcases ha with ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩
  unfold negate Fe8x52.Bounded Fe8x52.val P P0 M52 M20 at *
  dsimp only at *
  omega

/-- Exact model of `secp384k1_fe_impl_half` (`src/field_8x52_impl.h:374`). -/
def half (a : Fe8x52) : Fe8x52 :=
  let odd := a.n0 % 2
  let t0 := a.n0 + odd * P0
  let t1 := a.n1 + odd * M52
  let t2 := a.n2 + odd * M52
  let t3 := a.n3 + odd * M52
  let t4 := a.n4 + odd * M52
  let t5 := a.n5 + odd * M52
  let t6 := a.n6 + odd * M52
  let t7 := a.n7 + odd * M20
  ⟨t0 / 2 + (t1 % 2) * 2^51,
   t1 / 2 + (t2 % 2) * 2^51,
   t2 / 2 + (t3 % 2) * 2^51,
   t3 / 2 + (t4 % 2) * 2^51,
   t4 / 2 + (t5 % 2) * 2^51,
   t5 / 2 + (t6 % 2) * 2^51,
   t6 / 2 + (t7 % 2) * 2^51,
   t7 / 2⟩

theorem half_correct {a : Fe8x52} {m : Nat} (_hm : m ≤ 32) (ha : a.Bounded m) :
    2 * (half a).val = a.val + (a.n0 % 2) * P ∧
    (2 * (half a).val) % P = a.val % P ∧
    (half a).Bounded ((m / 2) + 1) := by
  rcases ha with ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩
  have h1 : 2 * (half a).val = a.val + (a.n0 % 2) * P := by
    unfold half Fe8x52.val P P0 M52 M20 at *
    dsimp only at *
    omega
  refine ⟨h1, ?_, ?_⟩
  · rw [h1, Nat.add_mul_mod_self_right]
  · unfold half Fe8x52.Bounded P0 M52 M20 at *
    dsimp only at *
    omega

/-- Exact model of `secp384k1_fe_mul_inner` (`src/field_8x52_int128_impl.h:18`). -/
def mulInner (a b : Fe8x52) : Fe8x52 :=
  -- Top columns p13, p14
  let c := a.n6 * b.n7 + a.n7 * b.n6
  let p13_lo := c % 2^52
  let c := c / 2^52 + a.n7 * b.n7
  let c14 := c
  -- Limb 5: p5 + p13_lo * R
  let d := a.n0 * b.n5 + a.n1 * b.n4 + a.n2 * b.n3 + a.n3 * b.n2 + a.n4 * b.n1 + a.n5 * b.n0 + p13_lo * R_CONST
  let t5 := d % 2^52
  let d := d / 2^52
  -- Limb 6: d + p6 + c14 * R
  let d := d + a.n0 * b.n6 + a.n1 * b.n5 + a.n2 * b.n4 + a.n3 * b.n3 + a.n4 * b.n2 + a.n5 * b.n1 + a.n6 * b.n0 + c14 * R_CONST
  let t6 := d % 2^52
  let d := d / 2^52
  -- Limb 7: d + p7
  let d := d + a.n0 * b.n7 + a.n1 * b.n6 + a.n2 * b.n5 + a.n3 * b.n4 + a.n4 * b.n3 + a.n5 * b.n2 + a.n6 * b.n1 + a.n7 * b.n0
  let t7_full := d % 2^52
  let d := d / 2^52
  let tx := t7_full / 2^20
  let t7 := t7_full % 2^20
  -- Limb 0 & p8
  let c := a.n0 * b.n0
  let d := d + a.n1 * b.n7 + a.n2 * b.n6 + a.n3 * b.n5 + a.n4 * b.n4 + a.n5 * b.n3 + a.n6 * b.n2 + a.n7 * b.n1
  let u0 := d % 2^52
  let d := d / 2^52
  let c := c + tx * C0 + u0 * R_CONST
  let r0 := c % 2^52
  let c := c / 2^52
  -- Limb 1 & p9
  let c := c + a.n0 * b.n1 + a.n1 * b.n0
  let d := d + a.n2 * b.n7 + a.n3 * b.n6 + a.n4 * b.n5 + a.n5 * b.n4 + a.n6 * b.n3 + a.n7 * b.n2
  let c := c + (d % 2^52) * R_CONST
  let d := d / 2^52
  let r1 := c % 2^52
  let c := c / 2^52
  -- Limb 2 & p10
  let c := c + a.n0 * b.n2 + a.n1 * b.n1 + a.n2 * b.n0
  let d := d + a.n3 * b.n7 + a.n4 * b.n6 + a.n5 * b.n5 + a.n6 * b.n4 + a.n7 * b.n3
  let c := c + (d % 2^52) * R_CONST
  let d := d / 2^52
  let r2 := c % 2^52
  let c := c / 2^52
  -- Limb 3 & p11
  let c := c + a.n0 * b.n3 + a.n1 * b.n2 + a.n2 * b.n1 + a.n3 * b.n0
  let d := d + a.n4 * b.n7 + a.n5 * b.n6 + a.n6 * b.n5 + a.n7 * b.n4
  let c := c + (d % 2^52) * R_CONST
  let d := d / 2^52
  let r3 := c % 2^52
  let c := c / 2^52
  -- Limb 4 & p12
  let c := c + a.n0 * b.n4 + a.n1 * b.n3 + a.n2 * b.n2 + a.n3 * b.n1 + a.n4 * b.n0
  let d := d + a.n5 * b.n7 + a.n6 * b.n6 + a.n7 * b.n5
  let c := c + (d % 2^52) * R_CONST
  let d := d / 2^52
  let r4 := c % 2^52
  let c := c / 2^52
  -- Limbs 5, 6, 7
  let c := c + d * R_CONST + t5
  let r5 := c % 2^52
  let c := c / 2^52
  let c := c + t6
  let r6 := c % 2^52
  let c := c / 2^52
  let r7 := c + t7
  ⟨r0, r1, r2, r3, r4, r5, r6, r7⟩

/-- Exact model of `secp384k1_fe_sqr_inner` (`src/field_8x52_int128_impl.h:212`). -/
def sqrInner (a : Fe8x52) : Fe8x52 :=
  let c := (a.n6 * 2) * a.n7
  let p13_lo := c % 2^52
  let c := c / 2^52 + a.n7 * a.n7
  let c14 := c
  let d := (a.n0 * 2) * a.n5 + (a.n1 * 2) * a.n4 + (a.n2 * 2) * a.n3 + p13_lo * R_CONST
  let t5 := d % 2^52
  let d := d / 2^52
  let d := d + (a.n0 * 2) * a.n6 + (a.n1 * 2) * a.n5 + (a.n2 * 2) * a.n4 + a.n3 * a.n3 + c14 * R_CONST
  let t6 := d % 2^52
  let d := d / 2^52
  let a7_2 := a.n7 * 2
  let d := d + a.n0 * a7_2 + (a.n1 * 2) * a.n6 + (a.n2 * 2) * a.n5 + (a.n3 * 2) * a.n4
  let t7_full := d % 2^52
  let d := d / 2^52
  let tx := t7_full / 2^20
  let t7 := t7_full % 2^20
  let c := a.n0 * a.n0
  let d := d + a.n1 * a7_2 + (a.n2 * 2) * a.n6 + (a.n3 * 2) * a.n5 + a.n4 * a.n4
  let u0 := d % 2^52
  let d := d / 2^52
  let c := c + tx * C0 + u0 * R_CONST
  let r0 := c % 2^52
  let c := c / 2^52
  let a0_2 := a.n0 * 2
  let c := c + a0_2 * a.n1
  let d := d + a.n2 * a7_2 + (a.n3 * 2) * a.n6 + (a.n4 * 2) * a.n5
  let c := c + (d % 2^52) * R_CONST
  let d := d / 2^52
  let r1 := c % 2^52
  let c := c / 2^52
  let c := c + a0_2 * a.n2 + a.n1 * a.n1
  let d := d + a.n3 * a7_2 + (a.n4 * 2) * a.n6 + a.n5 * a.n5
  let c := c + (d % 2^52) * R_CONST
  let d := d / 2^52
  let r2 := c % 2^52
  let c := c / 2^52
  let a1_2 := a.n1 * 2
  let c := c + a0_2 * a.n3 + a1_2 * a.n2
  let d := d + a.n4 * a7_2 + (a.n5 * 2) * a.n6
  let c := c + (d % 2^52) * R_CONST
  let d := d / 2^52
  let r3 := c % 2^52
  let c := c / 2^52
  let c := c + a0_2 * a.n4 + a1_2 * a.n3 + a.n2 * a.n2
  let d := d + a.n5 * a7_2 + a.n6 * a.n6
  let c := c + (d % 2^52) * R_CONST
  let d := d / 2^52
  let r4 := c % 2^52
  let c := c / 2^52
  let c := c + d * R_CONST + t5
  let r5 := c % 2^52
  let c := c / 2^52
  let c := c + t6
  let r6 := c % 2^52
  let c := c / 2^52
  let r7 := c + t7
  ⟨r0, r1, r2, r3, r4, r5, r6, r7⟩

/-- `sqrInner a` is bit-for-bit identical to `mulInner a a`. -/
theorem sqrInner_eq_mulInner (a : Fe8x52) : sqrInner a = mulInner a a := by
  have e13 : a.n6 * 2 * a.n7 = a.n6 * a.n7 + a.n7 * a.n6 := by grind
  have e5  : a.n0 * 2 * a.n5 + a.n1 * 2 * a.n4 + a.n2 * 2 * a.n3 =
             a.n0 * a.n5 + a.n1 * a.n4 + a.n2 * a.n3 + a.n3 * a.n2 + a.n4 * a.n1 + a.n5 * a.n0 := by grind
  have e6  : ∀ x : Nat, x + a.n0 * 2 * a.n6 + a.n1 * 2 * a.n5 + a.n2 * 2 * a.n4 + a.n3 * a.n3 =
             x + a.n0 * a.n6 + a.n1 * a.n5 + a.n2 * a.n4 + a.n3 * a.n3 + a.n4 * a.n2 + a.n5 * a.n1 + a.n6 * a.n0 := fun x => by grind
  have e7  : ∀ x : Nat, x + a.n0 * (a.n7 * 2) + a.n1 * 2 * a.n6 + a.n2 * 2 * a.n5 + a.n3 * 2 * a.n4 =
             x + a.n0 * a.n7 + a.n1 * a.n6 + a.n2 * a.n5 + a.n3 * a.n4 + a.n4 * a.n3 + a.n5 * a.n2 + a.n6 * a.n1 + a.n7 * a.n0 := fun x => by grind
  have e8  : ∀ x : Nat, x + a.n1 * (a.n7 * 2) + a.n2 * 2 * a.n6 + a.n3 * 2 * a.n5 + a.n4 * a.n4 =
             x + a.n1 * a.n7 + a.n2 * a.n6 + a.n3 * a.n5 + a.n4 * a.n4 + a.n5 * a.n3 + a.n6 * a.n2 + a.n7 * a.n1 := fun x => by grind
  have e1  : ∀ x : Nat, x + a.n0 * 2 * a.n1 = x + a.n0 * a.n1 + a.n1 * a.n0 := fun x => by grind
  have e9  : ∀ x : Nat, x + a.n2 * (a.n7 * 2) + a.n3 * 2 * a.n6 + a.n4 * 2 * a.n5 =
             x + a.n2 * a.n7 + a.n3 * a.n6 + a.n4 * a.n5 + a.n5 * a.n4 + a.n6 * a.n3 + a.n7 * a.n2 := fun x => by grind
  have e2  : ∀ x : Nat, x + a.n0 * 2 * a.n2 + a.n1 * a.n1 = x + a.n0 * a.n2 + a.n1 * a.n1 + a.n2 * a.n0 := fun x => by grind
  have e10 : ∀ x : Nat, x + a.n3 * (a.n7 * 2) + a.n4 * 2 * a.n6 + a.n5 * a.n5 =
             x + a.n3 * a.n7 + a.n4 * a.n6 + a.n5 * a.n5 + a.n6 * a.n4 + a.n7 * a.n3 := fun x => by grind
  have e3  : ∀ x : Nat, x + a.n0 * 2 * a.n3 + a.n1 * 2 * a.n2 =
             x + a.n0 * a.n3 + a.n1 * a.n2 + a.n2 * a.n1 + a.n3 * a.n0 := fun x => by grind
  have e11 : ∀ x : Nat, x + a.n4 * (a.n7 * 2) + a.n5 * 2 * a.n6 =
             x + a.n4 * a.n7 + a.n5 * a.n6 + a.n6 * a.n5 + a.n7 * a.n4 := fun x => by grind
  have e4  : ∀ x : Nat, x + a.n0 * 2 * a.n4 + a.n1 * 2 * a.n3 + a.n2 * a.n2 =
             x + a.n0 * a.n4 + a.n1 * a.n3 + a.n2 * a.n2 + a.n3 * a.n1 + a.n4 * a.n0 := fun x => by grind
  have e12 : ∀ x : Nat, x + a.n5 * (a.n7 * 2) + a.n6 * a.n6 =
             x + a.n5 * a.n7 + a.n6 * a.n6 + a.n7 * a.n5 := fun x => by grind
  unfold sqrInner mulInner
  dsimp only
  simp only [e13, e5, e6, e7, e8, e1, e9, e2, e10, e3, e11, e4, e12]

private theorem nat_mul_lt_pow {x y k1 k2 : Nat} (hx : x < 2^k1) (hy : y < 2^k2) :
    x * y < 2^(k1 + k2) := by
  have h1 : x * y < 2^k1 * 2^k2 := by
    calc x * y ≤ (2^k1 - 1) * (2^k2 - 1) := Nat.mul_le_mul (by omega) (by omega)
      _ < 2^k1 * 2^k2 := by
        have p1 : 0 < 2^k1 := Nat.two_pow_pos k1
        have p2 : 0 < 2^k2 := Nat.two_pow_pos k2
        cases hA : 2^k1 with
        | zero => omega
        | succ m1 =>
          cases hB : 2^k2 with
          | zero => omega
          | succ m2 => simp [Nat.succ_mul, Nat.mul_succ]; omega
  rwa [← Nat.pow_add] at h1

/-- Exact non-overflow & output bound proof for `secp384k1_fe_mul_inner`,
    matching every `VERIFY_BITS` / `VERIFY_BITS_128` assertion in `src/field_8x52_int128_impl.h`:
    all 128-bit accumulators stay strictly `< 2^118 < 2^128`,
    `r[0..6] < 2^52`, `r[7] < 2^21`, and output is `Bounded 1`. -/
theorem mulInner_bounds {a b : Fe8x52} (ha : a.MulInput) (hb : b.MulInput) :
    let r := mulInner a b
    r.n0 < 2^52 ∧ r.n1 < 2^52 ∧ r.n2 < 2^52 ∧ r.n3 < 2^52 ∧
    r.n4 < 2^52 ∧ r.n5 < 2^52 ∧ r.n6 < 2^52 ∧ r.n7 < 2^21 ∧
    r.Bounded 1 := by
  rcases ha with ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩
  rcases hb with ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩
  have p00 : a.n0 * b.n0 < 2^112 := nat_mul_lt_pow a0 b0
  have p01 : a.n0 * b.n1 < 2^112 := nat_mul_lt_pow a0 b1
  have p10 : a.n1 * b.n0 < 2^112 := nat_mul_lt_pow a1 b0
  have p02 : a.n0 * b.n2 < 2^112 := nat_mul_lt_pow a0 b2
  have p11 : a.n1 * b.n1 < 2^112 := nat_mul_lt_pow a1 b1
  have p20 : a.n2 * b.n0 < 2^112 := nat_mul_lt_pow a2 b0
  have p03 : a.n0 * b.n3 < 2^112 := nat_mul_lt_pow a0 b3
  have p12 : a.n1 * b.n2 < 2^112 := nat_mul_lt_pow a1 b2
  have p21 : a.n2 * b.n1 < 2^112 := nat_mul_lt_pow a2 b1
  have p30 : a.n3 * b.n0 < 2^112 := nat_mul_lt_pow a3 b0
  have p04 : a.n0 * b.n4 < 2^112 := nat_mul_lt_pow a0 b4
  have p13 : a.n1 * b.n3 < 2^112 := nat_mul_lt_pow a1 b3
  have p22 : a.n2 * b.n2 < 2^112 := nat_mul_lt_pow a2 b2
  have p31 : a.n3 * b.n1 < 2^112 := nat_mul_lt_pow a3 b1
  have p40 : a.n4 * b.n0 < 2^112 := nat_mul_lt_pow a4 b0
  have p05 : a.n0 * b.n5 < 2^112 := nat_mul_lt_pow a0 b5
  have p14 : a.n1 * b.n4 < 2^112 := nat_mul_lt_pow a1 b4
  have p23 : a.n2 * b.n3 < 2^112 := nat_mul_lt_pow a2 b3
  have p32 : a.n3 * b.n2 < 2^112 := nat_mul_lt_pow a3 b2
  have p41 : a.n4 * b.n1 < 2^112 := nat_mul_lt_pow a4 b1
  have p50 : a.n5 * b.n0 < 2^112 := nat_mul_lt_pow a5 b0
  have p06 : a.n0 * b.n6 < 2^112 := nat_mul_lt_pow a0 b6
  have p15 : a.n1 * b.n5 < 2^112 := nat_mul_lt_pow a1 b5
  have p24 : a.n2 * b.n4 < 2^112 := nat_mul_lt_pow a2 b4
  have p33 : a.n3 * b.n3 < 2^112 := nat_mul_lt_pow a3 b3
  have p42 : a.n4 * b.n2 < 2^112 := nat_mul_lt_pow a4 b2
  have p51 : a.n5 * b.n1 < 2^112 := nat_mul_lt_pow a5 b1
  have p60 : a.n6 * b.n0 < 2^112 := nat_mul_lt_pow a6 b0
  have p07 : a.n0 * b.n7 < 2^80  := nat_mul_lt_pow a0 b7
  have p16 : a.n1 * b.n6 < 2^112 := nat_mul_lt_pow a1 b6
  have p25 : a.n2 * b.n5 < 2^112 := nat_mul_lt_pow a2 b5
  have p34 : a.n3 * b.n4 < 2^112 := nat_mul_lt_pow a3 b4
  have p43 : a.n4 * b.n3 < 2^112 := nat_mul_lt_pow a4 b3
  have p52 : a.n5 * b.n2 < 2^112 := nat_mul_lt_pow a5 b2
  have p61 : a.n6 * b.n1 < 2^112 := nat_mul_lt_pow a6 b1
  have p70 : a.n7 * b.n0 < 2^80  := nat_mul_lt_pow a7 b0
  have p17 : a.n1 * b.n7 < 2^80  := nat_mul_lt_pow a1 b7
  have p26 : a.n2 * b.n6 < 2^112 := nat_mul_lt_pow a2 b6
  have p35 : a.n3 * b.n5 < 2^112 := nat_mul_lt_pow a3 b5
  have p44 : a.n4 * b.n4 < 2^112 := nat_mul_lt_pow a4 b4
  have p53 : a.n5 * b.n3 < 2^112 := nat_mul_lt_pow a5 b3
  have p62 : a.n6 * b.n2 < 2^112 := nat_mul_lt_pow a6 b2
  have p71 : a.n7 * b.n1 < 2^80  := nat_mul_lt_pow a7 b1
  have p27 : a.n2 * b.n7 < 2^80  := nat_mul_lt_pow a2 b7
  have p36 : a.n3 * b.n6 < 2^112 := nat_mul_lt_pow a3 b6
  have p45 : a.n4 * b.n5 < 2^112 := nat_mul_lt_pow a4 b5
  have p54 : a.n5 * b.n4 < 2^112 := nat_mul_lt_pow a5 b4
  have p63 : a.n6 * b.n3 < 2^112 := nat_mul_lt_pow a6 b3
  have p72 : a.n7 * b.n2 < 2^80  := nat_mul_lt_pow a7 b2
  have p37 : a.n3 * b.n7 < 2^80  := nat_mul_lt_pow a3 b7
  have p46 : a.n4 * b.n6 < 2^112 := nat_mul_lt_pow a4 b6
  have p55 : a.n5 * b.n5 < 2^112 := nat_mul_lt_pow a5 b5
  have p64 : a.n6 * b.n4 < 2^112 := nat_mul_lt_pow a6 b4
  have p73 : a.n7 * b.n3 < 2^80  := nat_mul_lt_pow a7 b3
  have p47 : a.n4 * b.n7 < 2^80  := nat_mul_lt_pow a4 b7
  have p56 : a.n5 * b.n6 < 2^112 := nat_mul_lt_pow a5 b6
  have p65 : a.n6 * b.n5 < 2^112 := nat_mul_lt_pow a6 b5
  have p74 : a.n7 * b.n4 < 2^80  := nat_mul_lt_pow a7 b4
  have p57 : a.n5 * b.n7 < 2^80  := nat_mul_lt_pow a5 b7
  have p66 : a.n6 * b.n6 < 2^112 := nat_mul_lt_pow a6 b6
  have p75 : a.n7 * b.n5 < 2^80  := nat_mul_lt_pow a7 b5
  have p67 : a.n6 * b.n7 < 2^80  := nat_mul_lt_pow a6 b7
  have p76 : a.n7 * b.n6 < 2^80  := nat_mul_lt_pow a7 b6
  have p77 : a.n7 * b.n7 < 2^48  := nat_mul_lt_pow a7 b7
  -- Step-by-step VERIFY_BITS_128 bounds matching src/field_8x52_int128_impl.h
  let c_init := a.n6 * b.n7 + a.n7 * b.n6
  have hc_init : c_init < 2^81 := by omega
  let p13_lo := c_init % 2^52
  have hp13_lo : p13_lo < 2^52 := by omega
  let c14 := c_init / 2^52 + a.n7 * b.n7
  have hc14 : c14 < 2^49 := by omega
  let d5 := a.n0 * b.n5 + a.n1 * b.n4 + a.n2 * b.n3 + a.n3 * b.n2 + a.n4 * b.n1 + a.n5 * b.n0 + p13_lo * R_CONST
  have hd5 : d5 < 2^115 := by dsimp only [d5]; unfold R_CONST C0 at *; omega
  let t5 := d5 % 2^52
  have ht5 : t5 < 2^52 := by omega
  let d6 := d5 / 2^52 + a.n0 * b.n6 + a.n1 * b.n5 + a.n2 * b.n4 + a.n3 * b.n3 + a.n4 * b.n2 + a.n5 * b.n1 + a.n6 * b.n0 + c14 * R_CONST
  have hd6 : d6 < 2^115 := by dsimp only [d6]; unfold R_CONST C0 at *; omega
  let t6 := d6 % 2^52
  have ht6 : t6 < 2^52 := by omega
  let d7 := d6 / 2^52 + a.n0 * b.n7 + a.n1 * b.n6 + a.n2 * b.n5 + a.n3 * b.n4 + a.n4 * b.n3 + a.n5 * b.n2 + a.n6 * b.n1 + a.n7 * b.n0
  have hd7 : d7 < 2^115 := by dsimp only [d7]; omega
  let t7_full := d7 % 2^52
  let tx := t7_full / 2^20
  let t7 := t7_full % 2^20
  have htx : tx < 2^32 := by omega
  have ht7 : t7 < 2^20 := by omega
  let d8 := d7 / 2^52 + a.n1 * b.n7 + a.n2 * b.n6 + a.n3 * b.n5 + a.n4 * b.n4 + a.n5 * b.n3 + a.n6 * b.n2 + a.n7 * b.n1
  have hd8 : d8 < 2^115 := by dsimp only [d8]; omega
  let u0 := d8 % 2^52
  have hu0 : u0 < 2^52 := by omega
  let c0 := a.n0 * b.n0 + tx * C0 + u0 * R_CONST
  have hc0 : c0 < 2^113 := by dsimp only [c0]; unfold R_CONST C0 at *; omega
  let d9 := d8 / 2^52 + a.n2 * b.n7 + a.n3 * b.n6 + a.n4 * b.n5 + a.n5 * b.n4 + a.n6 * b.n3 + a.n7 * b.n2
  have hd9 : d9 < 2^115 := by dsimp only [d9]; omega
  let c1 := c0 / 2^52 + a.n0 * b.n1 + a.n1 * b.n0 + (d9 % 2^52) * R_CONST
  have hc1 : c1 < 2^114 := by dsimp only [c1]; unfold R_CONST C0 at *; omega
  let d10 := d9 / 2^52 + a.n3 * b.n7 + a.n4 * b.n6 + a.n5 * b.n5 + a.n6 * b.n4 + a.n7 * b.n3
  have hd10 : d10 < 2^114 := by dsimp only [d10]; omega
  let c2 := c1 / 2^52 + a.n0 * b.n2 + a.n1 * b.n1 + a.n2 * b.n0 + (d10 % 2^52) * R_CONST
  have hc2 : c2 < 2^115 := by dsimp only [c2]; unfold R_CONST C0 at *; omega
  let d11 := d10 / 2^52 + a.n4 * b.n7 + a.n5 * b.n6 + a.n6 * b.n5 + a.n7 * b.n4
  have hd11 : d11 < 2^114 := by dsimp only [d11]; omega
  let c3 := c2 / 2^52 + a.n0 * b.n3 + a.n1 * b.n2 + a.n2 * b.n1 + a.n3 * b.n0 + (d11 % 2^52) * R_CONST
  have hc3 : c3 < 2^115 := by dsimp only [c3]; unfold R_CONST C0 at *; omega
  let d12 := d11 / 2^52 + a.n5 * b.n7 + a.n6 * b.n6 + a.n7 * b.n5
  have hd12 : d12 < 2^113 := by dsimp only [d12]; omega
  let c4 := c3 / 2^52 + a.n0 * b.n4 + a.n1 * b.n3 + a.n2 * b.n2 + a.n3 * b.n1 + a.n4 * b.n0 + (d12 % 2^52) * R_CONST
  have hc4 : c4 < 2^115 := by dsimp only [c4]; unfold R_CONST C0 at *; omega
  let c5 := c4 / 2^52 + (d12 / 2^52) * R_CONST + t5
  have hd12_hi : d12 / 2^52 < 2^61 := by omega
  have hc4_hi : c4 / 2^52 < 2^63 := by omega
  have hc5 : c5 < 2^118 - 2^104 := by dsimp only [c5]; unfold R_CONST C0; omega
  let c6 := c5 / 2^52 + t6
  have hc6 : c6 < 2^66 := by dsimp only [c6]; omega
  have hr7 : c6 / 2^52 + t7 < 2^21 := by omega
  change c0 % 2^52 < 2^52 ∧ c1 % 2^52 < 2^52 ∧ c2 % 2^52 < 2^52 ∧ c3 % 2^52 < 2^52 ∧
         c4 % 2^52 < 2^52 ∧ c5 % 2^52 < 2^52 ∧ c6 % 2^52 < 2^52 ∧ c6 / 2^52 + t7 < 2^21 ∧
         (⟨c0 % 2^52, c1 % 2^52, c2 % 2^52, c3 % 2^52, c4 % 2^52, c5 % 2^52, c6 % 2^52, c6 / 2^52 + t7⟩ : Fe8x52).Bounded 1
  unfold Fe8x52.Bounded M52 M20
  dsimp only
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, hr7,
          by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- Functional correctness of `secp384k1_fe_mul_inner`:
    `(mulInner a b).val ≡ a.val * b.val (mod P)` unconditionally! -/
theorem mulInner_val_mod (a b : Fe8x52) :
    (mulInner a b).val % P = (a.val * b.val) % P := by
  let col0  := a.n0 * b.n0
  let col1  := a.n0 * b.n1 + a.n1 * b.n0
  let col2  := a.n0 * b.n2 + a.n1 * b.n1 + a.n2 * b.n0
  let col3  := a.n0 * b.n3 + a.n1 * b.n2 + a.n2 * b.n1 + a.n3 * b.n0
  let col4  := a.n0 * b.n4 + a.n1 * b.n3 + a.n2 * b.n2 + a.n3 * b.n1 + a.n4 * b.n0
  let col5  := a.n0 * b.n5 + a.n1 * b.n4 + a.n2 * b.n3 + a.n3 * b.n2 + a.n4 * b.n1 + a.n5 * b.n0
  let col6  := a.n0 * b.n6 + a.n1 * b.n5 + a.n2 * b.n4 + a.n3 * b.n3 + a.n4 * b.n2 + a.n5 * b.n1 + a.n6 * b.n0
  let col7  := a.n0 * b.n7 + a.n1 * b.n6 + a.n2 * b.n5 + a.n3 * b.n4 + a.n4 * b.n3 + a.n5 * b.n2 + a.n6 * b.n1 + a.n7 * b.n0
  let col8  := a.n1 * b.n7 + a.n2 * b.n6 + a.n3 * b.n5 + a.n4 * b.n4 + a.n5 * b.n3 + a.n6 * b.n2 + a.n7 * b.n1
  let col9  := a.n2 * b.n7 + a.n3 * b.n6 + a.n4 * b.n5 + a.n5 * b.n4 + a.n6 * b.n3 + a.n7 * b.n2
  let col10 := a.n3 * b.n7 + a.n4 * b.n6 + a.n5 * b.n5 + a.n6 * b.n4 + a.n7 * b.n3
  let col11 := a.n4 * b.n7 + a.n5 * b.n6 + a.n6 * b.n5 + a.n7 * b.n4
  let col12 := a.n5 * b.n7 + a.n6 * b.n6 + a.n7 * b.n5
  let col13 := a.n6 * b.n7 + a.n7 * b.n6
  let col14 := a.n7 * b.n7
  have hcauchy : a.val * b.val =
      col0 + col1 * 2^52 + col2 * 2^104 + col3 * 2^156 + col4 * 2^208 +
      col5 * 2^260 + col6 * 2^312 + col7 * 2^364 + col8 * 2^416 +
      col9 * 2^468 + col10 * 2^520 + col11 * 2^572 + col12 * 2^624 +
      col13 * 2^676 + col14 * 2^728 := by
    unfold Fe8x52.val
    dsimp only [col0, col1, col2, col3, col4, col5, col6, col7, col8, col9, col10, col11, col12, col13, col14]
    grind
  let p13_lo := col13 % 2^52
  let c14 := col13 / 2^52 + col14
  let d5 := col5 + p13_lo * R_CONST
  let t5 := d5 % 2^52
  let d6 := d5 / 2^52 + col6 + c14 * R_CONST
  let t6 := d6 % 2^52
  let d7 := d6 / 2^52 + col7
  let t7_full := d7 % 2^52
  let tx := t7_full / 2^20
  let t7 := t7_full % 2^20
  let d8 := d7 / 2^52 + col8
  let u0 := d8 % 2^52
  let c0 := col0 + tx * C0 + u0 * R_CONST
  let d9 := d8 / 2^52 + col9
  let c1 := c0 / 2^52 + col1 + (d9 % 2^52) * R_CONST
  let d10 := d9 / 2^52 + col10
  let c2 := c1 / 2^52 + col2 + (d10 % 2^52) * R_CONST
  let d11 := d10 / 2^52 + col11
  let c3 := c2 / 2^52 + col3 + (d11 % 2^52) * R_CONST
  let d12 := d11 / 2^52 + col12
  let c4 := c3 / 2^52 + col4 + (d12 % 2^52) * R_CONST
  let c5 := c4 / 2^52 + (d12 / 2^52) * R_CONST + t5
  let c6 := c5 / 2^52 + t6
  let folded :=
    tx + 2^32 * (u0 + (d9 % 2^52) * 2^52 + (d10 % 2^52) * 2^104 +
                 (d11 % 2^52) * 2^156 + (d12 % 2^52) * 2^208 +
                 (d12 / 2^52) * 2^260 + p13_lo * 2^260 + c14 * 2^312)
  have hmul_val : (mulInner a b).val =
      (c0 % 2^52) + (c1 % 2^52) * 2^52 + (c2 % 2^52) * 2^104 + (c3 % 2^52) * 2^156 +
      (c4 % 2^52) * 2^208 + (c5 % 2^52) * 2^260 + (c6 % 2^52) * 2^312 + (c6 / 2^52 + t7) * 2^364 := by
    unfold mulInner Fe8x52.val
    dsimp only [c6, c5, c4, c3, c2, c1, c0, d12, d11, d10, d9, d8, d7, d6, d5,
                u0, t7, tx, t7_full, t6, t5, c14, p13_lo,
                col14, col13, col12, col11, col10, col9, col8, col7, col6, col5, col4, col3, col2, col1, col0]
    simp only [Nat.add_assoc]
  have hkey : (mulInner a b).val + folded * P = a.val * b.val := by
    rw [hmul_val, hcauchy]
    have hdm : ∀ x : Nat, x % 2^52 + (x / 2^52) * 2^52 = x := fun x => by omega
    have h20 : t7 + tx * 2^20 = t7_full := by omega
    have h1 : p13_lo + (col13 / 2^52) * 2^52 = col13 := hdm col13
    have h2 : t5 + (d5 / 2^52) * 2^52 = d5 := hdm d5
    have h3 : t6 + (d6 / 2^52) * 2^52 = d6 := hdm d6
    have h4 : t7_full + (d7 / 2^52) * 2^52 = d7 := hdm d7
    have h5 : u0 + (d8 / 2^52) * 2^52 = d8 := hdm d8
    have h6 : d9 % 2^52 + (d9 / 2^52) * 2^52 = d9 := hdm d9
    have h7 : d10 % 2^52 + (d10 / 2^52) * 2^52 = d10 := hdm d10
    have h8 : d11 % 2^52 + (d11 / 2^52) * 2^52 = d11 := hdm d11
    have h9 : d12 % 2^52 + (d12 / 2^52) * 2^52 = d12 := hdm d12
    have g0 : c0 % 2^52 + (c0 / 2^52) * 2^52 = c0 := hdm c0
    have g1 : c1 % 2^52 + (c1 / 2^52) * 2^52 = c1 := hdm c1
    have g2 : c2 % 2^52 + (c2 / 2^52) * 2^52 = c2 := hdm c2
    have g3 : c3 % 2^52 + (c3 / 2^52) * 2^52 = c3 := hdm c3
    have g4 : c4 % 2^52 + (c4 / 2^52) * 2^52 = c4 := hdm c4
    have g5 : c5 % 2^52 + (c5 / 2^52) * 2^52 = c5 := hdm c5
    have g6 : c6 % 2^52 + (c6 / 2^52) * 2^52 = c6 := hdm c6
    have eq_c14 : c14 = col13 / 2^52 + col14 := rfl
    have eq_d5  : d5  = col5 + p13_lo * R_CONST := rfl
    have eq_d6  : d6  = d5 / 2^52 + col6 + c14 * R_CONST := rfl
    have eq_d7  : d7  = d6 / 2^52 + col7 := rfl
    have eq_d8  : d8  = d7 / 2^52 + col8 := rfl
    have eq_c0  : c0  = col0 + tx * C0 + u0 * R_CONST := rfl
    have eq_d9  : d9  = d8 / 2^52 + col9 := rfl
    have eq_c1  : c1  = c0 / 2^52 + col1 + (d9 % 2^52) * R_CONST := rfl
    have eq_d10 : d10 = d9 / 2^52 + col10 := rfl
    have eq_c2  : c2  = c1 / 2^52 + col2 + (d10 % 2^52) * R_CONST := rfl
    have eq_d11 : d11 = d10 / 2^52 + col11 := rfl
    have eq_c3  : c3  = c2 / 2^52 + col3 + (d11 % 2^52) * R_CONST := rfl
    have eq_d12 : d12 = d11 / 2^52 + col12 := rfl
    have eq_c4  : c4  = c3 / 2^52 + col4 + (d12 % 2^52) * R_CONST := rfl
    have eq_c5  : c5  = c4 / 2^52 + (d12 / 2^52) * R_CONST + t5 := rfl
    have eq_c6  : c6  = c5 / 2^52 + t6 := rfl
    have eq_f   : folded = tx + 2^32 * (u0 + (d9 % 2^52) * 2^52 + (d10 % 2^52) * 2^104 +
                    (d11 % 2^52) * 2^156 + (d12 % 2^52) * 2^208 + (d12 / 2^52) * 2^260 +
                    p13_lo * 2^260 + c14 * 2^312) := rfl
    clear hdm hcauchy hmul_val
    clear_value col0 col1 col2 col3 col4 col5 col6 col7 col8 col9 col10 col11 col12 col13 col14
                p13_lo c14 d5 t5 d6 t6 d7 t7_full tx t7 d8 u0 c0 d9 c1 d10 c2 d11 c3 d12 c4 c5 c6 folded
    unfold R_CONST C0 P at *
    omega
  rw [← hkey, Nat.add_mul_mod_self_right]

/-- Functional correctness and bounds of `secp384k1_fe_sqr_inner`. -/
theorem sqrInner_correct {a : Fe8x52} (ha : a.MulInput) :
    (sqrInner a).val % P = (a.val * a.val) % P ∧ (sqrInner a).Bounded 1 := by
  rw [sqrInner_eq_mulInner]
  exact ⟨mulInner_val_mod a a, (mulInner_bounds ha ha).2.2.2.2.2.2.2.2⟩

/-- Exact model of `secp384k1_fe_impl_to_storage` (`src/field_8x52_impl.h:416`). -/
def toStorage (a : Fe8x52) : FeStorage :=
  ⟨(a.n0 + (a.n1 % 2^12) * 2^52),
   (a.n1 / 2^12 + (a.n2 % 2^24) * 2^40),
   (a.n2 / 2^24 + (a.n3 % 2^36) * 2^28),
   (a.n3 / 2^36 + (a.n4 % 2^48) * 2^16),
   (a.n4 / 2^48 + a.n5 * 2^4 + (a.n6 % 2^8) * 2^56),
   (a.n6 / 2^8 + a.n7 * 2^44)⟩

/-- Exact model of `secp384k1_fe_impl_from_storage` (`src/field_8x52_impl.h:425`). -/
def fromStorage (s : FeStorage) : Fe8x52 :=
  ⟨s.s0 % 2^52,
   s.s0 / 2^52 + (s.s1 % 2^40) * 2^12,
   s.s1 / 2^40 + (s.s2 % 2^28) * 2^24,
   s.s2 / 2^28 + (s.s3 % 2^16) * 2^36,
   s.s3 / 2^16 + (s.s4 % 2^4)  * 2^48,
   (s.s4 / 2^4) % 2^52,
   s.s4 / 2^56 + (s.s5 % 2^44) * 2^8,
   s.s5 / 2^44⟩

/-- Exact roundtrip theorem for `toStorage` / `fromStorage` on normalized field elements,
    plus proof that all 6 storage words fit in `uint64_t`. -/
theorem storage_roundtrip {a : Fe8x52} (h : a.Normalized) :
    fromStorage (toStorage a) = a ∧
    (toStorage a).s0 < 2^64 ∧ (toStorage a).s1 < 2^64 ∧ (toStorage a).s2 < 2^64 ∧
    (toStorage a).s3 < 2^64 ∧ (toStorage a).s4 < 2^64 ∧ (toStorage a).s5 < 2^64 := by
  rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, _⟩
  unfold fromStorage toStorage M52 M20 at *
  dsimp only at *
  refine ⟨?_, by omega, by omega, by omega, by omega, by omega, by omega⟩
  cases a
  simp only [Fe8x52.mk.injEq] at *
  omega

end Secp384k1.Field8x52
