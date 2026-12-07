/-
  Secp384k1.CurveProofs
  =====================
  Formal verification of `secp384k1` curve parameters, endomorphism constants,
  cubic non-residuosity of `-B = -10` mod `P`, twist relation, and the universal
  GLV Babai nearest-plane scalar decomposition theorem (`secp384k1_scalar_split_lambda`
  in `src/scalar_impl.h:100-178`).

  Zero external dependencies, zero `sorry`, 100% kernel-checked.
-/
import Secp384k1.Params

set_option exponentiation.threshold 1024

namespace Secp384k1.CurveProofs

open Secp384k1

/-! ### 1. Modular Exponentiation (for cubic non-residuosity of `-B`) -/

/-- Fast binary modular exponentiation `base^exp % m` using structural fuel recursion
    (so Lean's kernel reduces it directly in `decide`). -/
def modPowAux : Nat → Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _, acc => acc
  | fuel + 1, b, e, m, acc =>
      if e = 0 then acc
      else
        let acc' := if e % 2 = 1 then (acc * b) % m else acc
        modPowAux fuel ((b * b) % m) (e / 2) m acc'

def modPow (base exp m : Nat) (bits : Nat := 385) : Nat :=
  modPowAux bits (base % m) exp m 1

/-! ### 2. Curve Parameter Identities -/

/-- `P ≡ 7 (mod 12)` (enables `p ≡ 3 (mod 4)` for `sqrt(a) = a^((P+1)/4)` and `p ≡ 1 (mod 3)` for GLV). -/
theorem p_mod_12 : P % 12 = 7 := by decide

/-- `P ≡ 3 (mod 4)`. -/
theorem p_mod_4 : P % 4 = 3 := by decide

/-- `P ≡ 1 (mod 3)`. -/
theorem p_mod_3 : P % 3 = 1 := by decide

/-- `β` is a non-trivial cube root of unity modulo `P`: `β³ ≡ 1 (mod P)` and `β ≠ 1`. -/
theorem beta_cube : (BETA * BETA * BETA) % P = 1 := by decide
theorem beta_minpoly : (BETA * BETA + BETA + 1) % P = 0 := by decide
theorem beta_ne_one : BETA ≠ 1 := by decide
theorem beta_lt_p : BETA < P := by decide

/-- `λ` is a non-trivial cube root of unity modulo `N`: `λ³ ≡ 1 (mod N)` and `λ ≠ 1`. -/
theorem lambda_cube : (LAMBDA * LAMBDA * LAMBDA) % N = 1 := by decide
theorem lambda_minpoly : (LAMBDA * LAMBDA + LAMBDA + 1) % N = 0 := by decide
theorem lambda_ne_one : LAMBDA ≠ 1 := by decide
theorem lambda_lt_n : LAMBDA < N := by decide

/-- Generator `G = (Gx, Gy)` lies on `y² ≡ x³ + 10 (mod P)` with even `Gy`. -/
theorem G_on_curve : (Gy * Gy) % P = (Gx * Gx * Gx + B) % P := by decide
theorem G_y_even : Gy % 2 = 0 := by decide
theorem G_in_range : Gx < P ∧ Gy < P := by decide

/-- Quadratic twist order relation: `#E(𝔽_P) + #E'(𝔽_P) = 2(P + 1)` with `#E'(𝔽_P) = 3 · Q_TWIST`. -/
theorem twist_order_relation : N + 3 * Q_TWIST = 2 * (P + 1) := by decide

set_option maxRecDepth 8192 in
/-- `-B = -10` has no cube root modulo `P` (Euler cubic residue criterion:
    `(-10)^((P-1)/3) ≢ 1 (mod P)`). Consequently, no point `(x, 0)` lies on
    `y² = x³ + 10 (mod P)`, so `2Q = ∞ ↔ Q = ∞` on `secp384k1` (`src/group_impl.h:551-553`). -/
theorem neg_B_no_cube_root : modPow (P - B) ((P - 1) / 3) P ≠ 1 := by decide

/-! ### 3. GLV Lattice Constants (`src/scalar_impl.h:102-162`, `sage/gen_split_lambda_constants.sage`) -/

def A1 : Int := 0x589296d11419b893cc2a8df72f0b0f817a1e78f7064386a5
def B1 : Int := -0xc7f39dec4ac71177d943d2b00d532c63d045304ad6b77699
def A2 : Int := 0x1208634bd5ee0ca0ba56e60a73c5e3be54a63a941dcfafd3e
def B2 : Int := 0x589296d11419b893cc2a8df72f0b0f817a1e78f7064386a5

/-- `minus_b1 = -B1` (`src/scalar_impl.h:102-106`). -/
def MINUS_B1 : Nat := 0xc7f39dec4ac71177d943d2b00d532c63d045304ad6b77699

/-- `minus_b2 = (-B2) mod N` (`src/scalar_impl.h:107-111`). -/
def MINUS_B2_MOD_N : Nat :=
  0xfffffffffffffffffffffffffffffffffffffffffffffffe2e549da078ebc4ccc23c836a658ba517c15f64d014f98dc2

/-- `g1 = round(2^576 * B2 / N)` (`src/scalar_impl.h:112-116`). -/
def G1 : Nat :=
  0x589296d11419b893cc2a8df72f0b0f817a1e78f7064386a58278744590e329a67f37ef7adc72ed42055b165f78a37a92

/-- `g2 = round(2^576 * (-B1) / N)` (`src/scalar_impl.h:117-121`). -/
def G2 : Nat :=
  0xc7f39dec4ac71177d943d2b00d532c63d045304ad6b7769a2689216539704a0228bfb509907ec54bb387d2ceaa0b4a23

/-- `k1_bound = (A1 + A2 + 1) / 2` (`src/scalar_impl.h:150-155`). -/
def K1_BOUND : Nat := 0xbc8c65c7397d414fb8cc774f35b4a5b36241111c719f41f2

/-- `k2_bound = (-B1 + B2) / 2 + 1` (`src/scalar_impl.h:157-162`). -/
def K2_BOUND : Nat := 0x90431a5eaf706505d2b730539e2f1df2a531d4a0ee7d7ea0

/-- Lattice basis determinant equals `N`: `A1 * B2 - B1 * A2 = N`. -/
theorem glv_det : A1 * B2 - B1 * A2 = (N : Int) := by decide

/-- Both basis vectors lie in the kernel of `(a, b) ↦ a + λ·b (mod N)`. -/
theorem glv_ker1 : (A1 + (LAMBDA : Int) * B1) % (N : Int) = 0 := by decide
theorem glv_ker2 : (A2 + (LAMBDA : Int) * B2) % (N : Int) = 0 := by decide

/-- Eisenstein norm factorization of `N` in `ℤ[ω]`: `(-B1)² + (-B1)·A1 + A1² = N`. -/
theorem glv_eisenstein_norm : (-B1) ^ 2 + (-B1) * A1 + A1 ^ 2 = (N : Int) := by decide

/-- Consistency of C constants `MINUS_B1`, `MINUS_B2_MOD_N`, `K1_BOUND`, `K2_BOUND`. -/
theorem glv_const_defs :
    (MINUS_B1 : Int) = -B1 ∧
    (MINUS_B2_MOD_N : Int) = (N : Int) - B2 ∧
    (K1_BOUND : Int) = (A1 + A2 + 1) / 2 ∧
    (K2_BOUND : Int) = (-B1 + B2) / 2 + 1 ∧
    K1_BOUND < 2 ^ 192 ∧
    K2_BOUND < 2 ^ 192 := by decide

/-! ### 4. Universal Correctness & Bounds of `secp384k1_scalar_split_lambda` -/

/-- Exact functional model of `secp384k1_scalar_split_lambda` (`src/scalar_impl.h:100-142`):
    ```
    c1 = round(k * g1 / 2^576) = (k * g1 + 2^575) / 2^576
    c2 = round(k * g2 / 2^576) = (k * g2 + 2^575) / 2^576
    r2 = (c1 * minus_b1 + c2 * minus_b2) mod N
    r1 = (k - r2 * lambda) mod N
    ``` -/
def splitLambda (k : Nat) : Nat × Nat :=
  let c1 := (k * G1 + 2 ^ 575) / 2 ^ 576
  let c2 := (k * G2 + 2 ^ 575) / 2 ^ 576
  let r2 := (c1 * MINUS_B1 + c2 * MINUS_B2_MOD_N) % N
  let r1 := (k + (N - (r2 * LAMBDA) % N) % N) % N
  (r1, r2)

/-- Helper: integer rounding error `|x - ((x + 2^575) / 2^576) * 2^576| ≤ 2^575`. -/
private theorem round576_err (x : Nat) :
    -(2 ^ 575 : Int) ≤ (x : Int) - (((x + 2 ^ 575) / 2 ^ 576 : Nat) : Int) * (2 ^ 576 : Int) ∧
    (x : Int) - (((x + 2 ^ 575) / 2 ^ 576 : Nat) : Int) * (2 ^ 576 : Int) ≤ (2 ^ 575 : Int) := by
  have hdiv : (x + 2 ^ 575) % 2 ^ 576 + ((x + 2 ^ 575) / 2 ^ 576) * 2 ^ 576 = x + 2 ^ 575 := by
    rw [Nat.mul_comm]; exact Nat.mod_add_div (x + 2 ^ 575) (2 ^ 576)
  have hlt : (x + 2 ^ 575) % 2 ^ 576 < 2 ^ 576 := Nat.mod_lt _ (by decide)
  omega

/-- Helper: general linear triangle-inequality bound for Babai rounding (no big constants in `omega`). -/
private theorem linear_bound {x k d1 d2 N Bnd M Ck C1 C2 Bd : Int}
    (hM : 0 < M) (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2)
    (hk0 : 0 ≤ k) (hkn : k ≤ N)
    (hd1l : -Bd ≤ d1) (hd1h : d1 ≤ Bd)
    (hd2l : -Bd ≤ d2) (hd2h : d2 ≤ Bd)
    (hident : x * M = k * Ck + d1 * C1 + d2 * C2)
    (hnum : N * (Int.natAbs Ck : Int) + Bd * C1 + Bd * C2 < Bnd * M) :
    -Bnd < x ∧ x < Bnd := by
  have hCk_le : -(Int.natAbs Ck : Int) ≤ Ck ∧ Ck ≤ (Int.natAbs Ck : Int) := by omega
  have h1 := Int.mul_le_mul_of_nonneg_left hCk_le.2 hk0
  have h2 := Int.mul_le_mul_of_nonneg_right hkn (Int.natCast_nonneg (Int.natAbs Ck))
  have h3 := Int.mul_le_mul_of_nonneg_left hCk_le.1 hk0
  have h4 : -N * (Int.natAbs Ck : Int) ≤ k * (-(Int.natAbs Ck : Int)) := by
    have := Int.mul_le_mul_of_nonneg_right hkn (Int.natCast_nonneg (Int.natAbs Ck))
    have hmul : k * (-(Int.natAbs Ck : Int)) = -(k * (Int.natAbs Ck : Int)) := Int.mul_neg _ _
    have hmul2 : -N * (Int.natAbs Ck : Int) = -(N * (Int.natAbs Ck : Int)) := Int.neg_mul _ _
    omega
  have hd1l' := Int.mul_le_mul_of_nonneg_right hd1l hC1
  have hd1h' := Int.mul_le_mul_of_nonneg_right hd1h hC1
  have hd2l' := Int.mul_le_mul_of_nonneg_right hd2l hC2
  have hd2h' := Int.mul_le_mul_of_nonneg_right hd2h hC2
  have hnegN : (-N) * (Int.natAbs Ck : Int) = -(N * (Int.natAbs Ck : Int)) := Int.neg_mul _ _
  have hneg1 : (-Bd) * C1 = -(Bd * C1) := Int.neg_mul _ _
  have hneg2 : (-Bd) * C2 = -(Bd * C2) := Int.neg_mul _ _
  have hlo : (-Bnd) * M < x * M := by
    have hnegB : (-Bnd) * M = -(Bnd * M) := Int.neg_mul _ _
    rw [hnegB, hident]; omega
  have hhi : x * M < Bnd * M := by
    rw [hident]; omega
  refine ⟨?_, ?_⟩
  · by_cases h : -Bnd < x
    · exact h
    · have hle : x ≤ -Bnd := by omega
      have := Int.mul_le_mul_of_nonneg_right hle (Int.le_of_lt hM)
      omega
  · by_cases h : x < Bnd
    · exact h
    · have hge : Bnd ≤ x := by omega
      have := Int.mul_le_mul_of_nonneg_right hge (Int.le_of_lt hM)
      omega

/-- Helper: `c1 < N` and `c2 < N` for all `k < N` (so `mul_shift_var` never overflows `N`). -/
theorem splitLambda_c_lt_N {k : Nat} (hk : k < N) :
    (k * G1 + 2 ^ 575) / 2 ^ 576 < N ∧ (k * G2 + 2 ^ 575) / 2 ^ 576 < N := by
  refine ⟨Nat.div_lt_of_lt_mul ?_, Nat.div_lt_of_lt_mul ?_⟩
  · have h1 : k * G1 ≤ N * G1 := Nat.mul_le_mul_right G1 (Nat.le_of_lt hk)
    have h2 : N * G1 + 2 ^ 575 < 2 ^ 576 * N := by decide
    exact Nat.lt_of_le_of_lt (Nat.add_le_add_right h1 _) h2
  · have h1 : k * G2 ≤ N * G2 := Nat.mul_le_mul_right G2 (Nat.le_of_lt hk)
    have h2 : N * G2 + 2 ^ 575 < 2 ^ 576 * N := by decide
    exact Nat.lt_of_le_of_lt (Nat.add_le_add_right h1 _) h2

/-- **Universal GLV Babai Decomposition Theorem**:
    For EVERY scalar `0 ≤ k < N` (`~3.94 × 10¹¹⁵` values), `splitLambda k = (r1, r2)` satisfies:
    1. `r1 < N ∧ r2 < N`
    2. `(r1 + LAMBDA * r2) % N = k`
    3. `r1 < K1_BOUND ∨ N - r1 < K1_BOUND` (and `K1_BOUND < 2^192`)
    4. `r2 < K2_BOUND ∨ N - r2 < K2_BOUND` (and `K2_BOUND < 2^192`)

    This proves the `VERIFY_CHECK` assertions in `secp384k1_scalar_split_lambda_verify`
    (`src/scalar_impl.h:145-177`) for ALL inputs simultaneously. -/
theorem splitLambda_correct {k : Nat} (hk : k < N) :
    let (r1, r2) := splitLambda k
    r1 < N ∧ r2 < N ∧
    (r1 + LAMBDA * r2) % N = k ∧
    (r1 < K1_BOUND ∨ N - r1 < K1_BOUND) ∧
    (r2 < K2_BOUND ∨ N - r2 < K2_BOUND) := by
  let c1 : Nat := (k * G1 + 2 ^ 575) / 2 ^ 576
  let c2 : Nat := (k * G2 + 2 ^ 575) / 2 ^ 576
  let r2 : Nat := (c1 * MINUS_B1 + c2 * MINUS_B2_MOD_N) % N
  let r1 : Nat := (k + (N - (r2 * LAMBDA) % N) % N) % N
  change r1 < N ∧ r2 < N ∧
    (r1 + LAMBDA * r2) % N = k ∧
    (r1 < K1_BOUND ∨ N - r1 < K1_BOUND) ∧
    (r2 < K2_BOUND ∨ N - r2 < K2_BOUND)
  have hr1_lt : r1 < N := Nat.mod_lt _ n_pos
  have hr2_lt : r2 < N := Nat.mod_lt _ n_pos
  -- 1. Reconstruction: (r1 + LAMBDA * r2) % N = k
  have hrecon : (r1 + LAMBDA * r2) % N = k := by
    have hr1_def : r1 = (k + (N - (r2 * LAMBDA) % N) % N) % N := rfl
    rw [hr1_def]
    have hmul_comm : LAMBDA * r2 = r2 * LAMBDA := Nat.mul_comm _ _
    rw [hmul_comm]
    have hmod_lt : (r2 * LAMBDA) % N < N := Nat.mod_lt _ n_pos
    have hadd : ((k + (N - (r2 * LAMBDA) % N) % N) % N + r2 * LAMBDA) % N =
        (k + (N - (r2 * LAMBDA) % N) % N + (r2 * LAMBDA) % N) % N := by
      simp only [Nat.add_mod, Nat.mod_mod]
    rw [hadd]
    by_cases hz : (r2 * LAMBDA) % N = 0
    · rw [hz, Nat.sub_zero, Nat.mod_self, Nat.add_zero, Nat.mod_eq_of_lt hk]
    · have hsub_lt : N - (r2 * LAMBDA) % N < N := by omega
      rw [Nat.mod_eq_of_lt hsub_lt, Nat.add_assoc, Nat.sub_add_cancel (Nat.le_of_lt hmod_lt),
          Nat.add_mod_right, Nat.mod_eq_of_lt hk]
  -- 2. Signed Babai representatives `r1_i, r2_i : Int`
  let r1_i : Int := (k : Int) - (c1 : Int) * A1 - (c2 : Int) * A2
  let r2_i : Int := (c1 : Int) * (-B1) + (c2 : Int) * (-B2)
  -- 2a. Congruence `r2 ≡ r2_i (mod N)`
  have hr2_cong : ((r2 : Int) - r2_i) % (N : Int) = 0 := by
    have hmb1 : (MINUS_B1 : Int) = -B1 := glv_const_defs.1
    have hmb2 : (MINUS_B2_MOD_N : Int) = (N : Int) - B2 := glv_const_defs.2.1
    have hr2_int : (r2 : Int) = ((c1 : Int) * (MINUS_B1 : Int) + (c2 : Int) * (MINUS_B2_MOD_N : Int)) % (N : Int) := by
      dsimp only [r2]
      rw [Int.natCast_emod, Int.natCast_add, Int.natCast_mul, Int.natCast_mul]
    rw [hr2_int, hmb1, hmb2]
    have hmod_eq : ((c1 : Int) * (-B1) + (c2 : Int) * ((N : Int) - B2)) % (N : Int) = r2_i % (N : Int) := by
      have : (c1 : Int) * (-B1) + (c2 : Int) * ((N : Int) - B2) = r2_i + (c2 : Int) * (N : Int) := by
        dsimp only [r2_i]; grind
      rw [this, Int.add_mul_emod_self_right]
    rw [hmod_eq]
    have hdm := Int.emod_add_mul_ediv r2_i (N : Int)
    have : r2_i % (N : Int) - r2_i = (N : Int) * (-(r2_i / (N : Int))) := by
      clear_value c1 c2 r1 r2 r1_i r2_i; grind
    rw [this, Int.mul_emod_right]
  -- 2b. Congruence `r1 ≡ r1_i (mod N)`
  have hr1_cong : ((r1 : Int) - r1_i) % (N : Int) = 0 := by
    have ⟨q2, hq2⟩ := Int.dvd_of_emod_eq_zero hr2_cong
    have ⟨qker1, hker1⟩ := Int.dvd_of_emod_eq_zero glv_ker1
    have ⟨qker2, hker2⟩ := Int.dvd_of_emod_eq_zero glv_ker2
    have hrecon_i : ((r1 : Int) + (LAMBDA : Int) * (r2 : Int) - (k : Int)) % (N : Int) = 0 := by
      have hdm := Nat.mod_add_div (r1 + LAMBDA * r2) N
      rw [hrecon] at hdm
      have : (r1 : Int) + (LAMBDA : Int) * (r2 : Int) - (k : Int) = (N : Int) * (((r1 + LAMBDA * r2) / N : Nat) : Int) := by
        clear_value c1 c2 r1 r2 r1_i r2_i; omega
      rw [this, Int.mul_emod_right]
    have ⟨qr, hqr⟩ := Int.dvd_of_emod_eq_zero hrecon_i
    have hdiff : (r1 : Int) - r1_i =
        (N : Int) * (qr - (LAMBDA : Int) * q2 + (c1 : Int) * qker1 + (c2 : Int) * qker2) := by
      have h1 : (r1 : Int) + (LAMBDA : Int) * (r2 : Int) - (k : Int) = (N : Int) * qr := hqr
      have h2 : (r2 : Int) - r2_i = (N : Int) * q2 := hq2
      have h3 : A1 + (LAMBDA : Int) * B1 = (N : Int) * qker1 := hker1
      have h4 : A2 + (LAMBDA : Int) * B2 = (N : Int) * qker2 := hker2
      dsimp only [r1_i, r2_i] at *
      grind
    rw [hdiff, Int.mul_emod_right]
  -- 3. Tight Babai bounds on `r1_i` and `r2_i` (via `linear_bound` + kernel `decide`)
  let d1 : Int := ((k * G1 : Nat) : Int) - (c1 : Int) * (2 ^ 576 : Int)
  let d2 : Int := ((k * G2 : Nat) : Int) - (c2 : Int) * (2 ^ 576 : Int)
  have herr1 : -(2 ^ 575 : Int) ≤ d1 ∧ d1 ≤ (2 ^ 575 : Int) := round576_err (k * G1)
  have herr2 : -(2 ^ 575 : Int) ≤ d2 ∧ d2 ≤ (2 ^ 575 : Int) := round576_err (k * G2)
  have hr1_bound : -(K1_BOUND : Int) < r1_i ∧ r1_i < (K1_BOUND : Int) := by
    refine linear_bound
      (M := (N : Int) * (2 ^ 576 : Int))
      (Ck := (B2 * (2 ^ 576 : Int) - (G1 : Int) * (N : Int)) * A1 +
             ((-B1) * (2 ^ 576 : Int) - (G2 : Int) * (N : Int)) * A2)
      (C1 := (N : Int) * A1) (C2 := (N : Int) * A2) (Bd := (2 ^ 575 : Int))
      (N := (N : Int)) (k := (k : Int)) (d1 := d1) (d2 := d2)
      (by decide) (by decide) (by decide)
      (Int.natCast_nonneg k) (Int.ofNat_le.mpr (Nat.le_of_lt hk))
      herr1.1 herr1.2 herr2.1 herr2.2 ?_ (by decide)
    have hdet := glv_det
    dsimp only [r1_i, d1, d2]
    have hkg1 : ((k * G1 : Nat) : Int) = (k : Int) * (G1 : Int) := Int.natCast_mul k G1
    have hkg2 : ((k * G2 : Nat) : Int) = (k : Int) * (G2 : Int) := Int.natCast_mul k G2
    rw [hkg1, hkg2]
    grind
  have hr2_bound : -(K2_BOUND : Int) < r2_i ∧ r2_i < (K2_BOUND : Int) := by
    refine linear_bound
      (M := (N : Int) * (2 ^ 576 : Int))
      (Ck := ((G1 : Int) * (N : Int) - B2 * (2 ^ 576 : Int)) * (-B1) +
             ((G2 : Int) * (N : Int) - (-B1) * (2 ^ 576 : Int)) * (-B2))
      (C1 := (N : Int) * (-B1)) (C2 := (N : Int) * B2) (Bd := (2 ^ 575 : Int))
      (N := (N : Int)) (k := (k : Int)) (d1 := -d1) (d2 := d2)
      (by decide) (by decide) (by decide)
      (Int.natCast_nonneg k) (Int.ofNat_le.mpr (Nat.le_of_lt hk))
      (Int.neg_le_neg herr1.2) (by have := Int.neg_le_neg herr1.1; simpa using this)
      herr2.1 herr2.2 ?_ (by decide)
    dsimp only [r2_i, d1, d2]
    have hkg1 : ((k * G1 : Nat) : Int) = (k : Int) * (G1 : Int) := Int.natCast_mul k G1
    have hkg2 : ((k * G2 : Nat) : Int) = (k : Int) * (G2 : Int) := Int.natCast_mul k G2
    rw [hkg1, hkg2]
    grind
  -- 4. Convert signed bounds `|r_i| < K_BOUND` to modular bounds `r < K_BOUND ∨ N - r < K_BOUND`
  clear_value c1 c2 r1 r2 r1_i r2_i d1 d2
  have hbound_convert : ∀ (r : Nat) (ri : Int) (Bnd : Nat),
      r < N → ((r : Int) - ri) % (N : Int) = 0 →
      -(Bnd : Int) < ri → ri < (Bnd : Int) → Bnd < N →
      r < Bnd ∨ N - r < Bnd := by
    intro r ri Bnd hr hcong hlo hhi hB
    have ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero hcong
    by_cases hnonneg : 0 ≤ ri
    · left
      have hq0 : q = 0 := by
        have : (r : Int) - ri = (N : Int) * q := hq
        have hlt : -(N : Int) < (r : Int) - ri ∧ (r : Int) - ri < (N : Int) := by omega
        by_cases h1 : q ≥ 1
        · have : (N : Int) * q ≥ (N : Int) := by
            have := Int.mul_le_mul_of_nonneg_left h1 (by unfold N; omega : (0 : Int) ≤ N)
            omega
          omega
        · by_cases h2 : q ≤ -1
          · have : (N : Int) * q ≤ -(N : Int) := by
              have := Int.mul_le_mul_of_nonneg_left h2 (by unfold N; omega : (0 : Int) ≤ N)
              omega
            omega
          · omega
      rw [hq0, Int.mul_zero] at hq
      omega
    · right
      have hq1 : q = 1 := by
        have hlt : 0 < (r : Int) - ri ∧ (r : Int) - ri < 2 * (N : Int) := by omega
        by_cases h1 : q ≥ 2
        · have : (N : Int) * q ≥ 2 * (N : Int) := by
            have := Int.mul_le_mul_of_nonneg_left h1 (by unfold N; omega : (0 : Int) ≤ N)
            omega
          omega
        · by_cases h2 : q ≤ 0
          · have : (N : Int) * q ≤ 0 := by
              have := Int.mul_le_mul_of_nonneg_left h2 (by unfold N; omega : (0 : Int) ≤ N)
              omega
            omega
          · omega
      rw [hq1, Int.mul_one] at hq
      omega
  have hK1_lt_N : K1_BOUND < N := by decide
  have hK2_lt_N : K2_BOUND < N := by decide
  exact ⟨hr1_lt, hr2_lt, hrecon,
    hbound_convert r1 r1_i K1_BOUND hr1_lt hr1_cong hr1_bound.1 hr1_bound.2 hK1_lt_N,
    hbound_convert r2 r2_i K2_BOUND hr2_lt hr2_cong hr2_bound.1 hr2_bound.2 hK2_lt_N⟩

end Secp384k1.CurveProofs
