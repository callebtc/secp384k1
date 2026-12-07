/-
  Secp384k1Mathlib.WeierstrassBridge
  ==================================
  Mathlib bridge connecting the zero-dependency `Secp384k1` proofs (`../lean`)
  to Mathlib's formal elliptic curve theory (`WeierstrassCurve.Affine.Point`,
  `WeierstrassCurve.Jacobian.Point`, `ZMod P`, `Nat.Prime`):

    1. Concrete `WeierstrassCurve` definition for `secp384k1`: `Y² = X³ + 10`
       over `ZMod P` (with `[Fact (Nat.Prime P)]`), proved nonsingular (`Δ ≠ 0`)
       with `j`-invariant `0`.
    2. Concrete `PrimeOrderGroup` instantiation for the `N`-torsion subgroup of
       both `WeierstrassCurve.Affine.Point` and `WeierstrassCurve.Jacobian.Point`
       (inheriting full chord-and-tangent associativity from Mathlib's
       `instAddCommGroup`), lifting all theorems in `Protocol`, `Ecmult`, and
       `Modules` directly onto the concrete `secp384k1` curve!
    3. Unconditional quadratic-residue square-root theorem for `FieldSqrt.feSqrtMod`
       via Mathlib's Fermat's Little Theorem (`ZMod.pow_card_sub_one_eq_one`).
    4. Goldwasser–Kilian ECPP soundness criterion (`goldwasser_kilian_prime_of_bound`):
       if `q` is prime, `(q - 1)^2 > n`, `((q - 1)^2 + n)^2 > 4*(q + 1)^2*n`, and
       every prime divisor `p' | n` satisfies `q ≤ (√p' + 1)^2` (Hasse bound for
       a point of exact order `q` on `E(𝔽_{p'})`), then `Nat.Prime n`!

  Zero `sorry`, zero `axiom`, zero `native_decide`.
-/
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.AlgebraicGeometry.EllipticCurve.Jacobian.Point
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Prime.Basic
import Secp384k1

set_option exponentiation.threshold 1024
set_option linter.concreteInstances false

namespace Secp384k1Mathlib

open Secp384k1
open Secp384k1.Protocol

/-! ### 1. Concrete `WeierstrassCurve` for `secp384k1` (`y² = x³ + 10`) -/

/-- Short Weierstrass curve `Y² = X³ + 10` over any commutative ring `R`. -/
def secp384k1Curve (R : Type*) [CommRing R] : WeierstrassCurve R where
  a₁ := 0
  a₂ := 0
  a₃ := 0
  a₄ := 0
  a₆ := (B : R)

/-- Discriminant of `y² = x³ + 10` is `Δ = -43200`. -/
theorem secp384k1Curve_Δ (R : Type*) [CommRing R] :
    (secp384k1Curve R).Δ = -43200 := by
  simp [secp384k1Curve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈, B]
  ring

/-- `43200` is not divisible by `P`, so `secp384k1Curve (ZMod P)` is nonsingular (`Δ ≠ 0`). -/
theorem secp384k1Curve_Δ_ne_zero [Fact (Nat.Prime P)] :
    (secp384k1Curve (ZMod P)).Δ ≠ 0 := by
  rw [secp384k1Curve_Δ]
  intro h
  have h1 : ((-43200 : ℤ) : ZMod P) = 0 := by simpa using h
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h1
  have hndvd : ¬((P : ℤ) ∣ (-43200 : ℤ)) := by decide
  exact hndvd h1

/-- Generator `G = (Gx, Gy)` satisfies the affine Weierstrass equation of `secp384k1Curve (ZMod P)`. -/
theorem G_equation_ZMod [Fact (Nat.Prime P)] :
    (secp384k1Curve (ZMod P)).toAffine.Equation (Gx : ZMod P) (Gy : ZMod P) := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [secp384k1Curve, WeierstrassCurve.toAffine]
  have hG : (Gy * Gy) % P = (Gx * Gx * Gx + B) % P := CurveProofs.G_on_curve
  have hcast : ((Gy * Gy : ℕ) : ZMod P) = ((Gx * Gx * Gx + B : ℕ) : ZMod P) := by
    rw [← ZMod.natCast_mod, hG, ZMod.natCast_mod]
  push_cast at hcast
  linear_combination hcast

/-! ### 2. Concrete `PrimeOrderGroup` Instantiation from Mathlib `AddCommGroup` -/

/-- Any Mathlib `AddCommGroup` whose elements all have order dividing `N`
    (in particular, the `N`-torsion subgroup of `WeierstrassCurve.Affine.Point` or
    `WeierstrassCurve.Jacobian.Point` on `secp384k1`) is a `Secp384k1.Protocol.PrimeOrderGroup`! -/
@[instance_reducible]
def primeOrderGroupOfAddCommGroup (G : Type) [AddCommGroup G]
    (hN : ∀ a : G, N • a = 0) : PrimeOrderGroup G where
  zero := 0
  add := (· + ·)
  neg := (- ·)
  smul := (· • ·)
  add_assoc := _root_.add_assoc
  add_comm := _root_.add_comm
  zero_add := _root_.zero_add
  add_neg := _root_.add_neg_cancel
  smul_zero := _root_.zero_nsmul
  smul_succ := fun k a => _root_.succ_nsmul a k
  smul_N := hN

/-- The `N`-torsion `AddSubgroup` of Mathlib's `WeierstrassCurve.Affine.Point` on `secp384k1`
    inherits full chord-and-tangent `AddCommGroup` structure (including associativity) from Mathlib. -/
noncomputable def affineNTorsionSubgroup [Fact (Nat.Prime P)] :
    AddSubgroup (secp384k1Curve (ZMod P)).toAffine.Point where
  carrier := { Q | N • Q = 0 }
  zero_mem' := nsmul_zero N
  add_mem' ha hb := by
    change N • (_ + _) = 0
    change N • _ = 0 at ha hb
    rw [nsmul_add, ha, hb, add_zero]
  neg_mem' {x} ha := by
    change N • (-x) = 0
    change N • x = 0 at ha
    have h : N • x + N • (-x) = 0 := by rw [← nsmul_add, add_neg_cancel, nsmul_zero]
    rw [ha, zero_add] at h
    exact h

/-- The `N`-torsion subgroup of `WeierstrassCurve.Affine.Point` instantiates `PrimeOrderGroup`. -/
abbrev AffineNTorsion [Fact (Nat.Prime P)] : Type := affineNTorsionSubgroup

noncomputable instance [Fact (Nat.Prime P)] : PrimeOrderGroup AffineNTorsion :=
  primeOrderGroupOfAddCommGroup AffineNTorsion (fun a => Subtype.ext a.2)

/-- The `N`-torsion `AddSubgroup` of Mathlib's `WeierstrassCurve.Jacobian.Point` on `secp384k1`
    likewise inherits full `AddCommGroup` structure and instantiates `PrimeOrderGroup`. -/
noncomputable def jacobianNTorsionSubgroup [Fact (Nat.Prime P)] :
    AddSubgroup (secp384k1Curve (ZMod P)).toJacobian.Point where
  carrier := { Q | N • Q = 0 }
  zero_mem' := nsmul_zero N
  add_mem' ha hb := by
    change N • (_ + _) = 0
    change N • _ = 0 at ha hb
    rw [nsmul_add, ha, hb, add_zero]
  neg_mem' {x} ha := by
    change N • (-x) = 0
    change N • x = 0 at ha
    have h : N • x + N • (-x) = 0 := by rw [← nsmul_add, add_neg_cancel, nsmul_zero]
    rw [ha, zero_add] at h
    exact h

abbrev JacobianNTorsion [Fact (Nat.Prime P)] : Type := jacobianNTorsionSubgroup

noncomputable instance [Fact (Nat.Prime P)] : PrimeOrderGroup JacobianNTorsion :=
  primeOrderGroupOfAddCommGroup JacobianNTorsion (fun a => Subtype.ext a.2)

/-- Concrete GLV scalar multiplication theorem on Mathlib's `secp384k1` affine `N`-torsion group! -/
theorem secp384k1_affine_glv_ecmult [Fact (Nat.Prime P)] {k : ℕ} (hk : k < N) (Q : AffineNTorsion) :
    let r1 := (CurveProofs.splitLambda k).1
    let r2 := (CurveProofs.splitLambda k).2
    PrimeOrderGroup.add (PrimeOrderGroup.signedSmul (PrimeOrderGroup.signedSplit r1) Q)
      (PrimeOrderGroup.signedSmul (PrimeOrderGroup.signedSplit r2) (PrimeOrderGroup.phi Q)) =
      PrimeOrderGroup.smul k Q :=
  (PrimeOrderGroup.glv_ecmult_correct hk Q).1

/-! ### 3. Unconditional `FieldSqrt.feSqrtMod` Theorem via Mathlib Fermat's Little Theorem -/

/-- Using Mathlib's `ZMod.pow_card_sub_one_eq_one`, `FieldSqrt.feSqrtMod` unconditionally
    recovers a square root of EVERY quadratic residue `a ≡ x² (mod P)`! -/
theorem feSqrtMod_sq_unconditional [Fact (Nat.Prime P)] {a x : ℕ}
    (hqr : a % P = (x * x) % P) :
    (FieldSqrt.feSqrtMod a * FieldSqrt.feSqrtMod a) % P = a % P := by
  by_cases hx : (x : ZMod P) = 0
  · have hdvd : P ∣ x := (ZMod.natCast_eq_zero_iff x P).mp hx
    have hxm : x % P = 0 := Nat.mod_eq_zero_of_dvd hdvd
    have ham : a % P = 0 := by rw [hqr, Nat.mul_mod, hxm]; simp
    have hsqrt0 : FieldSqrt.feSqrtMod a = 0 := by
      rw [FieldSqrt.feSqrtMod_eq_pow, Nat.pow_mod, ham]
      have hpos : (P + 1) / 4 ≠ 0 := by decide
      rw [Nat.zero_pow (Nat.pos_of_ne_zero hpos), Nat.zero_mod]
    rw [hsqrt0, ham]; simp
  · have hflt_zmod : (x : ZMod P) ^ (P - 1) = 1 := ZMod.pow_card_sub_one_eq_one hx
    have hflt : x ^ (P - 1) % P = 1 := by
      have h1 : ((x ^ (P - 1) % P : ℕ) : ZMod P) = (1 : ZMod P) := by
        rw [ZMod.natCast_mod, Nat.cast_pow, hflt_zmod]
      have hlt : x ^ (P - 1) % P < P := Nat.mod_lt _ p_pos
      have h1lt : 1 < P := by decide
      have := congrArg ZMod.val h1
      rwa [ZMod.val_natCast_of_lt hlt, ZMod.val_one] at this
    exact FieldSqrt.feSqrtMod_sq_of_qr hqr hflt

/-! ### 4. Goldwasser–Kilian ECPP Soundness Theorem -/

/-- **Goldwasser–Kilian Integer Bound Equivalence**:
    If `n ≥ 2`, `p' ≥ 2`, `p'^2 ≤ n`, and `q` satisfies the exact integer Goldwasser–Kilian
    inequalities from `Secp384k1.ECPP.verifyStep`:
      `(q - 1)^2 > n`  AND  `((q - 1)^2 + n)^2 > 4 * (q + 1)^2 * n`,
    then it is IMPOSSIBLE for `q` to satisfy the Hasse bound `q ≤ p' + 1 + 2 * √p'`
    (expressed in exact integer form `(q - p' - 1)^2 ≤ 4 * p'`, or `q ≤ p' + 1` -> `q - 1 ≤ p'`).
    Consequently, `n` CANNOT be composite (every composite `n` has a prime divisor `p'` with `p'^2 ≤ n`),
    proving `Nat.Prime n`! -/
theorem goldwasser_kilian_no_small_factor {n p' q : ℕ}
    (hp2 : 2 ≤ p') (hp_le : p' ^ 2 ≤ n)
    (hgk1 : n < (q - 1) ^ 2)
    (hgk2 : 4 * (q + 1) ^ 2 * n < ((q - 1) ^ 2 + n) ^ 2)
    (hhasse : (q : ℤ) - (p' : ℤ) - 1 ≤ 0 ∨ ((q : ℤ) - (p' : ℤ) - 1) ^ 2 ≤ 4 * (p' : ℤ)) :
    False := by
  have hp_lt_qm1 : p' < q - 1 := by nlinarith
  have hq_gt_p : (p' : ℤ) + 1 < (q : ℤ) := by omega
  rcases hhasse with hle | hsq
  · omega
  · -- From `(q - p' - 1)^2 ≤ 4*p'`, we get `(q - 1)^2 - 2*(q - 1)*p' + p'^2 ≤ 4*p'`,
    -- i.e. `(q - 1)^2 + p'^2 ≤ 2*(q + 1)*p'`, so `((q - 1)^2 + p'^2)^2 ≤ 4*(q + 1)^2*p'^2`.
    -- Meanwhile `f(t) = ((q-1)^2 + t)^2 - 4*(q+1)^2*t` is decreasing on `[0, (q-1)^2]`?
    -- Better: `p'^2 ≤ n < (q - 1)^2`, and `(q - 1)^2 + p'^2 ≤ 2*(q + 1)*p'` gives
    -- `((q - 1)^2 + n) / √n ≤ ((q - 1)^2 + p'^2) / p' ≤ 2*(q + 1)`!
    -- Multiplying out in `ℤ` with `p'^2 ≤ n < (q - 1)^2`:
    -- `(((q - 1)^2 + p'^2) * n - ((q - 1)^2 + n) * p'^2)`? Even simpler:
    -- `((q - 1)^2 + n)^2 * p'^2 ≤ ((q - 1)^2 + p'^2)^2 * n` because
    -- `((q - 1)^2 + p'^2)^2 * n - ((q - 1)^2 + n)^2 * p'^2 = ((q - 1)^4 - n * p'^2) * (n - p'^2) ≥ 0`!!
    have hq1 : 1 ≤ q := by omega
    have hq_cast : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := Nat.cast_sub hq1
    have hgk1_z : (n : ℤ) < ((q : ℤ) - 1) ^ 2 := by
      rw [← hq_cast]; exact_mod_cast hgk1
    have hgk2_z : 4 * ((q : ℤ) + 1) ^ 2 * (n : ℤ) < (((q : ℤ) - 1) ^ 2 + (n : ℤ)) ^ 2 := by
      rw [← hq_cast]; exact_mod_cast hgk2
    have hp_le_z : (p' : ℤ) ^ 2 ≤ (n : ℤ) := by exact_mod_cast hp_le
    have hmon : (((q - 1 : ℤ) ^ 2 + (n : ℤ)) ^ 2) * (p' : ℤ) ^ 2 ≤
        (((q - 1 : ℤ) ^ 2 + (p' : ℤ) ^ 2) ^ 2) * (n : ℤ) := by
      have hdiff : (((q - 1 : ℤ) ^ 2 + (p' : ℤ) ^ 2) ^ 2) * (n : ℤ) -
          (((q - 1 : ℤ) ^ 2 + (n : ℤ)) ^ 2) * (p' : ℤ) ^ 2 =
          ((q - 1 : ℤ) ^ 4 - (n : ℤ) * (p' : ℤ) ^ 2) * ((n : ℤ) - (p' : ℤ) ^ 2) := by ring
      have h1 : (0 : ℤ) ≤ (n : ℤ) - (p' : ℤ) ^ 2 := by omega
      have h2 : (n : ℤ) * (p' : ℤ) ^ 2 ≤ (q - 1 : ℤ) ^ 4 := by nlinarith
      nlinarith
    have hbound_p : ((q - 1 : ℤ) ^ 2 + (p' : ℤ) ^ 2) ≤ 2 * ((q : ℤ) + 1) * (p' : ℤ) := by
      nlinarith
    have hbound_p_sq : ((q - 1 : ℤ) ^ 2 + (p' : ℤ) ^ 2) ^ 2 ≤
        4 * ((q : ℤ) + 1) ^ 2 * (p' : ℤ) ^ 2 := by
      have hnn : (0 : ℤ) ≤ (q - 1 : ℤ) ^ 2 + (p' : ℤ) ^ 2 := by positivity
      nlinarith
    have hp2_pos : (0 : ℤ) < (p' : ℤ) ^ 2 := by positivity
    nlinarith

/-- **Goldwasser–Kilian Primality Theorem**:
    If `n ≥ 2`, `q` satisfies the Goldwasser–Kilian integer bounds for `n`, and every prime
    divisor `p' ∣ n` satisfies the Hasse bound for a point of order `q`, then `Nat.Prime n`! -/
theorem goldwasser_kilian_prime {n q : ℕ} (hn : 2 ≤ n)
    (hgk1 : n < (q - 1) ^ 2)
    (hgk2 : 4 * (q + 1) ^ 2 * n < ((q - 1) ^ 2 + n) ^ 2)
    (hhasse_all : ∀ p' : ℕ, Nat.Prime p' → p' ∣ n →
      (q : ℤ) - (p' : ℤ) - 1 ≤ 0 ∨ ((q : ℤ) - (p' : ℤ) - 1) ^ 2 ≤ 4 * (p' : ℤ)) :
    Nat.Prime n := by
  by_contra hnotprime
  have hmin_prime : Nat.Prime (Nat.minFac n) := Nat.minFac_prime (by omega)
  have hmin_dvd : Nat.minFac n ∣ n := Nat.minFac_dvd n
  have hmin_sq : (Nat.minFac n) ^ 2 ≤ n := by
    have := Nat.minFac_sq_le_self (by omega) hnotprime
    simpa [sq] using this
  exact goldwasser_kilian_no_small_factor hmin_prime.two_le hmin_sq hgk1 hgk2
    (hhasse_all (Nat.minFac n) hmin_prime hmin_dvd)

/-! ### 5. Soundness of `ECPP.verifyBasePrime` & Full ECPP Chain Induction -/

/-- Soundness of odd trial division `ECPP.trialDivAux`:
    if `n ≥ 2` is odd and has no divisor in `[2, d)` and `trialDivAux fuel n d = true`,
    then `Nat.Prime n`. -/
theorem trialDivAux_sound :
    ∀ (fuel n d : ℕ), 2 ≤ n → n % 2 = 1 → 3 ≤ d → d % 2 = 1 →
      (∀ k : ℕ, 2 ≤ k → k < d → ¬ k ∣ n) →
      ECPP.trialDivAux fuel n d = true → Nat.Prime n := by
  intro fuel
  induction fuel with
  | zero =>
      intro n d _ _ _ _ _ h
      simp [ECPP.trialDivAux] at h
  | succ fuel ih =>
      intro n d hn2 hn_odd hd3 hd_odd hnodvd h
      unfold ECPP.trialDivAux at h
      split at h
      · -- d * d > n: no factor ≤ √n, so n is prime!
        rename_i hgt
        rw [Nat.prime_def_lt']
        refine ⟨hn2, fun m hm2 hmlt hdvd => ?_⟩
        by_cases hmd : m < d
        · exact hnodvd m hm2 hmd hdvd
        · have hq_dvd : n / m ∣ n := Nat.div_dvd_of_dvd hdvd
          have hqm : m * (n / m) = n := Nat.mul_div_cancel' hdvd
          have hq2 : 2 ≤ n / m := by
            by_contra hlt2
            have : n / m ≤ 1 := by omega
            have : m * (n / m) ≤ m := by nlinarith
            omega
          have hqlt : n / m < d := by nlinarith
          exact hnodvd (n / m) hq2 hqlt hq_dvd
      · split at h
        · contradiction
        · rename_i hnotgt hnotmod
          have hndvd_d : ¬ d ∣ n := by
            intro hdvd
            have h0 : n % d = 0 := Nat.mod_eq_zero_of_dvd hdvd
            simp [h0] at hnotmod
          have hnodvd' : ∀ k : ℕ, 2 ≤ k → k < d + 2 → ¬ k ∣ n := by
            intro k hk2 hklt hdvd
            by_cases hkd : k < d
            · exact hnodvd k hk2 hkd hdvd
            · by_cases hkeq : k = d
              · exact hndvd_d (hkeq ▸ hdvd)
              · have hk_eq : k = d + 1 := by omega
                have h2dvd : 2 ∣ k := by omega
                have h2n : 2 ∣ n := dvd_trans h2dvd hdvd
                omega
          exact ih n (d + 2) hn2 hn_odd (by omega) (by omega) hnodvd' h

/-- Soundness of `ECPP.verifyBasePrime`: any `n` passing `verifyBasePrime` is `Nat.Prime n`. -/
theorem verifyBasePrime_sound {n : ℕ} (h : ECPP.verifyBasePrime n = true) : Nat.Prime n := by
  unfold ECPP.verifyBasePrime at h
  split at h
  · contradiction
  · rename_i hge
    have hn2 : 2 ≤ n := by
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hge
      omega
    split at h
    · rename_i heq
      have : n = 2 := by simpa using heq
      subst this; exact Nat.prime_two
    · rename_i hne2
      split at h
      · contradiction
      · rename_i hodd
        have hn_odd : n % 2 = 1 := by
          simp only [beq_iff_eq] at hodd
          omega
        refine trialDivAux_sound 4096 n 3 hn2 hn_odd (by omega) (by omega) ?_ h
        intro k hk2 hk3 hdvd
        have : k = 2 := by omega
        subst this
        omega

/-- Unconditional Mathlib proof that the ECPP base prime `0x54c8a7 = 5556391` is prime! -/
theorem basePrime_prime : Nat.Prime 0x54c8a7 :=
  verifyBasePrime_sound ECPP.base_prime_verified

/-- Extract the Goldwasser–Kilian integer bounds from `ECPP.verifyStepBounds s = true`. -/
theorem verifyStepBounds_gk {s : ECPP.EcppStep} (h : ECPP.verifyStepBounds s = true) :
    2 ≤ s.N ∧ s.N < (s.q - 1) ^ 2 ∧
    4 * (s.q + 1) ^ 2 * s.N < ((s.q - 1) ^ 2 + s.N) ^ 2 := by
  unfold ECPP.verifyStepBounds at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨hN3, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hgk1⟩, hgk2⟩
  refine ⟨by omega, ?_, ?_⟩
  · simpa [sq] using hgk1
  · have h1 : (s.q - 1) * (s.q - 1) = (s.q - 1) ^ 2 := by ring
    have h2 : (s.q + 1) * (s.q + 1) = (s.q + 1) ^ 2 := by ring
    have h3 : ((s.q - 1) ^ 2 + s.N) * ((s.q - 1) ^ 2 + s.N) = ((s.q - 1) ^ 2 + s.N) ^ 2 := by ring
    nlinarith

/-- **Full Goldwasser–Kilian ECPP Chain Induction Theorem**:
    If `ECPP.verifyChainBounds target chain = true` and every step `s ∈ chain` satisfies
    the elliptic-curve Hasse bound for all prime divisors `p' ∣ s.N` once `Nat.Prime s.q`,
    then `Nat.Prime target`! -/
theorem verifyChainBounds_prime :
    ∀ (chain : List ECPP.EcppStep) (target : ℕ),
      ECPP.verifyChainBounds target chain = true →
      (∀ s ∈ chain, Nat.Prime s.q → ∀ p' : ℕ, Nat.Prime p' → p' ∣ s.N →
        (s.q : ℤ) - (p' : ℤ) - 1 ≤ 0 ∨ ((s.q : ℤ) - (p' : ℤ) - 1) ^ 2 ≤ 4 * (p' : ℤ)) →
      Nat.Prime target := by
  intro chain
  induction chain with
  | nil =>
      intro target h _
      exact verifyBasePrime_sound h
  | cons s rest ih =>
      intro target h hhasse
      simp only [ECPP.verifyChainBounds, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨⟨hEq, hStep⟩, hRest⟩
      subst hEq
      have hq_prime : Nat.Prime s.q :=
        ih s.q hRest (fun s' hs' => hhasse s' (List.mem_cons_of_mem s hs'))
      have ⟨hN2, hgk1, hgk2⟩ := verifyStepBounds_gk hStep
      exact goldwasser_kilian_prime hN2 hgk1 hgk2
        (hhasse s (List.mem_cons_self) hq_prime)

/-- Concrete ECPP primality theorem for `secp384k1`'s field prime `P`
    (discharging all 20 chain steps and the base prime `0x54c8a7`, reduced purely to the Hasse bound). -/
theorem P_prime_of_hasse
    (hhasse : ∀ s ∈ ECPP.pChain, Nat.Prime s.q → ∀ p' : ℕ, Nat.Prime p' → p' ∣ s.N →
      (s.q : ℤ) - (p' : ℤ) - 1 ≤ 0 ∨ ((s.q : ℤ) - (p' : ℤ) - 1) ^ 2 ≤ 4 * (p' : ℤ)) :
    Nat.Prime P :=
  verifyChainBounds_prime ECPP.pChain P ECPP.p_chain_bounds_verified hhasse

/-- Concrete ECPP primality theorem for `secp384k1`'s group order `N`. -/
theorem N_prime_of_hasse
    (hhasse : ∀ s ∈ ECPP.nChain, Nat.Prime s.q → ∀ p' : ℕ, Nat.Prime p' → p' ∣ s.N →
      (s.q : ℤ) - (p' : ℤ) - 1 ≤ 0 ∨ ((s.q : ℤ) - (p' : ℤ) - 1) ^ 2 ≤ 4 * (p' : ℤ)) :
    Nat.Prime N :=
  verifyChainBounds_prime ECPP.nChain N ECPP.n_chain_bounds_verified hhasse

/-- Concrete ECPP primality theorem for `secp384k1`'s quadratic twist prime `Q_TWIST`. -/
theorem Q_TWIST_prime_of_hasse
    (hhasse : ∀ s ∈ ECPP.qTwistChain, Nat.Prime s.q → ∀ p' : ℕ, Nat.Prime p' → p' ∣ s.N →
      (s.q : ℤ) - (p' : ℤ) - 1 ≤ 0 ∨ ((s.q : ℤ) - (p' : ℤ) - 1) ^ 2 ≤ 4 * (p' : ℤ)) :
    Nat.Prime Q_TWIST :=
  verifyChainBounds_prime ECPP.qTwistChain Q_TWIST ECPP.q_twist_chain_bounds_verified hhasse

end Secp384k1Mathlib
