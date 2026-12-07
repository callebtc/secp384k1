/-
  Secp384k1.GroupFormulas
  =======================
  Formal algebraic verification of the `a = 0` Jacobian group formulas in
  `src/group_impl.h`:
    - `secp384k1_gej_double` (`src/group_impl.h:513-543`)
    - `secp384k1_gej_add_var` (`src/group_impl.h:582-640`)
    - `secp384k1_gej_add_ge_var` (`src/group_impl.h:647-703`)
    - `secp384k1_gej_add_zinv_var` (`src/group_impl.h:710-772`)
    - GLV endomorphism `φ(X, Y, Z) = (β·X, Y, Z)` curve preservation and
      homomorphism properties.

  All polynomial identities are proved over `ℤ` (hence hold in every commutative
  ring, in particular `𝔽_P` for `secp384k1`), with zero external dependencies
  and zero `sorry`.
-/
import Secp384k1.Params

set_option exponentiation.threshold 1024

namespace Secp384k1.GroupFormulas

/-- Jacobian curve point `(X, Y, Z)` over `ℤ` (representing `(X/Z², Y/Z³)`). -/
structure Gej where
  x : Int
  y : Int
  z : Int
  deriving Repr, DecidableEq

/-- Affine point `(x, y)` over `ℤ`. -/
structure Ge where
  x : Int
  y : Int
  deriving Repr, DecidableEq

/-- Curve equation in Jacobian coordinates for `y² = x³ + b`: `Y² = X³ + b·Z⁶`. -/
def Gej.OnCurve (b : Int) (p : Gej) : Prop :=
  p.y ^ 2 = p.x ^ 3 + b * p.z ^ 6

/-- Curve equation in affine coordinates: `y² = x³ + b`. -/
def Ge.OnCurve (b : Int) (p : Ge) : Prop :=
  p.y ^ 2 = p.x ^ 3 + b

/-- Curve equation in Jacobian coordinates modulo `P`. -/
def Gej.OnCurveMod (b m : Int) (p : Gej) : Prop :=
  (p.y ^ 2 - (p.x ^ 3 + b * p.z ^ 6)) % m = 0

/-! ### 1. `secp384k1_gej_double` (`src/group_impl.h:519-542`)

In `src/group_impl.h`:
```
L  = (3/2) * X1^2
S  = Y1^2
T  = -X1 * S
X3 = L^2 + 2 * T
Y3 = -(L * (X3 + T) + S^2)
Z3 = Y1 * Z1
```
To state this over `ℤ` without fractions, we parameterize by any `L : Int`
satisfying `2 * L = 3 * X1^2` (or in `𝔽_P`, `2 * L ≡ 3 * X1^2 (mod P)`).
-/

def gejDoubleWithL (a : Gej) (L : Int) : Gej :=
  let s := a.y ^ 2
  let t := -a.x * s
  let x3 := L ^ 2 + 2 * t
  let y3 := -(L * (x3 + t) + s ^ 2)
  let z3 := a.y * a.z
  ⟨x3, y3, z3⟩

/-- Cleared-denominator version of `gej_double` (scaled by `2` in `Z`, `4` in `X`, `8` in `Y`):
    `4 * X3`, `8 * Y3`, `2 * Z3` are pure integer polynomials in `(X1, Y1, Z1)`. -/
def gejDoubleScaled (a : Gej) : Gej :=
  let L2 := 3 * a.x ^ 2
  let s := a.y ^ 2
  let t := -a.x * s
  let x3 := L2 ^ 2 + 8 * t
  let y3 := -(L2 * (x3 + 4 * t) + 8 * s ^ 2)
  let z3 := 2 * a.y * a.z
  ⟨x3, y3, z3⟩

/-- `gejDoubleWithL` scales to `gejDoubleScaled` whenever `2 * L = 3 * a.x^2`. -/
theorem gejDoubleWithL_scaled (a : Gej) (L : Int) (hL : 2 * L = 3 * a.x ^ 2) :
    let r := gejDoubleWithL a L
    let rs := gejDoubleScaled a
    4 * r.x = rs.x ∧ 8 * r.y = rs.y ∧ 2 * r.z = rs.z := by
  dsimp only [gejDoubleWithL, gejDoubleScaled]
  refine ⟨by grind, by grind, by grind⟩

/-- **Curve preservation for `secp384k1_gej_double` (exact polynomial identity over `ℤ`).**
    If `a` lies on `Y² = X³ + b·Z⁶`, then `gejDoubleScaled a` lies on `Y² = X³ + b·Z⁶`. -/
theorem gejDoubleScaled_onCurve (b : Int) (a : Gej) (ha : a.OnCurve b) :
    (gejDoubleScaled a).OnCurve b := by
  unfold Gej.OnCurve gejDoubleScaled at *
  dsimp only
  grind

/-- **Curve preservation for `secp384k1_gej_double` with `2 * L = 3 * X1^2`.** -/
theorem gejDoubleWithL_onCurve (b : Int) (a : Gej) (L : Int)
    (ha : a.OnCurve b) (hL : 2 * L = 3 * a.x ^ 2) :
    (gejDoubleWithL a L).OnCurve b := by
  have hs := gejDoubleScaled_onCurve b a ha
  have ⟨hx, hy, hz⟩ := gejDoubleWithL_scaled a L hL
  unfold Gej.OnCurve at *
  grind

/-- **Affine chord-and-tangent equivalence for `secp384k1_gej_double`.**
    Let `x1 = X1/Z1²`, `y1 = Y1/Z1³`, `λ = 3*x1²/(2*y1) = 3*X1²/(2*Y1*Z1)`.
    Then `(X3/Z3², Y3/Z3³)` equals `(λ² - 2*x1, λ*(x1 - X3/Z3²) - y1)`,
    verified here in cleared-denominator polynomial form over `ℤ`:
    1. `4 * Y1² * Z1² * X3 = (9 * X1⁴ - 8 * X1 * Y1²) * Z3²`
    2. `8 * Y1³ * Z1³ * Y3 = (3 * X1² * (4 * X1 * Y1² - (9 * X1⁴ - 8 * X1 * Y1²)) - 8 * Y1⁴) * Z3³` -/
theorem gejDoubleWithL_affine_equiv (a : Gej) (L : Int) (hL : 2 * L = 3 * a.x ^ 2) :
    let r := gejDoubleWithL a L
    4 * a.y ^ 2 * a.z ^ 2 * r.x = (9 * a.x ^ 4 - 8 * a.x * a.y ^ 2) * r.z ^ 2 ∧
    8 * a.y ^ 3 * a.z ^ 3 * r.y =
      (3 * a.x ^ 2 * (4 * a.x * a.y ^ 2 - (9 * a.x ^ 4 - 8 * a.x * a.y ^ 2)) - 8 * a.y ^ 4) *
        r.z ^ 3 := by
  dsimp only [gejDoubleWithL]
  refine ⟨by grind, by grind⟩

/-! ### 2. `secp384k1_gej_add_var` (`src/group_impl.h:599-639`)

In `src/group_impl.h`:
```
z22 = b.z^2,  z12 = a.z^2
u1  = a.x * z22,  u2 = b.x * z12
s1  = a.y * z22 * b.z,  s2 = b.y * z12 * a.z
h   = u2 - u1
i   = s1 - s2
rzr = h * b.z
r.z = a.z * rzr
h2  = -h^2
h3  = h2 * h = -h^3
t   = u1 * h2
r.x = i^2 + h3 + 2*t
r.y = (t + r.x) * i + h3 * s1
```
-/

/-- Exact algebraic model of the general branch of `secp384k1_gej_add_var`. -/
def gejAddVar (a b : Gej) : Gej × Int :=
  let z22 := b.z ^ 2
  let z12 := a.z ^ 2
  let u1 := a.x * z22
  let u2 := b.x * z12
  let s1 := a.y * z22 * b.z
  let s2 := b.y * z12 * a.z
  let h := -u1 + u2
  let i := -s2 + s1
  let rzr := h * b.z
  let rz := a.z * rzr
  let h2 := -(h ^ 2)
  let h3 := h2 * h
  let t := u1 * h2
  let rx := i ^ 2 + h3 + t + t
  let ry := (t + rx) * i + h3 * s1
  (⟨rx, ry, rz⟩, rzr)

/-- **Z-ratio identity for `secp384k1_gej_add_var`**: `r.z = a.z * rzr`. -/
theorem gejAddVar_zratio (a b : Gej) :
    (gejAddVar a b).1.z = a.z * (gejAddVar a b).2 := rfl

/-- **Curve preservation for `secp384k1_gej_add_var` (exact polynomial identity over `ℤ`).**
    If `a` and `b` lie on `Y² = X³ + b_coeff·Z⁶`, then `(gejAddVar a b).1` also lies
    on `Y² = X³ + b_coeff·Z⁶`. -/
theorem gejAddVar_onCurve (b_coeff : Int) (a b : Gej)
    (ha : a.OnCurve b_coeff) (hb : b.OnCurve b_coeff) :
    (gejAddVar a b).1.OnCurve b_coeff := by
  unfold Gej.OnCurve gejAddVar at *
  dsimp only
  -- Express `s1² - s2²` in terms of `u1³ - u2³` using `ha` and `hb`:
  have hs1 : (a.y * b.z ^ 2 * b.z) ^ 2 = (a.x * b.z ^ 2) ^ 3 + b_coeff * (a.z * b.z) ^ 6 := by grind
  have hs2 : (b.y * a.z ^ 2 * a.z) ^ 2 = (b.x * a.z ^ 2) ^ 3 + b_coeff * (a.z * b.z) ^ 6 := by grind
  grind

/-- **Affine chord equivalence for `secp384k1_gej_add_var`.**
    Let `u1 = X1·Z2²`, `u2 = X2·Z1²`, `s1 = Y1·Z2³`, `s2 = Y2·Z1³`,
    `h = u2 - u1`, `i = s1 - s2`, so the affine slope is `λ = (y2 - y1)/(x2 - x1) = -i/(h·Z1·Z2)`.
    Then `(X3/Z3², Y3/Z3³)` equals `(λ² - x1 - x2, λ*(x1 - X3/Z3²) - y1)`,
    proved in cleared-denominator polynomial form over `ℤ`:
    1. `X3 = i² - h²·(u1 + u2)`
    2. `Y3 = i·(X3 - u1·h²) - s1·h³` (since `λ = -i/(h·Z1·Z2)` so `λ·(x1 - x3) = (-i)·(u1·h² - X3)/Z3³`) -/
theorem gejAddVar_affine_equiv (a b : Gej) :
    let r := (gejAddVar a b).1
    let u1 := a.x * b.z ^ 2
    let u2 := b.x * a.z ^ 2
    let s1 := a.y * b.z ^ 3
    let s2 := b.y * a.z ^ 3
    let h := u2 - u1
    let i := s1 - s2
    r.z = a.z * b.z * h ∧
    r.x = i ^ 2 - h ^ 2 * (u1 + u2) ∧
    r.y = i * (r.x - u1 * h ^ 2) - s1 * h ^ 3 := by
  dsimp only [gejAddVar]
  refine ⟨by grind, by grind, by grind⟩

/-! ### 3. `secp384k1_gej_add_ge_var` (`src/group_impl.h:647-703`) -/

/-- Exact algebraic model of the general branch of `secp384k1_gej_add_ge_var`. -/
def gejAddGeVar (a : Gej) (b : Ge) : Gej × Int :=
  let z12 := a.z ^ 2
  let u1 := a.x
  let u2 := b.x * z12
  let s1 := a.y
  let s2 := b.y * z12 * a.z
  let h := -u1 + u2
  let i := -s2 + s1
  let rzr := h
  let rz := a.z * h
  let h2 := -(h ^ 2)
  let h3 := h2 * h
  let t := u1 * h2
  let rx := i ^ 2 + h3 + t + t
  let ry := (t + rx) * i + h3 * s1
  (⟨rx, ry, rz⟩, rzr)

/-- **`secp384k1_gej_add_ge_var` is identical to `secp384k1_gej_add_var` with `b.z = 1`.** -/
theorem gejAddGeVar_eq_gejAddVar (a : Gej) (b : Ge) :
    gejAddGeVar a b = gejAddVar a ⟨b.x, b.y, 1⟩ := by
  unfold gejAddGeVar gejAddVar
  simp

/-- Curve preservation for `secp384k1_gej_add_ge_var`. -/
theorem gejAddGeVar_onCurve (b_coeff : Int) (a : Gej) (b : Ge)
    (ha : a.OnCurve b_coeff) (hb : b.OnCurve b_coeff) :
    (gejAddGeVar a b).1.OnCurve b_coeff := by
  rw [gejAddGeVar_eq_gejAddVar]
  apply gejAddVar_onCurve b_coeff a ⟨b.x, b.y, 1⟩ ha
  unfold Gej.OnCurve Ge.OnCurve at *
  simpa using hb

/-! ### 4. `secp384k1_gej_add_zinv_var` (`src/group_impl.h:710-772`) -/

/-- Exact algebraic model of the general branch of `secp384k1_gej_add_zinv_var`. -/
def gejAddZinvVar (a : Gej) (b : Ge) (bzinv : Int) : Gej :=
  let az := a.z * bzinv
  let z12 := az ^ 2
  let u1 := a.x
  let u2 := b.x * z12
  let s1 := a.y
  let s2 := b.y * z12 * az
  let h := -u1 + u2
  let i := -s2 + s1
  let rz := a.z * h
  let h2 := -(h ^ 2)
  let h3 := h2 * h
  let t := u1 * h2
  let rx := i ^ 2 + h3 + t + t
  let ry := (t + rx) * i + h3 * s1
  ⟨rx, ry, rz⟩

/-- **Isomorphism theorem for `secp384k1_gej_add_zinv_var`**:
    Scaling `r.z` by `bzinv` yields the exact output of `gejAddGeVar ⟨a.x, a.y, a.z * bzinv⟩ b`,
    matching the comment in `src/group_impl.h:729-736`:
    `(rx, ry, rz * bzinv) = (ax, ay, az * bzinv) + (bx, by, 1)`. -/
theorem gejAddZinvVar_iso (a : Gej) (b : Ge) (bzinv : Int) :
    let r := gejAddZinvVar a b bzinv
    let r' := (gejAddGeVar ⟨a.x, a.y, a.z * bzinv⟩ b).1
    r.x = r'.x ∧ r.y = r'.y ∧ r.z * bzinv = r'.z := by
  dsimp only [gejAddZinvVar, gejAddGeVar]
  refine ⟨rfl, rfl, by grind⟩

/-- **Equivalence with adding the scaled affine point `(b.x * bzinv², b.y * bzinv³)`.** -/
theorem gejAddZinvVar_eq_add_scaled (a : Gej) (b : Ge) (bzinv : Int) :
    gejAddZinvVar a b bzinv = (gejAddGeVar a ⟨b.x * bzinv ^ 2, b.y * bzinv ^ 3⟩).1 := by
  unfold gejAddZinvVar gejAddGeVar
  dsimp only
  congr 1 <;> grind

/-! ### 5. GLV Endomorphism `φ(X, Y, Z) = (β·X, Y, Z)` -/

/-- GLV endomorphism on Jacobian coordinates: `φ(X, Y, Z) = (β·X, Y, Z)`. -/
def glvEndo (beta : Int) (a : Gej) : Gej :=
  ⟨beta * a.x, a.y, a.z⟩

/-- Negation on Jacobian coordinates: `-(X, Y, Z) = (X, -Y, Z)`. -/
def gejNeg (a : Gej) : Gej :=
  ⟨a.x, -a.y, a.z⟩

/-- `φ` preserves the Jacobian curve equation `Y² ≡ X³ + b·Z⁶ (mod m)` whenever `β³ ≡ 1 (mod m)`. -/
theorem glvEndo_onCurveMod (b m beta : Int) (a : Gej)
    (hbeta : (beta ^ 3 - 1) % m = 0)
    (ha : a.OnCurveMod b m) :
    (glvEndo beta a).OnCurveMod b m := by
  unfold Gej.OnCurveMod glvEndo at *
  dsimp only
  have h1 : (a.y ^ 2 - ((beta * a.x) ^ 3 + b * a.z ^ 6)) =
      (a.y ^ 2 - (a.x ^ 3 + b * a.z ^ 6)) - (beta ^ 3 - 1) * a.x ^ 3 := by grind
  rw [h1]
  have ⟨k1, hk1⟩ := Int.dvd_of_emod_eq_zero ha
  have ⟨k2, hk2⟩ := Int.dvd_of_emod_eq_zero hbeta
  have hdvd : m ∣ (a.y ^ 2 - (a.x ^ 3 + b * a.z ^ 6)) - (beta ^ 3 - 1) * a.x ^ 3 :=
    ⟨k1 - k2 * a.x ^ 3, by rw [hk1, hk2]; grind⟩
  exact Int.emod_eq_zero_of_dvd hdvd

/-- `φ` commutes with negation: `φ(-a) = -φ(a)`. -/
theorem glvEndo_neg (beta : Int) (a : Gej) :
    glvEndo beta (gejNeg a) = gejNeg (glvEndo beta a) := rfl

/-- `φ` commutes with `gejDoubleScaled` modulo `m` whenever `β³ ≡ 1 (mod m)`. -/
theorem glvEndo_doubleScaled_mod (m beta : Int) (a : Gej)
    (hbeta : (beta ^ 3 - 1) % m = 0) :
    let lhs := glvEndo beta (gejDoubleScaled a)
    let rhs := gejDoubleScaled (glvEndo beta a)
    (lhs.x - rhs.x) % m = 0 ∧ (lhs.y - rhs.y) % m = 0 ∧ lhs.z = rhs.z := by
  dsimp only [glvEndo, gejDoubleScaled]
  have ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero hbeta
  refine ⟨?_, ?_, rfl⟩
  · apply Int.emod_eq_zero_of_dvd
    exact ⟨-k * (9 * beta * a.x ^ 4), by
      have : (beta * ((3 * a.x ^ 2) ^ 2 + 8 * (-a.x * a.y ^ 2)) -
              ((3 * (beta * a.x) ^ 2) ^ 2 + 8 * (-(beta * a.x) * a.y ^ 2))) =
             -(beta ^ 3 - 1) * (9 * beta * a.x ^ 4) := by grind
      rw [this, hk]; grind⟩
  · apply Int.emod_eq_zero_of_dvd
    have : -((3 * a.x ^ 2) * (((3 * a.x ^ 2) ^ 2 + 8 * (-a.x * a.y ^ 2)) + 4 * (-a.x * a.y ^ 2)) +
              8 * (a.y ^ 2) ^ 2) -
           (-((3 * (beta * a.x) ^ 2) * (((3 * (beta * a.x) ^ 2) ^ 2 + 8 * (-(beta * a.x) * a.y ^ 2)) +
              4 * (-(beta * a.x) * a.y ^ 2)) + 8 * (a.y ^ 2) ^ 2)) =
           (beta ^ 3 - 1) * (27 * (beta ^ 3 + 1) * a.x ^ 6 - 36 * a.x ^ 3 * a.y ^ 2) := by grind
    exact ⟨k * (27 * (beta ^ 3 + 1) * a.x ^ 6 - 36 * a.x ^ 3 * a.y ^ 2), by rw [this, hk]; grind⟩

/-- `φ` commutes with `gejAddVar` modulo `m` (up to Jacobian Z-scaling by `β`, since
    `(β²·X, β³·Y, β·Z) ≡ (X, Y, Z)` in Jacobian coordinates when `β³ ≡ 1 (mod m)`!). -/
theorem glvEndo_addVar_mod (m beta : Int) (a b : Gej)
    (hbeta : (beta ^ 3 - 1) % m = 0) :
    let lhs := glvEndo beta (gejAddVar a b).1
    let rhs := (gejAddVar (glvEndo beta a) (glvEndo beta b)).1
    (rhs.x - beta ^ 2 * lhs.x) % m = 0 ∧
    (rhs.y - beta ^ 3 * lhs.y) % m = 0 ∧
    rhs.z = beta * lhs.z := by
  dsimp only [glvEndo, gejAddVar]
  have ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero hbeta
  refine ⟨?_, ?_, by grind⟩
  · apply Int.emod_eq_zero_of_dvd
    have hdiff :
      ((-(b.y * a.z ^ 2 * a.z) + a.y * b.z ^ 2 * b.z) ^ 2 +
          -(-(beta * a.x * b.z ^ 2) + beta * b.x * a.z ^ 2) ^ 2 *
            (-(beta * a.x * b.z ^ 2) + beta * b.x * a.z ^ 2) +
          beta * a.x * b.z ^ 2 * -(-(beta * a.x * b.z ^ 2) + beta * b.x * a.z ^ 2) ^ 2 +
          beta * a.x * b.z ^ 2 * -(-(beta * a.x * b.z ^ 2) + beta * b.x * a.z ^ 2) ^ 2) -
        beta ^ 2 *
          (beta *
            ((-(b.y * a.z ^ 2 * a.z) + a.y * b.z ^ 2 * b.z) ^ 2 +
              -(-(a.x * b.z ^ 2) + b.x * a.z ^ 2) ^ 2 * (-(a.x * b.z ^ 2) + b.x * a.z ^ 2) +
              a.x * b.z ^ 2 * -(-(a.x * b.z ^ 2) + b.x * a.z ^ 2) ^ 2 +
              a.x * b.z ^ 2 * -(-(a.x * b.z ^ 2) + b.x * a.z ^ 2) ^ 2)) =
      -(beta ^ 3 - 1) * (-(b.y * a.z ^ 2 * a.z) + a.y * b.z ^ 2 * b.z) ^ 2 := by grind
    exact ⟨-k * (-(b.y * a.z ^ 2 * a.z) + a.y * b.z ^ 2 * b.z) ^ 2, by rw [hdiff, hk]; grind⟩
  · apply Int.emod_eq_zero_of_dvd
    have hdiff :
      ((beta * a.x * b.z ^ 2 * -(-(beta * a.x * b.z ^ 2) + beta * b.x * a.z ^ 2) ^ 2 +
            ((-(b.y * a.z ^ 2 * a.z) + a.y * b.z ^ 2 * b.z) ^ 2 +
              -(-(beta * a.x * b.z ^ 2) + beta * b.x * a.z ^ 2) ^ 2 *
                (-(beta * a.x * b.z ^ 2) + beta * b.x * a.z ^ 2) +
              beta * a.x * b.z ^ 2 * -(-(beta * a.x * b.z ^ 2) + beta * b.x * a.z ^ 2) ^ 2 +
              beta * a.x * b.z ^ 2 * -(-(beta * a.x * b.z ^ 2) + beta * b.x * a.z ^ 2) ^ 2)) *
            (-(b.y * a.z ^ 2 * a.z) + a.y * b.z ^ 2 * b.z) +
          -(-(beta * a.x * b.z ^ 2) + beta * b.x * a.z ^ 2) ^ 2 *
            (-(beta * a.x * b.z ^ 2) + beta * b.x * a.z ^ 2) * (a.y * b.z ^ 2 * b.z)) -
        beta ^ 3 *
          ((a.x * b.z ^ 2 * -(-(a.x * b.z ^ 2) + b.x * a.z ^ 2) ^ 2 +
              ((-(b.y * a.z ^ 2 * a.z) + a.y * b.z ^ 2 * b.z) ^ 2 +
                -(-(a.x * b.z ^ 2) + b.x * a.z ^ 2) ^ 2 * (-(a.x * b.z ^ 2) + b.x * a.z ^ 2) +
                a.x * b.z ^ 2 * -(-(a.x * b.z ^ 2) + b.x * a.z ^ 2) ^ 2 +
                a.x * b.z ^ 2 * -(-(a.x * b.z ^ 2) + b.x * a.z ^ 2) ^ 2)) *
              (-(b.y * a.z ^ 2 * a.z) + a.y * b.z ^ 2 * b.z) +
            -(-(a.x * b.z ^ 2) + b.x * a.z ^ 2) ^ 2 * (-(a.x * b.z ^ 2) + b.x * a.z ^ 2) *
              (a.y * b.z ^ 2 * b.z)) =
      -(beta ^ 3 - 1) * (-(b.y * a.z ^ 2 * a.z) + a.y * b.z ^ 2 * b.z) ^ 3 := by grind
    exact ⟨-k * (-(b.y * a.z ^ 2 * a.z) + a.y * b.z ^ 2 * b.z) ^ 3, by rw [hdiff, hk]; grind⟩

/-! ### 6. Branchless Constant-Time `secp384k1_gej_add_ge` (Brier–Joye, `src/group_impl.h:780-893`)

In `src/group_impl.h:837-887`:
- `U1 = a.x`, `U2 = b.x * a.z^2`, `S1 = a.y`, `S2 = b.y * a.z^3`
- `T = U1 + U2`, `M = S1 + S2`, `R = T^2 - U1 * U2 = U1^2 + U1*U2 + U2^2`
- If `M ≠ 0` (`degenerate = false`): `Ralt = R`, `Malt = M`, `N = M^4`
- If `M = 0` (`degenerate = true`):  `Ralt = 2*S1`, `Malt = U1 - U2`, `N = 0`
- `Q = -T * Malt^2`
- `X3 = Ralt^2 + Q`
- `2 * Y3 = -(Ralt * (2 * X3 + Q) + N)`
- `Z3 = a.z * Malt`
-/

/-- Cleared-denominator (scaled by 2 in `Y3`, i.e., `(4*X3, 8*Y3, 2*Z3)` or
    directly `(X3, 2*Y3, Z3)`) model of the normal branch (`M = S1 + S2 ≠ 0`)
    of `secp384k1_gej_add_ge`. -/
def gejAddGeNormalScaled (a : Gej) (b : Ge) : Gej :=
  let zz := a.z ^ 2
  let u1 := a.x
  let u2 := b.x * zz
  let s1 := a.y
  let s2 := b.y * zz * a.z
  let t := u1 + u2
  let m := s1 + s2
  let rr := t ^ 2 - u1 * u2
  let q := -t * m ^ 2
  let x3 := rr ^ 2 + q
  let y3_2 := -(rr * (2 * x3 + q) + m ^ 4)
  let z3 := a.z * m
  -- Scale `(x3, y3_2 / 2, z3)` by `2` in Z -> `(4*x3, 4*y3_2, 2*z3)`
  ⟨4 * x3, 4 * y3_2, 2 * z3⟩

/-- Cleared-denominator model of the degenerate branch (`M = S1 + S2 = 0`)
    of `secp384k1_gej_add_ge`. -/
def gejAddGeDegenerateScaled (a : Gej) (b : Ge) : Gej :=
  let zz := a.z ^ 2
  let u1 := a.x
  let u2 := b.x * zz
  let s1 := a.y
  let t := u1 + u2
  let rr_alt := 2 * s1
  let m_alt := u1 - u2
  let q := -t * m_alt ^ 2
  let x3 := rr_alt ^ 2 + q
  let y3_2 := -(rr_alt * (2 * x3 + q))
  let z3 := a.z * m_alt
  ⟨4 * x3, 4 * y3_2, 2 * z3⟩

/-- **Curve preservation for `secp384k1_gej_add_ge` (normal branch `S1 + S2 ≠ 0`)**.
    Exact polynomial identity over `ℤ`! -/
theorem gejAddGeNormalScaled_onCurve (b_coeff : Int) (a : Gej) (b : Ge)
    (ha : a.OnCurve b_coeff) (hb : b.OnCurve b_coeff) :
    (gejAddGeNormalScaled a b).OnCurve b_coeff := by
  unfold Gej.OnCurve Ge.OnCurve gejAddGeNormalScaled at *
  dsimp only
  have hs2 : (b.y * a.z ^ 2 * a.z) ^ 2 = (b.x * a.z ^ 2) ^ 3 + b_coeff * a.z ^ 6 := by grind
  grind

/-- **Doubling equivalence for `secp384k1_gej_add_ge` (normal branch)**:
    When `a` and `b` represent the same point (`U1 = U2` and `S1 = S2`),
    `gejAddGeNormalScaled a b` equals `gejDoubleScaled a` up to Jacobian Z-scaling by `2`
    (i.e. `r_normal.x = 4 * r_dbl.x`, `r_normal.y = 8 * r_dbl.y`, `r_normal.z = 2 * r_dbl.z`?
    Actually `M = 2*S1 = 2*a.y`, `R = 3*a.x^2`, so `gejAddGeNormalScaled = (4*x3_dbl_scaled, 8*y3_dbl_scaled, 2*z3_dbl_scaled)`!). -/
theorem gejAddGeNormalScaled_eq_double (a : Gej) (b : Ge)
    (hx : b.x * a.z ^ 2 = a.x) (hy : b.y * a.z ^ 2 * a.z = a.y) :
    let r := gejAddGeNormalScaled a b
    let d := gejDoubleScaled a
    r.x = 4 * d.x ∧ r.y = 8 * d.y ∧ r.z = 2 * d.z := by
  dsimp only [gejAddGeNormalScaled, gejDoubleScaled]
  rw [hx, hy]
  refine ⟨by grind, by grind, by grind⟩

/-- **Addition equivalence for `secp384k1_gej_add_ge` (normal branch)**:
    Whenever `a` and `b` lie on `y² = x³ + b_coeff`, the Brier–Joye slope `R / M`
    equals the chord slope `(S1 - S2) / (U1 - U2)` because
    `R * (U1 - U2) = U1³ - U2³ = S1² - S2² = M * (S1 - S2)`. -/
theorem gejAddGeNormal_slope_equiv (b_coeff : Int) (a : Gej) (b : Ge)
    (ha : a.OnCurve b_coeff) (hb : b.OnCurve b_coeff) :
    let u1 := a.x
    let u2 := b.x * a.z ^ 2
    let s1 := a.y
    let s2 := b.y * a.z ^ 2 * a.z
    let rr := (u1 + u2) ^ 2 - u1 * u2
    let m := s1 + s2
    rr * (u1 - u2) = m * (s1 - s2) := by
  unfold Gej.OnCurve Ge.OnCurve at *
  dsimp only
  have hs2 : (b.y * a.z ^ 2 * a.z) ^ 2 = (b.x * a.z ^ 2) ^ 3 + b_coeff * a.z ^ 6 := by grind
  grind

/-- **Degenerate branch (`S1 + S2 = 0`) equivalence with `gejAddGeVar`**:
    When `S1 + S2 = 0` (`s2 = -s1`), `gejAddGeDegenerateScaled a b` equals
    `(gejAddGeVar a b).1` up to Jacobian Z-scaling by `-2` (`(4*X, -8*Y, -2*Z)`),
    and in particular preserves the curve equation! -/
theorem gejAddGeDegenerateScaled_eq_addGeVar (a : Gej) (b : Ge)
    (hdeg : a.y + b.y * a.z ^ 2 * a.z = 0) :
    let r := gejAddGeDegenerateScaled a b
    let v := (gejAddGeVar a b).1
    r.x = 4 * v.x ∧ r.y = -8 * v.y ∧ r.z = -2 * v.z := by
  dsimp only [gejAddGeDegenerateScaled, gejAddGeVar]
  refine ⟨by grind, by grind, by grind⟩

/-- **Curve preservation for `secp384k1_gej_add_ge` (degenerate branch `S1 + S2 = 0`)**. -/
theorem gejAddGeDegenerateScaled_onCurve (b_coeff : Int) (a : Gej) (b : Ge)
    (ha : a.OnCurve b_coeff) (hb : b.OnCurve b_coeff)
    (hdeg : a.y + b.y * a.z ^ 2 * a.z = 0) :
    (gejAddGeDegenerateScaled a b).OnCurve b_coeff := by
  have hv := gejAddGeVar_onCurve b_coeff a b ha hb
  have ⟨hx, hy, hz⟩ := gejAddGeDegenerateScaled_eq_addGeVar a b hdeg
  unfold Gej.OnCurve at *
  grind

/-- **Inverse case (`a = -b`) for `secp384k1_gej_add_ge`**:
    When `U1 = U2` and `S1 + S2 = 0`, `Malt = U1 - U2 = 0`, so `Z3 = 0`
    (which causes `r->infinity = secp384k1_fe_normalizes_to_zero(&r->z)` to set `infinity = 1`). -/
theorem gejAddGeDegenerateScaled_inv_z_zero (a : Gej) (b : Ge)
    (hx : b.x * a.z ^ 2 = a.x) :
    (gejAddGeDegenerateScaled a b).z = 0 := by
  dsimp only [gejAddGeDegenerateScaled]
  rw [hx]; grind

end Secp384k1.GroupFormulas
