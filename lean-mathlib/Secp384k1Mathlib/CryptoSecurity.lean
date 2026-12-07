/-
  Secp384k1Mathlib.CryptoSecurity
  ===============================
  Cryptographic security & soundness reductions over `ZMod N` (`[Fact (Nat.Prime N)]`)
  and `secp384k1`'s concrete Mathlib `WeierstrassCurve.Affine.Point` `N`-torsion group:

    1. **BIP-340 Schnorr Special Soundness (Forking / Knowledge Extractor)**:
       Given two accepting transcripts `(R, e₁, s₁)` and `(R, e₂, s₂)` with `e₁ ≠ e₂`,
       extracts `d = (s₁ - s₂) * (e₁ - e₂)⁻¹` satisfying `d • G = P` (solving DL).
    2. **BIP-340 Schnorr SHVZK Simulator**:
       For any `(P, e, s)`, `R = s • G - e • P` is an accepting transcript without `d`.
    3. **ECDSA Nonce-Reuse Key & Nonce Extractor**:
       Given two valid signatures `(r, s₁)` on `m₁` and `(r, s₂)` on `m₂` sharing `R`
       (`r ≠ 0`, `s₁ ≠ s₂`), extracts BOTH `k = (m₁ - m₂) * (s₁ - s₂)⁻¹` (`k • G = R`)
       AND private key `d = (s₁ * k - m₁) * r⁻¹` (`d • G = P`).
    4. **MuSig2 n-Signer Aggregation Soundness**:
       Proves `s_agg • G = R_agg + e • P_agg` for arbitrary signer lists.
    5. **Concrete `Module (ZMod N) AffineNTorsion` instantiation** lifting all security
       theorems directly onto `secp384k1` (`y² = x³ + 10` over `ZMod P`).

  Zero `sorry`, zero `axiom`, zero `native_decide`.
-/
import Mathlib.Algebra.Module.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Secp384k1Mathlib.WeierstrassBridge

set_option linter.concreteInstances false

namespace Secp384k1Mathlib.CryptoSecurity

open Secp384k1

section PrimeOrderModule

variable {G : Type*} [AddCommGroup G] [Fact (Nat.Prime N)] [Module (ZMod N) G]

/-- **BIP-340 Schnorr Special Soundness (Forking / Knowledge Extractor)**:
    If `(R, e₁, s₁)` and `(R, e₂, s₂)` both satisfy the Schnorr verification equation
    `sᵢ • GBase = R + eᵢ • P` with `e₁ ≠ e₂` in `ZMod N`, then
    `d = (s₁ - s₂) * (e₁ - e₂)⁻¹` is the exact discrete logarithm `d • GBase = P`. -/
theorem schnorr_special_soundness {GBase P R : G} {e₁ e₂ s₁ s₂ : ZMod N}
    (hv₁ : s₁ • GBase = R + e₁ • P)
    (hv₂ : s₂ • GBase = R + e₂ • P)
    (hne : e₁ ≠ e₂) :
    ((s₁ - s₂) * (e₁ - e₂)⁻¹) • GBase = P := by
  have hsub : (s₁ - s₂) • GBase = (e₁ - e₂) • P := by
    rw [sub_smul, sub_smul, hv₁, hv₂]
    abel
  have hne0 : e₁ - e₂ ≠ 0 := sub_ne_zero.mpr hne
  calc ((s₁ - s₂) * (e₁ - e₂)⁻¹) • GBase
      = (e₁ - e₂)⁻¹ • ((s₁ - s₂) • GBase) := by rw [mul_comm, mul_smul]
    _ = (e₁ - e₂)⁻¹ • ((e₁ - e₂) • P) := by rw [hsub]
    _ = ((e₁ - e₂)⁻¹ * (e₁ - e₂)) • P := by rw [← mul_smul]
    _ = (1 : ZMod N) • P := by rw [inv_mul_cancel₀ hne0]
    _ = P := one_smul _ P

/-- **BIP-340 Schnorr SHVZK Simulator**:
    Without knowing the secret key `d`, given any public key `P`, challenge `e`,
    and response `s`, `R = s • GBase - e • P` satisfies `s • GBase = R + e • P`. -/
theorem schnorr_shvzk_simulator (GBase P : G) (e s : ZMod N) :
    let R := s • GBase - e • P
    s • GBase = R + e • P := by
  simp only [sub_add_cancel]

/-- **ECDSA Nonce-Reuse Key & Nonce Extractor**:
    If two valid ECDSA verification equations share the same nonce point `R`
    (`s₁ • R = m₁ • GBase + r • P` and `s₂ • R = m₂ • GBase + r • P`) with
    `r ≠ 0` and `s₁ ≠ s₂` in `ZMod N`, then:
    1. `k = (m₁ - m₂) * (s₁ - s₂)⁻¹` satisfies `k • GBase = R`, and
    2. `d = (s₁ * k - m₁) * r⁻¹` satisfies `d • GBase = P`! -/
theorem ecdsa_nonce_reuse_extract {GBase P R : G} {r m₁ m₂ s₁ s₂ : ZMod N}
    (hv₁ : s₁ • R = m₁ • GBase + r • P)
    (hv₂ : s₂ • R = m₂ • GBase + r • P)
    (hr : r ≠ 0) (hs : s₁ ≠ s₂) :
    let k := (m₁ - m₂) * (s₁ - s₂)⁻¹
    let d := (s₁ * k - m₁) * r⁻¹
    k • GBase = R ∧ d • GBase = P := by
  have hs0 : s₁ - s₂ ≠ 0 := sub_ne_zero.mpr hs
  have hsub : (s₁ - s₂) • R = (m₁ - m₂) • GBase := by
    rw [sub_smul, sub_smul, hv₁, hv₂]
    abel
  have hk : ((m₁ - m₂) * (s₁ - s₂)⁻¹) • GBase = R := by
    calc ((m₁ - m₂) * (s₁ - s₂)⁻¹) • GBase
        = (s₁ - s₂)⁻¹ • ((m₁ - m₂) • GBase) := by rw [mul_comm, mul_smul]
      _ = (s₁ - s₂)⁻¹ • ((s₁ - s₂) • R) := by rw [← hsub]
      _ = ((s₁ - s₂)⁻¹ * (s₁ - s₂)) • R := by rw [← mul_smul]
      _ = (1 : ZMod N) • R := by rw [inv_mul_cancel₀ hs0]
      _ = R := one_smul _ R
  refine ⟨hk, ?_⟩
  set k := (m₁ - m₂) * (s₁ - s₂)⁻¹
  have hrP : r • P = (s₁ * k - m₁) • GBase := by
    have h1 : s₁ • (k • GBase) = m₁ • GBase + r • P := by rw [hk]; exact hv₁
    rw [← mul_smul] at h1
    rw [sub_smul, h1]
    abel
  calc ((s₁ * k - m₁) * r⁻¹) • GBase
      = r⁻¹ • ((s₁ * k - m₁) • GBase) := by rw [mul_comm, mul_smul]
    _ = r⁻¹ • (r • P) := by rw [← hrP]
    _ = (r⁻¹ * r) • P := by rw [← mul_smul]
    _ = (1 : ZMod N) • P := by rw [inv_mul_cancel₀ hr]
    _ = P := one_smul _ P

/-- **MuSig2 n-Signer Aggregation Soundness**:
    For any list of signers `(aᵢ, dᵢ, kᵢ)` with `Pᵢ = dᵢ • GBase`, `Rᵢ = kᵢ • GBase`,
    aggregate key `P_agg = ∑ (aᵢ • Pᵢ)`, aggregate nonce `R_agg = ∑ Rᵢ`, and
    partial signatures `sᵢ = kᵢ + e * aᵢ * dᵢ`, the aggregate signature `s_agg = ∑ sᵢ`
    satisfies `s_agg • GBase = R_agg + e • P_agg`. -/
theorem musig2_aggregate_soundness (GBase : G) (e : ZMod N) :
    ∀ (signers : List (ZMod N × ZMod N × ZMod N)),
      let s_agg := (signers.map (fun t => t.2.2 + e * t.1 * t.2.1)).sum
      let R_agg := (signers.map (fun t => t.2.2 • GBase)).sum
      let P_agg := (signers.map (fun t => t.1 • (t.2.1 • GBase))).sum
      s_agg • GBase = R_agg + e • P_agg := by
  intro signers
  induction signers with
  | nil =>
      simp
  | cons t rest ih =>
      simp only [List.map_cons, List.sum_cons, add_smul, smul_add]
      rw [ih]
      have hterm : (e * t.1 * t.2.1) • GBase = e • (t.1 • (t.2.1 • GBase)) := by
        rw [mul_assoc, mul_smul, mul_smul]
      rw [hterm]
      abel

end PrimeOrderModule

/-! ### Concrete `Module (ZMod N)` Instance for `secp384k1`'s `AffineNTorsion` -/

/-- Any `AddCommGroup` of exponent `N` (`∀ x, N • x = 0`) is canonically a `Module (ZMod N)`. -/
@[instance_reducible]
noncomputable def moduleZModOfTorsion (G : Type*) [AddCommGroup G] [NeZero N]
    (hN : ∀ x : G, N • x = 0) : Module (ZMod N) G where
  smul a x := a.val • x
  one_smul x := by
    haveI : Fact (1 < N) := ⟨by decide⟩
    show (1 : ZMod N).val • x = x
    rw [ZMod.val_one N, one_nsmul]
  mul_smul a b x := by
    show (a * b).val • x = a.val • (b.val • x)
    rw [ZMod.val_mul, ← mul_nsmul']
    have hmod : a.val * b.val = (a.val * b.val) % N + N * ((a.val * b.val) / N) :=
      (Nat.mod_add_div _ _).symm
    conv_rhs => rw [hmod, add_nsmul, mul_comm N, mul_nsmul', hN, nsmul_zero, add_zero]
  smul_zero a := nsmul_zero a.val
  smul_add a x y := nsmul_add x y a.val
  add_smul a b x := by
    show (a + b).val • x = a.val • x + b.val • x
    rw [ZMod.val_add, ← add_nsmul]
    have hmod : a.val + b.val = (a.val + b.val) % N + N * ((a.val + b.val) / N) :=
      (Nat.mod_add_div _ _).symm
    conv_rhs => rw [hmod, add_nsmul, mul_comm N, mul_nsmul', hN, nsmul_zero, add_zero]
  zero_smul x := by
    show (0 : ZMod N).val • x = 0
    rw [ZMod.val_zero, zero_nsmul]

noncomputable instance [Fact (Nat.Prime P)] [Fact (Nat.Prime N)] :
    Module (ZMod N) AffineNTorsion :=
  moduleZModOfTorsion AffineNTorsion (fun x => Subtype.ext x.2)

/-- Concrete BIP-340 Schnorr Special Soundness on `secp384k1` (`WeierstrassCurve.Affine.Point`). -/
theorem secp384k1_schnorr_special_soundness [Fact (Nat.Prime P)] [Fact (Nat.Prime N)]
    {GBase P R : AffineNTorsion} {e₁ e₂ s₁ s₂ : ZMod N}
    (hv₁ : s₁ • GBase = R + e₁ • P)
    (hv₂ : s₂ • GBase = R + e₂ • P)
    (hne : e₁ ≠ e₂) :
    ((s₁ - s₂) * (e₁ - e₂)⁻¹) • GBase = P :=
  schnorr_special_soundness hv₁ hv₂ hne

/-- Concrete ECDSA Nonce-Reuse Key & Nonce Extractor on `secp384k1` (`WeierstrassCurve.Affine.Point`). -/
theorem secp384k1_ecdsa_nonce_reuse_extract [Fact (Nat.Prime P)] [Fact (Nat.Prime N)]
    {GBase P R : AffineNTorsion} {r m₁ m₂ s₁ s₂ : ZMod N}
    (hv₁ : s₁ • R = m₁ • GBase + r • P)
    (hv₂ : s₂ • R = m₂ • GBase + r • P)
    (hr : r ≠ 0) (hs : s₁ ≠ s₂) :
    let k := (m₁ - m₂) * (s₁ - s₂)⁻¹
    let d := (s₁ * k - m₁) * r⁻¹
    k • GBase = R ∧ d • GBase = P :=
  ecdsa_nonce_reuse_extract hv₁ hv₂ hr hs

end Secp384k1Mathlib.CryptoSecurity
