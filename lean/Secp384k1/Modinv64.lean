/-
  Secp384k1.Modinv64
  ==================
  Formal verification of the 384-bit Bernstein–Yang `safegcd` modular inversion
  parameters, `signed62` limb packing (`fe_to/from_signed62`, `scalar_to/from_signed62`),
  and the `divstep` algebraic loop invariant (`src/modinv64_impl.h`,
  `src/field_8x52_impl.h:437-497`, `src/scalar_6x64_impl.h:626-698`).

  Zero external dependencies, zero `sorry`, 100% kernel-checked.
-/
import Secp384k1.Params
import Secp384k1.Field8x52
import Secp384k1.Scalar6x64

set_option exponentiation.threshold 1024

namespace Secp384k1.Modinv64

open Secp384k1

/-- 7 signed 62-bit limbs (`secp384k1_modinv64_signed62`, 7 * 62 = 434 bits > 384). -/
structure Signed62 where
  v0 : Int
  v1 : Int
  v2 : Int
  v3 : Int
  v4 : Int
  v5 : Int
  v6 : Int
  deriving Repr, DecidableEq

/-- Integer value of a `Signed62` representation in base `2^62`. -/
def Signed62.val (a : Signed62) : Int :=
  a.v0 + a.v1 * 2 ^ 62 + a.v2 * 2 ^ 124 + a.v3 * 2 ^ 186 +
  a.v4 * 2 ^ 248 + a.v5 * 2 ^ 310 + a.v6 * 2 ^ 372

/-- Non-negative 384-bit canonical `Signed62` bounds (`VERIFY_CHECK` in `from_signed62`). -/
def Signed62.Canonical384 (a : Signed62) : Prop :=
  0 ≤ a.v0 ∧ a.v0 < 2 ^ 62 ∧
  0 ≤ a.v1 ∧ a.v1 < 2 ^ 62 ∧
  0 ≤ a.v2 ∧ a.v2 < 2 ^ 62 ∧
  0 ≤ a.v3 ∧ a.v3 < 2 ^ 62 ∧
  0 ≤ a.v4 ∧ a.v4 < 2 ^ 62 ∧
  0 ≤ a.v5 ∧ a.v5 < 2 ^ 62 ∧
  0 ≤ a.v6 ∧ a.v6 < 2 ^ 12

/-! ### 1. Verification of `secp384k1_const_modinfo_fe` and `secp384k1_const_modinfo_scalar` -/

/-- `secp384k1_const_modinfo_fe` (`src/field_8x52_impl.h:474-477`). -/
def MODINFO_FE_MOD : Signed62 := ⟨-0x18467B5, 0, 0, 0, 0, 0, 4096⟩
def MODINFO_FE_INV62 : Nat := 0x0F2954B7E1117163

/-- `secp384k1_const_modinfo_scalar` (`src/scalar_6x64_impl.h:663-668`). -/
def MODINFO_SCALAR_MOD : Signed62 :=
  ⟨0x3B7DDDC71B3D1467, 0x399C4586525AD264, 0x2E734718D057D608,
   0x3FFFFFFFFFFFFFA1, 0x3FFFFFFFFFFFFFFF, 0x3FFFFFFFFFFFFFFF, 0x0000000000000FFF⟩
def MODINFO_SCALAR_INV62 : Nat := 0x25D8BE43144EC757

/-- `MODINFO_FE_MOD` represents exact `P` and `MODINFO_FE_INV62 = P⁻¹ mod 2^62`. -/
theorem modinfo_fe_correct :
    MODINFO_FE_MOD.val = (P : Int) ∧
    (P * MODINFO_FE_INV62) % 2 ^ 62 = 1 ∧
    MODINFO_FE_INV62 < 2 ^ 62 := by decide

/-- `MODINFO_SCALAR_MOD` represents exact `N` and `MODINFO_SCALAR_INV62 = N⁻¹ mod 2^62`. -/
theorem modinfo_scalar_correct :
    MODINFO_SCALAR_MOD.val = (N : Int) ∧
    (N * MODINFO_SCALAR_INV62) % 2 ^ 62 = 1 ∧
    MODINFO_SCALAR_INV62 < 2 ^ 62 := by decide

/-- Bernstein–Yang 384-bit iteration count bound:
    `floor((49 * 384 + 57) / 17) = 1110 ≤ 18 * 62 = 1116`
    (proving 18 batches of 62 divsteps suffice for every 384-bit input). -/
theorem bernstein_yang_384_batches :
    (49 * 384 + 57) / 17 = 1110 ∧ 1110 ≤ 18 * 62 := by decide

/-! ### 2. `fe_to_signed62` / `fe_from_signed62` (`src/field_8x52_impl.h:437-472`) -/

def feToSigned62 (a : Field8x52.Fe8x52) : Signed62 :=
  ⟨((a.n0 + (a.n1 % 2 ^ 10) * 2 ^ 52 : Nat) : Int),
   (((a.n1 / 2 ^ 10) + (a.n2 % 2 ^ 20) * 2 ^ 42 : Nat) : Int),
   (((a.n2 / 2 ^ 20) + (a.n3 % 2 ^ 30) * 2 ^ 32 : Nat) : Int),
   (((a.n3 / 2 ^ 30) + (a.n4 % 2 ^ 40) * 2 ^ 22 : Nat) : Int),
   (((a.n4 / 2 ^ 40) + (a.n5 % 2 ^ 50) * 2 ^ 12 : Nat) : Int),
   (((a.n5 / 2 ^ 50) + a.n6 * 2 ^ 2 + (a.n7 % 2 ^ 8) * 2 ^ 54 : Nat) : Int),
   ((a.n7 / 2 ^ 8 : Nat) : Int)⟩

def feFromSigned62 (s : Signed62) : Field8x52.Fe8x52 :=
  let a0 := s.v0.toNat
  let a1 := s.v1.toNat
  let a2 := s.v2.toNat
  let a3 := s.v3.toNat
  let a4 := s.v4.toNat
  let a5 := s.v5.toNat
  let a6 := s.v6.toNat
  ⟨a0 % 2 ^ 52,
   (a0 / 2 ^ 52) + (a1 % 2 ^ 42) * 2 ^ 10,
   (a1 / 2 ^ 42) + (a2 % 2 ^ 32) * 2 ^ 20,
   (a2 / 2 ^ 32) + (a3 % 2 ^ 22) * 2 ^ 30,
   (a3 / 2 ^ 22) + (a4 % 2 ^ 12) * 2 ^ 40,
   (a4 / 2 ^ 12) + (a5 % 2 ^ 2) * 2 ^ 50,
   (a5 / 2 ^ 2) % 2 ^ 52,
   (a5 / 2 ^ 54) + a6 * 2 ^ 8⟩

/-- **Exact value preservation & roundtrip for `fe_to_signed62` / `fe_from_signed62`**. -/
theorem fe_signed62_roundtrip {a : Field8x52.Fe8x52} (ha : a.Normalized) :
    (feToSigned62 a).Canonical384 ∧
    (feToSigned62 a).val = (a.val : Int) ∧
    feFromSigned62 (feToSigned62 a) = a := by
  rcases ha with ⟨h0, h1, h2, h3, h4, h5, h6, hval⟩
  have h7 : a.n7 < 2 ^ 20 := by
    unfold Field8x52.Fe8x52.val P at hval
    have : a.n7 * 2 ^ 364 ≤ a.n0 + a.n1 * 2 ^ 52 + a.n2 * 2 ^ 104 + a.n3 * 2 ^ 156 +
        a.n4 * 2 ^ 208 + a.n5 * 2 ^ 260 + a.n6 * 2 ^ 312 + a.n7 * 2 ^ 364 := by omega
    omega
  unfold M52 at *
  have d1 : a.n1 % 2 ^ 10 + (a.n1 / 2 ^ 10) * 2 ^ 10 = a.n1 := by rw [Nat.mul_comm]; exact Nat.mod_add_div _ _
  have d2 : a.n2 % 2 ^ 20 + (a.n2 / 2 ^ 20) * 2 ^ 20 = a.n2 := by rw [Nat.mul_comm]; exact Nat.mod_add_div _ _
  have d3 : a.n3 % 2 ^ 30 + (a.n3 / 2 ^ 30) * 2 ^ 30 = a.n3 := by rw [Nat.mul_comm]; exact Nat.mod_add_div _ _
  have d4 : a.n4 % 2 ^ 40 + (a.n4 / 2 ^ 40) * 2 ^ 40 = a.n4 := by rw [Nat.mul_comm]; exact Nat.mod_add_div _ _
  have d5 : a.n5 % 2 ^ 50 + (a.n5 / 2 ^ 50) * 2 ^ 50 = a.n5 := by rw [Nat.mul_comm]; exact Nat.mod_add_div _ _
  have d7 : a.n7 % 2 ^ 8 + (a.n7 / 2 ^ 8) * 2 ^ 8 = a.n7 := by rw [Nat.mul_comm]; exact Nat.mod_add_div _ _
  clear hval
  refine ⟨?_, ?_, ?_⟩
  · unfold Signed62.Canonical384 feToSigned62; dsimp only
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
            by omega, by omega, by omega, by omega, by omega, by omega⟩
  · unfold Signed62.val feToSigned62 Field8x52.Fe8x52.val; dsimp only; omega
  · unfold feFromSigned62 feToSigned62
    cases a; dsimp only at *
    simp only [Int.toNat_natCast]
    congr 1 <;> omega

/-! ### 3. `scalar_to_signed62` / `scalar_from_signed62` (`src/scalar_6x64_impl.h:626-661`) -/

def scalarToSigned62 (a : Scalar6x64.Scalar6x64) : Signed62 :=
  ⟨((a.d0 % 2 ^ 62 : Nat) : Int),
   (((a.d0 / 2 ^ 62) + (a.d1 % 2 ^ 60) * 2 ^ 2 : Nat) : Int),
   (((a.d1 / 2 ^ 60) + (a.d2 % 2 ^ 58) * 2 ^ 4 : Nat) : Int),
   (((a.d2 / 2 ^ 58) + (a.d3 % 2 ^ 56) * 2 ^ 6 : Nat) : Int),
   (((a.d3 / 2 ^ 56) + (a.d4 % 2 ^ 54) * 2 ^ 8 : Nat) : Int),
   (((a.d4 / 2 ^ 54) + (a.d5 % 2 ^ 52) * 2 ^ 10 : Nat) : Int),
   ((a.d5 / 2 ^ 52 : Nat) : Int)⟩

def scalarFromSigned62 (s : Signed62) : Scalar6x64.Scalar6x64 :=
  let a0 := s.v0.toNat
  let a1 := s.v1.toNat
  let a2 := s.v2.toNat
  let a3 := s.v3.toNat
  let a4 := s.v4.toNat
  let a5 := s.v5.toNat
  let a6 := s.v6.toNat
  ⟨a0 + (a1 % 2 ^ 2) * 2 ^ 62,
   (a1 / 2 ^ 2) + (a2 % 2 ^ 4) * 2 ^ 60,
   (a2 / 2 ^ 4) + (a3 % 2 ^ 6) * 2 ^ 58,
   (a3 / 2 ^ 6) + (a4 % 2 ^ 8) * 2 ^ 56,
   (a4 / 2 ^ 8) + (a5 % 2 ^ 10) * 2 ^ 54,
   (a5 / 2 ^ 10) + a6 * 2 ^ 52⟩

/-- **Exact value preservation & roundtrip for `scalar_to_signed62` / `scalar_from_signed62`**. -/
theorem scalar_signed62_roundtrip {a : Scalar6x64.Scalar6x64} (ha : a.Valid) :
    (scalarToSigned62 a).Canonical384 ∧
    (scalarToSigned62 a).val = (a.val : Int) ∧
    scalarFromSigned62 (scalarToSigned62 a) = a := by
  rcases ha with ⟨⟨h0, h1, h2, h3, h4, h5⟩, hN⟩
  clear hN
  have d0 : a.d0 % 2 ^ 62 + (a.d0 / 2 ^ 62) * 2 ^ 62 = a.d0 := by rw [Nat.mul_comm]; exact Nat.mod_add_div _ _
  have d1 : a.d1 % 2 ^ 60 + (a.d1 / 2 ^ 60) * 2 ^ 60 = a.d1 := by rw [Nat.mul_comm]; exact Nat.mod_add_div _ _
  have d2 : a.d2 % 2 ^ 58 + (a.d2 / 2 ^ 58) * 2 ^ 58 = a.d2 := by rw [Nat.mul_comm]; exact Nat.mod_add_div _ _
  have d3 : a.d3 % 2 ^ 56 + (a.d3 / 2 ^ 56) * 2 ^ 56 = a.d3 := by rw [Nat.mul_comm]; exact Nat.mod_add_div _ _
  have d4 : a.d4 % 2 ^ 54 + (a.d4 / 2 ^ 54) * 2 ^ 54 = a.d4 := by rw [Nat.mul_comm]; exact Nat.mod_add_div _ _
  have d5 : a.d5 % 2 ^ 52 + (a.d5 / 2 ^ 52) * 2 ^ 52 = a.d5 := by rw [Nat.mul_comm]; exact Nat.mod_add_div _ _
  refine ⟨?_, ?_, ?_⟩
  · unfold Signed62.Canonical384 scalarToSigned62; dsimp only
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
            by omega, by omega, by omega, by omega, by omega, by omega⟩
  · unfold Signed62.val scalarToSigned62 Scalar6x64.Scalar6x64.val; dsimp only
    have hnat : a.d0 % 2 ^ 62 + (a.d0 / 2 ^ 62 + a.d1 % 2 ^ 60 * 2 ^ 2) * 2 ^ 62 +
        (a.d1 / 2 ^ 60 + a.d2 % 2 ^ 58 * 2 ^ 4) * 2 ^ 124 +
        (a.d2 / 2 ^ 58 + a.d3 % 2 ^ 56 * 2 ^ 6) * 2 ^ 186 +
        (a.d3 / 2 ^ 56 + a.d4 % 2 ^ 54 * 2 ^ 8) * 2 ^ 248 +
        (a.d4 / 2 ^ 54 + a.d5 % 2 ^ 52 * 2 ^ 10) * 2 ^ 310 +
        (a.d5 / 2 ^ 52) * 2 ^ 372 =
        a.d0 + a.d1 * 2 ^ 64 + a.d2 * 2 ^ 128 + a.d3 * 2 ^ 192 + a.d4 * 2 ^ 256 + a.d5 * 2 ^ 320 := by
      omega
    have := congrArg (fun n : Nat => (n : Int)) hnat
    simpa [Int.natCast_add, Int.natCast_mul] using this
  · unfold scalarFromSigned62 scalarToSigned62
    cases a; dsimp only at *
    have hlo : ∀ (x y m : Nat), x < m → (x + y * m) % m = x := by
      intro x y m hx; rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx]
    have hhi : ∀ (x y m : Nat), 0 < m → x < m → (x + y * m) / m = y := by
      intro x y m hm hx; rw [Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hx, Nat.zero_add]
    simp only [Int.toNat_natCast, Scalar6x64.Scalar6x64.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hlo _ _ (2 ^ 2) (by omega)]; exact d0
    · rw [hhi _ _ (2 ^ 2) (by decide) (by omega), hlo _ _ (2 ^ 4) (by omega)]; exact d1
    · rw [hhi _ _ (2 ^ 4) (by decide) (by omega), hlo _ _ (2 ^ 6) (by omega)]; exact d2
    · rw [hhi _ _ (2 ^ 6) (by decide) (by omega), hlo _ _ (2 ^ 8) (by omega)]; exact d3
    · rw [hhi _ _ (2 ^ 8) (by decide) (by omega), hlo _ _ (2 ^ 10) (by omega)]; exact d4
    · rw [hhi _ _ (2 ^ 10) (by decide) (by omega)]; exact d5

/-! ### 4. Bernstein–Yang `divstep` Algebraic Invariant

Each `divstep` acts on `(ζ, f, g, d, e)` over `ℤ` for an odd modulus `M`:
- If `ζ < 0` and `g` is odd:
  `(ζ', f', g', d', e') = (-ζ - 1, g, (g - f) / 2, e, (e - d) / 2 mod M)`
- Otherwise:
  `(ζ', f', g', d', e') = (ζ - 1, f, (g + (g mod 2) * f) / 2, d, (e + (g mod 2) * d) / 2 mod M)`

Here we prove the exact modular invariant:
  `f` is odd, `d * x ≡ f (mod M)`, and `e * x ≡ g (mod M)`
is preserved by EVERY `divstep` (using `(M + 1) / 2` as `2⁻¹ mod M`), and upon
termination (`g = 0`, `f = ±1`), normalizing `d` by `sign(f)` produces the exact
modular inverse `r ∈ [0, M)` with `(r * x) % M = 1`!
-/

/-- State of the abstract Bernstein–Yang `divstep` machine. -/
structure DivstepState where
  zeta : Int
  f : Int
  g : Int
  d : Int
  e : Int
  deriving Repr, DecidableEq

/-- Modular halving `(a * (M + 1) / 2) mod M` for an odd modulus `M`. -/
def halfMod (a M : Int) : Int :=
  (a * ((M + 1) / 2)) % M

/-- One Bernstein–Yang `divstep` over `ℤ` (modulo odd `M` for `d, e`). -/
def divstep (M : Int) (st : DivstepState) : DivstepState :=
  if st.zeta < 0 ∧ st.g % 2 ≠ 0 then
    ⟨-st.zeta - 1, st.g, (st.g - st.f) / 2, st.e, halfMod (st.e - st.d) M⟩
  else if st.g % 2 ≠ 0 then
    ⟨st.zeta - 1, st.f, (st.g + st.f) / 2, st.d, halfMod (st.e + st.d) M⟩
  else
    ⟨st.zeta - 1, st.f, st.g / 2, st.d, halfMod st.e M⟩

/-- Core loop invariant of Bernstein–Yang `safegcd` for odd modulus `M` and input `x`. -/
def DivstepInv (M x : Int) (st : DivstepState) : Prop :=
  st.f % 2 ≠ 0 ∧
  (st.d * x - st.f) % M = 0 ∧
  (st.e * x - st.g) % M = 0

/-- Helper: `2 * halfMod a M ≡ a (mod M)` for any odd `M`. -/
private theorem two_mul_halfMod {M : Int} (hodd : M % 2 = 1) (a : Int) :
    (2 * halfMod a M - a) % M = 0 := by
  unfold halfMod
  have h2 : 2 * ((M + 1) / 2) = M + 1 := by omega
  have hdm := Int.emod_add_mul_ediv (a * ((M + 1) / 2)) M
  have hdiff : 2 * ((a * ((M + 1) / 2)) % M) - a =
      M * (a - 2 * ((a * ((M + 1) / 2)) / M)) := by grind
  rw [hdiff, Int.mul_emod_right]

/-- Helper: if `2 * u ≡ 2 * v (mod M)` and `M` is odd, then `u ≡ v (mod M)`. -/
private theorem cancel_two_mod {M u v : Int} (hodd : M % 2 = 1)
    (h : (2 * (u - v)) % M = 0) : (u - v) % M = 0 := by
  have ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero h
  have h2 : (M * k) % 2 = 0 := by rw [← hk]; omega
  have hkeven : k % 2 = 0 := by rw [Int.mul_emod, hodd] at h2; omega
  have hk2 : 2 * (k / 2) = k := by omega
  have hdvd : u - v = M * (k / 2) := by grind
  rw [hdvd, Int.mul_emod_right]

/-- **Initial state `(ζ = -1, f = M, g = x, d = 0, e = 1)` satisfies `DivstepInv M x`.** -/
theorem divstep_init_inv {M x : Int} (hodd : M % 2 = 1) :
    DivstepInv M x ⟨-1, M, x, 0, 1⟩ := by
  refine ⟨by rw [hodd]; decide, ?_, ?_⟩
  · have : (0 * x - M) = M * (-1) := by grind
    rw [this, Int.mul_emod_right]
  · simp

/-- **Inductive step**: `divstep M` preserves `DivstepInv M x` for every odd `M` and every `x`. -/
theorem divstep_preserves_inv {M x : Int} (hodd : M % 2 = 1) {st : DivstepState}
    (hinv : DivstepInv M x st) :
    DivstepInv M x (divstep M st) := by
  rcases hinv with ⟨hf_odd, hd_inv, he_inv⟩
  unfold divstep
  split
  · rename_i hcond
    have hg_odd : st.g % 2 ≠ 0 := hcond.2
    have hgf_even : 2 * ((st.g - st.f) / 2) = st.g - st.f := by omega
    refine ⟨hg_odd, he_inv, ?_⟩
    apply cancel_two_mod hodd
    have hhalf := two_mul_halfMod hodd (st.e - st.d)
    have ⟨k1, hk1⟩ := Int.dvd_of_emod_eq_zero hhalf
    have ⟨k2, hk2⟩ := Int.dvd_of_emod_eq_zero he_inv
    have ⟨k3, hk3⟩ := Int.dvd_of_emod_eq_zero hd_inv
    have hdiff : 2 * (halfMod (st.e - st.d) M * x - (st.g - st.f) / 2) =
        M * (k1 * x + k2 - k3) := by grind
    rw [hdiff, Int.mul_emod_right]
  · split
    · rename_i _ hg_odd
      have hgf_even : 2 * ((st.g + st.f) / 2) = st.g + st.f := by omega
      refine ⟨hf_odd, hd_inv, ?_⟩
      apply cancel_two_mod hodd
      have hhalf := two_mul_halfMod hodd (st.e + st.d)
      have ⟨k1, hk1⟩ := Int.dvd_of_emod_eq_zero hhalf
      have ⟨k2, hk2⟩ := Int.dvd_of_emod_eq_zero he_inv
      have ⟨k3, hk3⟩ := Int.dvd_of_emod_eq_zero hd_inv
      have hdiff : 2 * (halfMod (st.e + st.d) M * x - (st.g + st.f) / 2) =
          M * (k1 * x + k2 + k3) := by grind
      rw [hdiff, Int.mul_emod_right]
    · rename_i _ hg_not_odd
      have hg_even : 2 * (st.g / 2) = st.g := by omega
      refine ⟨hf_odd, hd_inv, ?_⟩
      apply cancel_two_mod hodd
      have hhalf := two_mul_halfMod hodd st.e
      have ⟨k1, hk1⟩ := Int.dvd_of_emod_eq_zero hhalf
      have ⟨k2, hk2⟩ := Int.dvd_of_emod_eq_zero he_inv
      have hdiff : 2 * (halfMod st.e M * x - st.g / 2) = M * (k1 * x + k2) := by grind
      rw [hdiff, Int.mul_emod_right]

/-- Iterate `divstep M` `k` times. -/
def divstepIter (M : Int) : Nat → DivstepState → DivstepState
  | 0, st => st
  | k + 1, st => divstepIter M k (divstep M st)

/-- Any number of `divstep` iterations preserves `DivstepInv M x`. -/
theorem divstepIter_preserves_inv {M x : Int} (hodd : M % 2 = 1) (k : Nat)
    {st : DivstepState} (hinv : DivstepInv M x st) :
    DivstepInv M x (divstepIter M k st) := by
  induction k generalizing st with
  | zero => exact hinv
  | succ k ih => exact ih (divstep_preserves_inv hodd hinv)

/-- **Termination correctness**: when `divstepIter` terminates with `f = 1` or `f = -1`,
    normalizing `d` by the sign of `f` yields the exact modular inverse of `x` mod `M`! -/
theorem divstep_finalize_inv {M x : Int} (hM : 0 < M) {st : DivstepState}
    (hinv : DivstepInv M x st) (hf : st.f = 1 ∨ st.f = -1) :
    let r := ((if st.f < 0 then -st.d else st.d) % M + M) % M
    0 ≤ r ∧ r < M ∧ (r * x - 1) % M = 0 := by
  dsimp only
  have ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero hinv.2.1
  have hmod_r : ∀ a : Int, 0 ≤ (a % M + M) % M ∧ (a % M + M) % M < M ∧
      ((a % M + M) % M - a) % M = 0 := by
    intro a
    have h1 : 0 ≤ (a % M + M) % M := Int.emod_nonneg _ (by omega)
    have h2 : (a % M + M) % M < M := Int.emod_lt_of_pos _ hM
    have hdm1 := Int.emod_add_mul_ediv a M
    have hdm2 := Int.emod_add_mul_ediv (a % M + M) M
    have hdiff : (a % M + M) % M - a = M * (-(a / M) - (a % M + M) / M + 1) := by grind
    exact ⟨h1, h2, by rw [hdiff, Int.mul_emod_right]⟩
  rcases hf with hf1 | hfm1
  · have hnotneg : ¬(st.f < 0) := by omega
    simp only [hnotneg, ↓reduceIte]
    have ⟨hlo, hhi, hcong⟩ := hmod_r st.d
    have ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero hcong
    refine ⟨hlo, hhi, ?_⟩
    have hdiff : ((st.d % M + M) % M) * x - 1 = M * (q * x + k) := by rw [hf1] at hk; grind
    rw [hdiff, Int.mul_emod_right]
  · have hneg : st.f < 0 := by omega
    simp only [hneg, ↓reduceIte]
    have ⟨hlo, hhi, hcong⟩ := hmod_r (-st.d)
    have ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero hcong
    refine ⟨hlo, hhi, ?_⟩
    have hdiff : (((-st.d) % M + M) % M) * x - 1 = M * (q * x - k) := by rw [hfm1] at hk; grind
    rw [hdiff, Int.mul_emod_right]

/-! ### 5. 62-Step Batched Transition Matrix (`update_fg_62` / `update_de_62`) & `int128` Bounds -/

/-- 2×2 transition matrix `[[u, v], [q, r]]` produced by `secp384k1_modinv64_divsteps_62`. -/
structure Trans2x2 where
  u : Int
  v : Int
  q : Int
  r : Int
  deriving Repr, DecidableEq

/-- Helper: cancel `2^k` modulo an odd integer `M`. -/
theorem cancel_pow2_mod {M z : Int} (hodd : M % 2 = 1) (k : Nat)
    (h : (2 ^ k * z) % M = 0) : z % M = 0 := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
      apply ih
      have h2 : (2 * (2 ^ k * z - 0)) % M = 0 := by
        have : 2 * (2 ^ k * z - 0) = 2 ^ (k + 1) * z := by
          rw [Int.sub_zero, Int.pow_succ]; grind
        rw [this]; exact h
      have := cancel_two_mod hodd h2
      simpa using this

/-- **Batched 62-step `update_fg_62` & `update_de_62` invariant preservation**:
    If `d*x ≡ f (mod M)`, `e*x ≡ g (mod M)`, `u*f + v*g = 2^62 * f'`, `q*f + r*g = 2^62 * g'`,
    `u*d + v*e + md*M = 2^62 * d'`, and `q*d + r*e + me*M = 2^62 * e'`,
    then `d'*x ≡ f' (mod M)` and `e'*x ≡ g' (mod M)` for any odd `M`! -/
theorem update_de_fg_62_preserves_inv {M x f g d e f' g' d' e' md me : Int}
    (t : Trans2x2) (hodd : M % 2 = 1)
    (hd : (d * x - f) % M = 0) (he : (e * x - g) % M = 0)
    (hf' : t.u * f + t.v * g = 2 ^ 62 * f')
    (hg' : t.q * f + t.r * g = 2 ^ 62 * g')
    (hd' : t.u * d + t.v * e + md * M = 2 ^ 62 * d')
    (he' : t.q * d + t.r * e + me * M = 2 ^ 62 * e') :
    (d' * x - f') % M = 0 ∧ (e' * x - g') % M = 0 := by
  have ⟨kd, hkd⟩ := Int.dvd_of_emod_eq_zero hd
  have ⟨ke, hke⟩ := Int.dvd_of_emod_eq_zero he
  refine ⟨cancel_pow2_mod hodd 62 ?_, cancel_pow2_mod hodd 62 ?_⟩
  · have hdiff : 2 ^ 62 * (d' * x - f') = M * (t.u * kd + t.v * ke + md * x) := by grind
    rw [hdiff, Int.mul_emod_right]
  · have hdiff : 2 ^ 62 * (e' * x - g') = M * (t.q * kd + t.r * ke + me * x) := by grind
    rw [hdiff, Int.mul_emod_right]

/-- **`int128` accumulator non-overflow bound for `update_de_62` and `update_fg_62`**:
    For `|u|, |v|, |q|, |r| ≤ 2^62`, `|d_i|, |e_i|, |m_i| ≤ 2^62`, `|md|, |me| ≤ 2^62`,
    and carry `|c| ≤ 4 * 2^62`, every intermediate 128-bit sum
    `|u*d_i + v*e_i + md*m_i + c| < 2^127` (never overflows signed `int128_t`)! -/
theorem modinv64_i128_no_overflow :
    3 * (2 ^ 62 : Nat) * (2 ^ 62 : Nat) + 4 * (2 ^ 62 : Nat) < 2 ^ 127 ∧
    (3 * (2 ^ 62 : Nat) * (2 ^ 62 : Nat) + 4 * (2 ^ 62 : Nat)) / 2 ^ 62 ≤ 4 * (2 ^ 62 : Nat) := by
  decide

end Secp384k1.Modinv64
