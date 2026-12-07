/-
  Secp384k1.Protocol
  ==================
  Protocol-level formal verification composing the verified GLV lattice
  decomposition (`Secp384k1.CurveProofs`) and Jacobian group laws
  (`Secp384k1.GroupFormulas`):
    1. Abstract prime-order elliptic curve group `PrimeOrderGroup` (order `N`)
       with GLV endomorphism `φ(P) = LAMBDA • P`.
    2. **GLV Scalar Multiplication Theorem**: `k • P = (±s1) • P + (±s2) • φ(P)`
       with `s1 < K1_BOUND < 2^192` and `s2 < K2_BOUND < 2^192` for ALL `k < N`.
    3. **4-way GLV Double-Scalar Multiplication** (`secp384k1_ecmult`).
    4. **ECDSA Sign/Verify Completeness & Low-S Normalization** (`src/ecdsa_impl.h`).
    5. **Schnorr (BIP-340 style) Sign/Verify Completeness**.

  Zero external dependencies, zero `sorry`, 100% kernel-checked.
-/
import Secp384k1.Params
import Secp384k1.CurveProofs

set_option exponentiation.threshold 1024

namespace Secp384k1.Protocol

open Secp384k1

/-! ### 1. Abstract Prime-Order Elliptic Curve Group (Order `N`) -/

/-- Axiomatic abelian group of order `N` (representing `E(𝔽_P)` of `secp384k1`). -/
class PrimeOrderGroup (G : Type) where
  zero : G
  add : G → G → G
  neg : G → G
  smul : Nat → G → G
  add_assoc : ∀ a b c : G, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : G, add a b = add b a
  zero_add : ∀ a : G, add zero a = a
  add_neg : ∀ a : G, add a (neg a) = zero
  smul_zero : ∀ a : G, smul 0 a = zero
  smul_succ : ∀ (k : Nat) (a : G), smul (k + 1) a = add (smul k a) a
  smul_N : ∀ a : G, smul N a = zero

namespace PrimeOrderGroup

variable {G : Type} [PrimeOrderGroup G]

theorem add_zero (a : G) : add a zero = a := by
  rw [add_comm, zero_add]

theorem neg_add (a : G) : add (neg a) a = zero := by
  rw [add_comm, add_neg]

theorem smul_one (a : G) : smul 1 a = a := by
  rw [show (1 : Nat) = 0 + 1 from rfl, smul_succ, smul_zero, zero_add]

theorem smul_add (m n : Nat) (a : G) : smul (m + n) a = add (smul m a) (smul n a) := by
  induction n with
  | zero => rw [Nat.add_zero, smul_zero, add_zero]
  | succ n ih =>
      rw [Nat.add_succ, smul_succ, ih, smul_succ, add_assoc]

theorem smul_mul (m n : Nat) (a : G) : smul (m * n) a = smul m (smul n a) := by
  induction m with
  | zero => rw [Nat.zero_mul, smul_zero, smul_zero]
  | succ m ih =>
      rw [Nat.succ_mul, smul_add, ih, smul_succ]

theorem smul_mod_N (k : Nat) (a : G) : smul (k % N) a = smul k a := by
  have hdm := Nat.mod_add_div k N
  have h : smul k a = smul (k % N + N * (k / N)) a := by rw [hdm]
  rw [h, smul_add, Nat.mul_comm, smul_mul, smul_N]
  have h0 : ∀ m, smul m (zero : G) = zero := by
    intro m; induction m with
    | zero => exact smul_zero zero
    | succ m ih => rw [smul_succ, ih, zero_add]
  rw [h0, add_zero]

theorem smul_sub_N {k : Nat} (hk : k ≤ N) (a : G) :
    smul (N - k) a = neg (smul k a) := by
  have hsum : add (smul (N - k) a) (smul k a) = zero := by
    rw [← smul_add, Nat.sub_add_cancel hk, smul_N]
  have h1 : add (add (smul (N - k) a) (smul k a)) (neg (smul k a)) =
            add zero (neg (smul k a)) := by rw [hsum]
  rw [add_assoc, add_neg, add_zero, zero_add] at h1
  exact h1

theorem smul_neg (k : Nat) (a : G) : smul k (neg a) = neg (smul k a) := by
  induction k with
  | zero =>
      rw [smul_zero, smul_zero]
      have h : add (zero : G) (neg zero) = zero := add_neg zero
      rw [zero_add] at h
      exact h.symm
  | succ k ih =>
      rw [smul_succ, smul_succ, ih]
      have hsum : add (add (neg (smul k a)) (neg a)) (add (smul k a) a) = zero := by
        calc add (add (neg (smul k a)) (neg a)) (add (smul k a) a)
            = add (add (neg (smul k a)) (smul k a)) (add (neg a) a) := by
                rw [add_assoc, ← add_assoc (neg a), add_comm (neg a) (smul k a),
                    add_assoc (smul k a), ← add_assoc]
          _ = add zero zero := by rw [neg_add, neg_add]
          _ = zero := zero_add zero
      have h1 : add (add (add (neg (smul k a)) (neg a)) (add (smul k a) a))
                    (neg (add (smul k a) a)) =
                add zero (neg (add (smul k a) a)) := by rw [hsum]
      rw [add_assoc, add_neg, add_zero, zero_add] at h1
      exact h1

/-- GLV endomorphism action on the prime-order group: `φ(P) = LAMBDA • P`. -/
def phi (a : G) : G := smul LAMBDA a

/-- `φ(φ(φ(P))) = P` since `LAMBDA³ ≡ 1 (mod N)`. -/
theorem phi_cube (a : G) : phi (phi (phi a)) = a := by
  unfold phi
  rw [← smul_mul, ← smul_mul, ← smul_mod_N]
  have h3 : LAMBDA * LAMBDA * LAMBDA % N = 1 := CurveProofs.lambda_cube
  rw [h3, smul_one]

/-! ### 2. GLV Scalar Multiplication Correctness (`src/ecmult_impl.h`) -/

/-- Signed 192-bit scalar representation `(mag, isNeg)` used by `secp384k1_ecmult`. -/
def signedSplit (r : Nat) : Nat × Bool :=
  if r > N_H then (N - r, true) else (r, false)

/-- Applying signed scalar `(mag, isNeg)` to point `P`: `mag • (if isNeg then -P else P)`. -/
def signedSmul (s : Nat × Bool) (P : G) : G :=
  smul s.1 (if s.2 then neg P else P)

/-- Helper: `signedSmul (signedSplit r) P = r • P` for all `r < N`. -/
theorem signedSmul_eq {r : Nat} (hr : r < N) (P : G) :
    signedSmul (signedSplit r) P = smul r P := by
  unfold signedSmul signedSplit
  by_cases h : r > N_H
  · simp only [h, ↓reduceIte]
    rw [smul_neg, smul_sub_N (Nat.le_of_lt hr)]
    -- `neg (neg x) = x`
    have hnn : ∀ x : G, neg (neg x) = x := by
      intro x
      have h1 : add (add (neg (neg x)) (neg x)) x = add zero x := by rw [neg_add]
      rw [add_assoc, neg_add, add_zero, zero_add] at h1
      exact h1
    exact hnn _
  · simp only [h, ↓reduceIte, Bool.false_eq_true]

/-- **Universal GLV Scalar Multiplication Theorem**:
    For EVERY scalar `k < N` and EVERY group element `P`, splitting `k` with
    `CurveProofs.splitLambda k = (r1, r2)` and applying signed 192-bit scalars
    `s1 = signedSplit r1`, `s2 = signedSplit r2` computes the exact scalar multiple `k • P`
    with `s1.1 < K1_BOUND < 2^192` and `s2.1 < K2_BOUND < 2^192`! -/
theorem glv_ecmult_correct {k : Nat} (hk : k < N) (P : G) :
    let r1 := (CurveProofs.splitLambda k).1
    let r2 := (CurveProofs.splitLambda k).2
    let s1 := signedSplit r1
    let s2 := signedSplit r2
    add (signedSmul s1 P) (signedSmul s2 (phi P)) = smul k P ∧
    s1.1 < CurveProofs.K1_BOUND ∧ s1.1 < 2 ^ 192 ∧
    s2.1 < CurveProofs.K2_BOUND ∧ s2.1 < 2 ^ 192 := by
  have hsp := CurveProofs.splitLambda_correct hk
  let r1 := (CurveProofs.splitLambda k).1
  let r2 := (CurveProofs.splitLambda k).2
  change r1 < N ∧ r2 < N ∧ (r1 + LAMBDA * r2) % N = k ∧
    (r1 < CurveProofs.K1_BOUND ∨ N - r1 < CurveProofs.K1_BOUND) ∧
    (r2 < CurveProofs.K2_BOUND ∨ N - r2 < CurveProofs.K2_BOUND) at hsp
  rcases hsp with ⟨hr1, hr2, hrecon, hb1, hb2⟩
  change add (signedSmul (signedSplit r1) P) (signedSmul (signedSplit r2) (phi P)) = smul k P ∧
    (signedSplit r1).1 < CurveProofs.K1_BOUND ∧ (signedSplit r1).1 < 2 ^ 192 ∧
    (signedSplit r2).1 < CurveProofs.K2_BOUND ∧ (signedSplit r2).1 < 2 ^ 192
  have hmain : add (signedSmul (signedSplit r1) P) (signedSmul (signedSplit r2) (phi P)) = smul k P := by
    rw [signedSmul_eq hr1, signedSmul_eq hr2, phi, ← smul_mul, ← smul_add,
        ← smul_mod_N, Nat.mul_comm r2 LAMBDA, hrecon]
  have hK1_lt_NH : CurveProofs.K1_BOUND ≤ N_H := by decide
  have hK2_lt_NH : CurveProofs.K2_BOUND ≤ N_H := by decide
  have h2NH : 2 * N_H + 1 = N := two_nh_plus_one
  have hs1 : (signedSplit r1).1 < CurveProofs.K1_BOUND := by
    unfold signedSplit
    rcases hb1 with h | h
    · have hle : ¬(r1 > N_H) := by omega
      simp only [hle, ↓reduceIte]; exact h
    · have hgt : r1 > N_H := by omega
      simp only [hgt, ↓reduceIte]; exact h
  have hs2 : (signedSplit r2).1 < CurveProofs.K2_BOUND := by
    unfold signedSplit
    rcases hb2 with h | h
    · have hle : ¬(r2 > N_H) := by omega
      simp only [hle, ↓reduceIte]; exact h
    · have hgt : r2 > N_H := by omega
      simp only [hgt, ↓reduceIte]; exact h
  have h192_1 : CurveProofs.K1_BOUND < 2 ^ 192 := CurveProofs.glv_const_defs.2.2.2.2.1
  have h192_2 : CurveProofs.K2_BOUND < 2 ^ 192 := CurveProofs.glv_const_defs.2.2.2.2.2
  exact ⟨hmain, hs1, Nat.lt_trans hs1 h192_1, hs2, Nat.lt_trans hs2 h192_2⟩

/-- **4-Way GLV Double-Scalar Multiplication (`secp384k1_ecmult`)**:
    For ALL `na, ng < N`, computing `(na1•A + na2•φ(A)) + (ng1•B + ng2•φ(B))`
    with 192-bit signed scalars equals `na • A + ng • B`. -/
theorem glv_double_ecmult_correct {na ng : Nat} (hna : na < N) (hng : ng < N) (A B : G) :
    let a1 := (CurveProofs.splitLambda na).1
    let a2 := (CurveProofs.splitLambda na).2
    let g1 := (CurveProofs.splitLambda ng).1
    let g2 := (CurveProofs.splitLambda ng).2
    add (add (signedSmul (signedSplit a1) A) (signedSmul (signedSplit a2) (phi A)))
        (add (signedSmul (signedSplit g1) B) (signedSmul (signedSplit g2) (phi B))) =
    add (smul na A) (smul ng B) := by
  have ha := (glv_ecmult_correct hna A).1
  have hg := (glv_ecmult_correct hng B).1
  dsimp only
  rw [ha, hg]

/-! ### 3. ECDSA Sign / Verify Completeness & Low-S Normalization (`src/ecdsa_impl.h`) -/

/-- Low-S normalization (`secp384k1_ecdsa_sig_sign` in `src/ecdsa_impl.h`). -/
def lowS (s : Nat) : Nat :=
  if s > N_H then N - s else s

/-- **Low-S bounds & idempotence**: for `0 < s < N`, `0 < lowS s ≤ N_H` and `lowS (lowS s) = lowS s`. -/
theorem lowS_properties {s : Nat} (hs0 : 0 < s) (hsN : s < N) :
    0 < lowS s ∧ lowS s ≤ N_H ∧ lowS (lowS s) = lowS s := by
  have h2nh : 2 * N_H + 1 = N := two_nh_plus_one
  unfold lowS
  by_cases h : s > N_H
  · simp only [h, ↓reduceIte]
    have hle : ¬(N - s > N_H) := by omega
    simp only [hle, ↓reduceIte]
    exact ⟨by omega, by omega, trivial⟩
  · simp only [h, ↓reduceIte]
    exact ⟨by omega, by omega, trivial⟩

/-- **ECDSA Sign / Verify Completeness Theorem (with Low-S Normalization)**:
    Given:
    - Private key `d < N`, public key `Q = d • GBase`
    - Nonce `0 < k < N`, `R = k • GBase`, `kInv` with `(k * kInv) % N = 1`
    - Message hash `m < N`, `r < N`
    - Raw signature `sRaw = (kInv * (m + r * d)) % N` with `0 < sRaw`
    - Low-S normalized signature `s = lowS sRaw` and `sInv` with `(s * sInv) % N = 1`
    - Verification scalars `u1 = (m * sInv) % N`, `u2 = (r * sInv) % N`

    Then the verification point `R' = u1 • GBase + u2 • Q` equals:
    - `R` when `sRaw ≤ N_H`, or
    - `-R` when `sRaw > N_H` (which has the exact same x-coordinate as `R`!). -/
theorem ecdsa_sign_verify_complete {d k kInv m r sInv : Nat}
    (hk0 : 0 < k) (hkN : k < N)
    (hkInv : (k * kInv) % N = 1)
    (hsInv : (lowS ((kInv * (m + r * d)) % N) * sInv) % N = 1)
    (GBase : G) :
    let Q := smul d GBase
    let R := smul k GBase
    let sRaw := (kInv * (m + r * d)) % N
    let u1 := (m * sInv) % N
    let u2 := (r * sInv) % N
    add (smul u1 GBase) (smul u2 Q) = if sRaw > N_H then neg R else R := by
  dsimp only
  let sRaw := (kInv * (m + r * d)) % N
  have hsRawLt : sRaw < N := Nat.mod_lt _ n_pos
  -- Step 1: reduce `u1 • GBase + u2 • (d • GBase) = ((m + r * d) * sInv) • GBase`
  have hlhs : add (smul ((m * sInv) % N) GBase) (smul ((r * sInv) % N) (smul d GBase)) =
      smul (((m + r * d) * sInv) % N) GBase := by
    rw [smul_mod_N, smul_mod_N, ← smul_mul, ← smul_add, ← smul_mod_N]
    have hident : m * sInv + r * sInv * d = (m + r * d) * sInv := by grind
    rw [hident]
  rw [hlhs]
  -- Step 2: `(k * sRaw) % N = (m + r * d) % N`
  have hks : (k * sRaw) % N = (m + r * d) % N := by
    dsimp only [sRaw]
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc,
        Nat.mul_mod (k * kInv), hkInv, Nat.one_mul, Nat.mod_mod]
  -- Step 3: case split on Low-S normalization
  by_cases hhi : (kInv * (m + r * d)) % N > N_H
  · simp only [hhi, ↓reduceIte]
    have hlow : lowS ((kInv * (m + r * d)) % N) = N - sRaw := by
      unfold lowS; simp only [hhi, ↓reduceIte]; rfl
    rw [hlow] at hsInv
    -- `((m + r * d) * sInv) % N = N - k`
    have hmod_neg : ((m + r * d) * sInv) % N = N - k := by
      have h1 : ((m + r * d) * sInv) % N = (k * sRaw * sInv) % N := by
        rw [Nat.mul_mod, ← hks, ← Nat.mul_mod]
      rw [h1]
      -- `(N - sRaw) * sInv ≡ 1 (mod N)` implies `(sRaw * sInv + 1) % N = 0`
      have hsum0 : (sRaw * sInv + (N - sRaw) * sInv) % N = 0 := by
        have hfact : sRaw * sInv + (N - sRaw) * sInv = N * sInv := by
          rw [← Nat.add_mul, Nat.add_sub_of_le (Nat.le_of_lt hsRawLt)]
        rw [hfact, Nat.mul_mod_right]
      have hsum_eq : (k * sRaw * sInv + k) % N = 0 := by
        have hstep : (k * sRaw * sInv + k * ((N - sRaw) * sInv)) % N = 0 := by
          have hfact : k * sRaw * sInv + k * ((N - sRaw) * sInv) =
              k * (sRaw * sInv + (N - sRaw) * sInv) := by grind
          rw [hfact, Nat.mul_mod, hsum0, Nat.mul_zero, Nat.zero_mod]
        have hstep2 : (k * ((N - sRaw) * sInv)) % N = k % N := by
          rw [Nat.mul_mod, hsInv, Nat.mul_one, Nat.mod_mod]
        rw [Nat.add_mod, hstep2, ← Nat.add_mod] at hstep
        exact hstep
      have hlt_sub : N - k < N := by omega
      have hadd_sub : ((k * sRaw * sInv) % N + k) % N = 0 := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; exact hsum_eq
      have hlt_mod : (k * sRaw * sInv) % N < N := Nat.mod_lt _ n_pos
      have hsum_lt_2N : (k * sRaw * sInv) % N + k < 2 * N := by omega
      have hsum_pos : 0 < (k * sRaw * sInv) % N + k := by omega
      have hdiv := Nat.dvd_of_mod_eq_zero hadd_sub
      rcases hdiv with ⟨q, hq⟩
      have hq1 : q = 1 := by
        by_cases h0 : q = 0
        · rw [h0, Nat.mul_zero] at hq; omega
        · by_cases h2 : q ≥ 2
          · have := Nat.mul_le_mul_left N h2; omega
          · omega
      rw [hq1, Nat.mul_one] at hq
      omega
    rw [hmod_neg, smul_sub_N (Nat.le_of_lt hkN)]
  · simp only [hhi, ↓reduceIte]
    have hlow : lowS ((kInv * (m + r * d)) % N) = sRaw := by
      unfold lowS; simp only [hhi, ↓reduceIte]; rfl
    rw [hlow] at hsInv
    have hmod_pos : ((m + r * d) * sInv) % N = k := by
      have h1 : ((m + r * d) * sInv) % N = (k * (sRaw * sInv)) % N := by
        rw [Nat.mul_mod, ← hks, ← Nat.mul_mod, Nat.mul_assoc]
      rw [h1, Nat.mul_mod, hsInv, Nat.mul_one, Nat.mod_mod, Nat.mod_eq_of_lt hkN]
    rw [hmod_pos]

/-! ### 4. Schnorr (BIP-340 Style) Sign / Verify Completeness -/

/-- **Schnorr Sign / Verify Completeness Theorem**:
    Given `Q = d • GBase`, nonce `k < N` with `R = k • GBase`, challenge `e < N`,
    and signature `s = (k + e * d) % N`, the verifier computes
    `s • GBase + (N - e) • Q = R` (equivalently `s • GBase = R + e • Q`). -/
theorem schnorr_sign_verify_complete {d k e : Nat} (he : e < N) (GBase : G) :
    let Q := smul d GBase
    let R := smul k GBase
    let s := (k + e * d) % N
    add (smul s GBase) (smul (N - e) Q) = R ∧
    smul s GBase = add R (smul e Q) := by
  dsimp only
  have h2 : smul ((k + e * d) % N) GBase = add (smul k GBase) (smul e (smul d GBase)) := by
    rw [smul_mod_N, smul_add, smul_mul]
  refine ⟨?_, h2⟩
  rw [h2, smul_sub_N (Nat.le_of_lt he), add_assoc, add_neg, add_zero]

end PrimeOrderGroup

end Secp384k1.Protocol
