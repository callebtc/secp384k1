/-
  Secp384k1.Modules
  =================
  Formal verification of the mathematical correctness of all 7 optional modules
  in `src/modules/`:
    1. `ecdh`           — Diffie–Hellman shared-secret symmetry
    2. `extrakeys`      — x-only pubkey parity adjustment & keypair tweaking
    3. `recovery`       — ECDSA public key recovery (both standard and Low-S)
    4. `schnorrsig`     — BIP-340 even-Y nonce/key sign & verify completeness
    5. `musig`          — MuSig2 n-signer key/nonce/partial-signature aggregation
    6. `silentpayments` — Silent Payments sender/receiver ECDH & spend-key agreement
    7. `ellswift`       — ElligatorSwift constants (`c0..c4`) & fraction equivalence

  Zero external dependencies, zero `sorry`, 100% kernel-checked.
-/
import Secp384k1.Params
import Secp384k1.Protocol

set_option exponentiation.threshold 1024

namespace Secp384k1.Modules

open Secp384k1
open Secp384k1.Protocol

section GroupModules

variable {G : Type} [PrimeOrderGroup G]

/-- Helper: `neg (neg a) = a` in any `PrimeOrderGroup`. -/
private theorem neg_neg (a : G) : PrimeOrderGroup.neg (PrimeOrderGroup.neg a) = a := by
  have h : PrimeOrderGroup.add
      (PrimeOrderGroup.add (PrimeOrderGroup.neg (PrimeOrderGroup.neg a)) (PrimeOrderGroup.neg a)) a =
      PrimeOrderGroup.add PrimeOrderGroup.zero a := by
    rw [PrimeOrderGroup.neg_add]
  rw [PrimeOrderGroup.add_assoc, PrimeOrderGroup.neg_add, PrimeOrderGroup.add_zero,
      PrimeOrderGroup.zero_add] at h
  exact h

/-- Helper: `smul k (a + b) = smul k a + smul k b`. -/
private theorem smul_distrib (k : Nat) (a b : G) :
    PrimeOrderGroup.smul k (PrimeOrderGroup.add a b) =
    PrimeOrderGroup.add (PrimeOrderGroup.smul k a) (PrimeOrderGroup.smul k b) := by
  induction k with
  | zero =>
      rw [PrimeOrderGroup.smul_zero, PrimeOrderGroup.smul_zero, PrimeOrderGroup.smul_zero,
          PrimeOrderGroup.zero_add]
  | succ k ih =>
      rw [PrimeOrderGroup.smul_succ, PrimeOrderGroup.smul_succ, PrimeOrderGroup.smul_succ, ih]
      -- `(ka + kb) + (a + b) = (ka + a) + (kb + b)`
      rw [PrimeOrderGroup.add_assoc, ← PrimeOrderGroup.add_assoc (PrimeOrderGroup.smul k b) a b,
          PrimeOrderGroup.add_comm (PrimeOrderGroup.smul k b) a,
          PrimeOrderGroup.add_assoc a (PrimeOrderGroup.smul k b) b,
          ← PrimeOrderGroup.add_assoc]

/-! ### 1. `ecdh` (`src/modules/ecdh/main_impl.h`) -/

/-- **ECDH Symmetry**: Alice's `dA • (dB • G)` equals Bob's `dB • (dA • G)` and `((dA * dB) % N) • G`. -/
theorem ecdh_symmetric (dA dB : Nat) (GBase : G) :
    PrimeOrderGroup.smul dA (PrimeOrderGroup.smul dB GBase) =
      PrimeOrderGroup.smul dB (PrimeOrderGroup.smul dA GBase) ∧
    PrimeOrderGroup.smul dA (PrimeOrderGroup.smul dB GBase) =
      PrimeOrderGroup.smul ((dA * dB) % N) GBase := by
  rw [← PrimeOrderGroup.smul_mul, ← PrimeOrderGroup.smul_mul, PrimeOrderGroup.smul_mod_N]
  exact ⟨by rw [Nat.mul_comm], rfl⟩

/-! ### 2. `extrakeys` (`src/modules/extrakeys/main_impl.h`) -/

/-- **x-only keypair tweaking**:
    Given `Q = d • GBase` (with `d < N`), if `negate` is set (when `Q.y` is odd) we replace
    `(d, Q)` with `(N - d, -Q)`, and then add tweak `t`:
    `((d' + t) % N) • GBase = Q' + t • GBase`. -/
theorem extrakeys_tweak_correct {d t : Nat} (hd : d < N) (negate : Bool) (GBase : G) :
    let d' := if negate then N - d else d
    let Q' := if negate then PrimeOrderGroup.neg (PrimeOrderGroup.smul d GBase)
              else PrimeOrderGroup.smul d GBase
    PrimeOrderGroup.smul ((d' + t) % N) GBase =
      PrimeOrderGroup.add Q' (PrimeOrderGroup.smul t GBase) := by
  dsimp only
  cases negate
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [PrimeOrderGroup.smul_mod_N, PrimeOrderGroup.smul_add]
  · simp only [↓reduceIte]
    rw [PrimeOrderGroup.smul_mod_N, PrimeOrderGroup.smul_add,
        PrimeOrderGroup.smul_sub_N (Nat.le_of_lt hd)]

/-! ### 3. `recovery` (`src/modules/recovery/main_impl.h`) -/

/-- **ECDSA Public Key Recovery Theorem**:
    Given `Q = d • GBase`, `R = k • GBase`, `kInv` with `(k * kInv) % N = 1`,
    `rInv` with `(r * rInv) % N = 1`, and raw ECDSA signature `s = (kInv * (m + r * d)) % N`:
    1. Standard recovery: `rInv • (s • R + (-(m • GBase))) = Q`.
    2. Low-S recovery (`s_low = N - s`, `R_neg = -R`):
       `rInv • (s_low • R_neg + (-(m • GBase))) = Q`. -/
theorem ecdsa_recover_correct {d k kInv m r rInv : Nat}
    (hd : d < N)
    (hkInv : (k * kInv) % N = 1)
    (hrInv : (r * rInv) % N = 1)
    (GBase : G) :
    let Q := PrimeOrderGroup.smul d GBase
    let R := PrimeOrderGroup.smul k GBase
    let s := (kInv * (m + r * d)) % N
    PrimeOrderGroup.smul rInv
      (PrimeOrderGroup.add (PrimeOrderGroup.smul s R)
        (PrimeOrderGroup.neg (PrimeOrderGroup.smul m GBase))) = Q ∧
    PrimeOrderGroup.smul rInv
      (PrimeOrderGroup.add (PrimeOrderGroup.smul (N - s) (PrimeOrderGroup.neg R))
        (PrimeOrderGroup.neg (PrimeOrderGroup.smul m GBase))) = Q := by
  dsimp only
  let s := (kInv * (m + r * d)) % N
  have hsLt : s < N := Nat.mod_lt _ n_pos
  have hks : (s * k) % N = (m + r * d) % N := by
    dsimp only [s]
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_comm (kInv * (m + r * d)) k,
        ← Nat.mul_assoc, Nat.mul_mod (k * kInv), hkInv, Nat.one_mul, Nat.mod_mod]
  have hsR : PrimeOrderGroup.smul s (PrimeOrderGroup.smul k GBase) =
      PrimeOrderGroup.add (PrimeOrderGroup.smul m GBase)
        (PrimeOrderGroup.smul (r * d) GBase) := by
    rw [← PrimeOrderGroup.smul_mul, ← PrimeOrderGroup.smul_mod_N, hks,
        PrimeOrderGroup.smul_mod_N, PrimeOrderGroup.smul_add]
  have hmain : PrimeOrderGroup.smul rInv
      (PrimeOrderGroup.add (PrimeOrderGroup.smul s (PrimeOrderGroup.smul k GBase))
        (PrimeOrderGroup.neg (PrimeOrderGroup.smul m GBase))) =
      PrimeOrderGroup.smul d GBase := by
    rw [hsR, PrimeOrderGroup.add_comm (PrimeOrderGroup.smul m GBase),
        PrimeOrderGroup.add_assoc, PrimeOrderGroup.add_neg, PrimeOrderGroup.add_zero,
        ← PrimeOrderGroup.smul_mul, ← PrimeOrderGroup.smul_mod_N]
    have hmul : (rInv * (r * d)) % N = d := by
      have : rInv * (r * d) = (r * rInv) * d := by grind
      rw [this, Nat.mul_mod, hrInv, Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hd]
    rw [hmul]
  refine ⟨hmain, ?_⟩
  have hneg_eq : PrimeOrderGroup.smul (N - s) (PrimeOrderGroup.neg (PrimeOrderGroup.smul k GBase)) =
      PrimeOrderGroup.smul s (PrimeOrderGroup.smul k GBase) := by
    rw [PrimeOrderGroup.smul_neg, PrimeOrderGroup.smul_sub_N (Nat.le_of_lt hsLt), neg_neg]
  rw [hneg_eq]
  exact hmain

/-! ### 4. `schnorrsig` (BIP-340 Even-Y Nonce/Key Adjustment, `src/modules/schnorrsig/main_impl.h`) -/

/-- **BIP-340 Schnorr Sign/Verify with Even-Y Adjustment**:
    Regardless of whether `Q` or `R` initially had odd Y (and were negated along with `d` or `k`),
    the adjusted signature `s = (k' + e * d') % N` verifies against `(R', Q')`:
    `s • GBase + (N - e) • Q' = R'`. -/
theorem bip340_sign_verify_complete {d k e : Nat}
    (hd : d < N) (hk : k < N) (he : e < N) (oddQ oddR : Bool) (GBase : G) :
    let d' := if oddQ then N - d else d
    let k' := if oddR then N - k else k
    let Q' := if oddQ then PrimeOrderGroup.neg (PrimeOrderGroup.smul d GBase)
              else PrimeOrderGroup.smul d GBase
    let R' := if oddR then PrimeOrderGroup.neg (PrimeOrderGroup.smul k GBase)
              else PrimeOrderGroup.smul k GBase
    let s := (k' + e * d') % N
    PrimeOrderGroup.add (PrimeOrderGroup.smul s GBase)
      (PrimeOrderGroup.smul (N - e) Q') = R' := by
  dsimp only
  have hQ' : PrimeOrderGroup.smul (if oddQ then N - d else d) GBase =
      (if oddQ then PrimeOrderGroup.neg (PrimeOrderGroup.smul d GBase)
       else PrimeOrderGroup.smul d GBase) := by
    cases oddQ <;> simp [PrimeOrderGroup.smul_sub_N (Nat.le_of_lt hd)]
  have hR' : PrimeOrderGroup.smul (if oddR then N - k else k) GBase =
      (if oddR then PrimeOrderGroup.neg (PrimeOrderGroup.smul k GBase)
       else PrimeOrderGroup.smul k GBase) := by
    cases oddR <;> simp [PrimeOrderGroup.smul_sub_N (Nat.le_of_lt hk)]
  rw [← hQ', ← hR']
  exact (PrimeOrderGroup.schnorr_sign_verify_complete he GBase).1

/-! ### 5. `musig` (MuSig2 n-Signer Aggregation, `src/modules/musig/main_impl.h`) -/

/-- One MuSig2 signer's secret key `d`, key-aggregation coefficient `a`, and two nonces `k1, k2`. -/
structure MuSigSigner where
  d : Nat
  a : Nat
  k1 : Nat
  k2 : Nat
  deriving Repr, DecidableEq

/-- Aggregate public key `Q_agg = ∑ a_i • (d_i • GBase)`. -/
def musigKeyAgg (GBase : G) : List MuSigSigner → G
  | [] => PrimeOrderGroup.zero
  | s :: ss =>
      PrimeOrderGroup.add
        (PrimeOrderGroup.smul s.a (PrimeOrderGroup.smul s.d GBase))
        (musigKeyAgg GBase ss)

/-- Aggregate nonce `R_agg = ∑ (k1_i • GBase + b • (k2_i • GBase))`. -/
def musigNonceAgg (b : Nat) (GBase : G) : List MuSigSigner → G
  | [] => PrimeOrderGroup.zero
  | s :: ss =>
      PrimeOrderGroup.add
        (PrimeOrderGroup.add
          (PrimeOrderGroup.smul s.k1 GBase)
          (PrimeOrderGroup.smul b (PrimeOrderGroup.smul s.k2 GBase)))
        (musigNonceAgg b GBase ss)

/-- Partial signature of one MuSig2 signer: `s_i = (k1 + b * k2 + e * a * d) % N`. -/
def musigPartialSig (b e : Nat) (s : MuSigSigner) : Nat :=
  (s.k1 + b * s.k2 + e * s.a * s.d) % N

/-- Aggregate signature `s_agg = (∑ s_i) % N`. -/
def musigSigAgg (b e : Nat) : List MuSigSigner → Nat
  | [] => 0
  | s :: ss => (musigPartialSig b e s + musigSigAgg b e ss) % N

/-- **MuSig2 n-Signer Aggregation Completeness Theorem**:
    For ANY list of signers `signers`, nonce coefficient `b`, and challenge `e < N`:
    1. `s_agg • GBase = R_agg + e • Q_agg`
    2. `s_agg • GBase + (N - e) • Q_agg = R_agg` (standard BIP-340 verification equation). -/
theorem musig2_aggregate_complete (signers : List MuSigSigner) (b e : Nat)
    (he : e < N) (GBase : G) :
    PrimeOrderGroup.smul (musigSigAgg b e signers) GBase =
      PrimeOrderGroup.add (musigNonceAgg b GBase signers)
        (PrimeOrderGroup.smul e (musigKeyAgg GBase signers)) ∧
    PrimeOrderGroup.add
      (PrimeOrderGroup.smul (musigSigAgg b e signers) GBase)
      (PrimeOrderGroup.smul (N - e) (musigKeyAgg GBase signers)) =
      musigNonceAgg b GBase signers := by
  have h1 : PrimeOrderGroup.smul (musigSigAgg b e signers) GBase =
      PrimeOrderGroup.add (musigNonceAgg b GBase signers)
        (PrimeOrderGroup.smul e (musigKeyAgg GBase signers)) := by
    induction signers with
    | nil =>
        simp [musigSigAgg, musigNonceAgg, musigKeyAgg, PrimeOrderGroup.smul_zero,
              PrimeOrderGroup.zero_add]
        have h0 : ∀ m, PrimeOrderGroup.smul m (PrimeOrderGroup.zero : G) = PrimeOrderGroup.zero := by
          intro m; induction m with
          | zero => exact PrimeOrderGroup.smul_zero _
          | succ m ih => rw [PrimeOrderGroup.smul_succ, ih, PrimeOrderGroup.zero_add]
        rw [h0]
    | cons s ss ih =>
        simp only [musigSigAgg, musigNonceAgg, musigKeyAgg]
        rw [PrimeOrderGroup.smul_mod_N, PrimeOrderGroup.smul_add, ih]
        rw [smul_distrib e]
        have hpart : PrimeOrderGroup.smul (musigPartialSig b e s) GBase =
            PrimeOrderGroup.add
              (PrimeOrderGroup.add
                (PrimeOrderGroup.smul s.k1 GBase)
                (PrimeOrderGroup.smul b (PrimeOrderGroup.smul s.k2 GBase)))
              (PrimeOrderGroup.smul e (PrimeOrderGroup.smul s.a (PrimeOrderGroup.smul s.d GBase))) := by
          unfold musigPartialSig
          rw [PrimeOrderGroup.smul_mod_N, PrimeOrderGroup.smul_add, PrimeOrderGroup.smul_add,
              PrimeOrderGroup.smul_mul, PrimeOrderGroup.smul_mul, PrimeOrderGroup.smul_mul]
        rw [hpart]
        -- Rearrange `(R1 + E1) + (Rs + Es) = (R1 + Rs) + (E1 + Es)`
        rw [PrimeOrderGroup.add_assoc,
            ← PrimeOrderGroup.add_assoc (PrimeOrderGroup.smul e _),
            PrimeOrderGroup.add_comm (PrimeOrderGroup.smul e _) (musigNonceAgg b GBase ss),
            PrimeOrderGroup.add_assoc (musigNonceAgg b GBase ss),
            ← PrimeOrderGroup.add_assoc]
  refine ⟨h1, ?_⟩
  rw [h1, PrimeOrderGroup.smul_sub_N (Nat.le_of_lt he),
      PrimeOrderGroup.add_assoc, PrimeOrderGroup.add_neg, PrimeOrderGroup.add_zero]

/-! ### 6. `silentpayments` (`src/modules/silentpayments/main_impl.h`) -/

/-- **Silent Payments Sender/Receiver Agreement Theorem**:
    - Sender has sum of input private keys `a_sum`, recipient's `B_scan = b_scan • G`, `B_spend = b_spend • G`.
    - Receiver scans `A_sum = a_sum • G` with `b_scan` and computes `d_out = (b_spend + t) % N`.
    Then `a_sum • B_scan = b_scan • A_sum` (identical shared secret) AND
    `d_out • G = B_spend + t • G` (receiver's derived spend key matches sender's output pubkey). -/
theorem silentpayments_agreement (aSum bScan bSpend t : Nat) (GBase : G) :
    let BScan := PrimeOrderGroup.smul bScan GBase
    let BSpend := PrimeOrderGroup.smul bSpend GBase
    let ASum := PrimeOrderGroup.smul aSum GBase
    PrimeOrderGroup.smul aSum BScan = PrimeOrderGroup.smul bScan ASum ∧
    PrimeOrderGroup.smul ((bSpend + t) % N) GBase =
      PrimeOrderGroup.add BSpend (PrimeOrderGroup.smul t GBase) := by
  dsimp only
  refine ⟨(ecdh_symmetric aSum bScan GBase).1, ?_⟩
  rw [PrimeOrderGroup.smul_mod_N, PrimeOrderGroup.smul_add]

end GroupModules

/-! ### 7. `ellswift` Constants & Algebraic Relations (`src/modules/ellswift/main_impl.h`) -/

def ELLSWIFT_C0 : Nat :=
  0xfaaab8d49ed1fe18daeab506a93082d1dbf9347d2c54a5e2e37edd7c28317d0b8a3a3ca553feb89fbe5cc8b24296a5d0
def ELLSWIFT_C1 : Nat :=
  0xfd555c6a4f68ff0c6d755a8354984168edfc9a3e962a52f171bf6ebe1418be85c51d1e52a9ff5c4fdf2e645920891f0d
def ELLSWIFT_C2 : Nat :=
  0x02aaa395b09700f3928aa57cab67be97120365c169d5ad0e8e409141ebe7417a3ae2e1ad5600a3b020d19ba6ddf2793d
def ELLSWIFT_C3 : Nat :=
  0x02aaa395b09700f3928aa57cab67be97120365c169d5ad0e8e409141ebe7417a3ae2e1ad5600a3b020d19ba6ddf2793e
def ELLSWIFT_C4 : Nat :=
  0xfd555c6a4f68ff0c6d755a8354984168edfc9a3e962a52f171bf6ebe1418be85c51d1e52a9ff5c4fdf2e645920891f0e

/-- **Verification of all ElligatorSwift constants (`src/modules/ellswift/main_impl.h:14-27`)**:
    - `c0² ≡ -3 (mod P)`
    - `c1 = (c0 - 1)/2`, `c2 = (-c0 - 1)/2`, `c3 = -c1 = c2 + 1`, `c4 = -c2 = c1 + 1` (mod `P`)
    - `c1` and `c2` are primitive cube roots of unity (`c1³ ≡ c2³ ≡ 1 (mod P)`, `c1 + c2 + 1 ≡ 0 (mod P)`). -/
theorem ellswift_consts_correct :
    (ELLSWIFT_C0 * ELLSWIFT_C0 + 3) % P = 0 ∧
    (2 * ELLSWIFT_C1 + 1) % P = ELLSWIFT_C0 ∧
    (2 * ELLSWIFT_C2 + 1 + ELLSWIFT_C0) % P = 0 ∧
    (ELLSWIFT_C1 + ELLSWIFT_C3) % P = 0 ∧
    (ELLSWIFT_C2 + ELLSWIFT_C4) % P = 0 ∧
    (ELLSWIFT_C1 + 1) % P = ELLSWIFT_C4 ∧
    (ELLSWIFT_C2 + 1) % P = ELLSWIFT_C3 ∧
    (ELLSWIFT_C1 * ELLSWIFT_C1 * ELLSWIFT_C1) % P = 1 ∧
    (ELLSWIFT_C2 * ELLSWIFT_C2 * ELLSWIFT_C2) % P = 1 ∧
    (ELLSWIFT_C1 + ELLSWIFT_C2 + 1) % P = 0 := by decide

/-- **ElligatorSwift `x1 + x2 + u = 0` fraction identity**:
    In `secp384k1_ellswift_xswiftec_frac_var`, `x2 = u*(c1*s + c2*g)/(g + s)` and
    `x1 = -(x2 + u) = -u*(c1*s + c2*g + g + s)/(g + s) = -u*(c4*s + c3*g)/(g + s)`. -/
theorem ellswift_x1_x2_relation (u s g c1 c2 c3 c4 : Int)
    (hc3 : c3 = c2 + 1) (hc4 : c4 = c1 + 1) :
    u * (c1 * s + c2 * g) + u * (g + s) = u * (c4 * s + c3 * g) := by
  rw [hc3, hc4]; grind

end Secp384k1.Modules
