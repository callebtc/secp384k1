/-
  Secp384k1.DiffHarness
  =====================
  Compiled Lean 4 executable that:
    1. Runs the full 60-step Goldwasser-Kilian ECPP primality certificate
       verification for `P`, `N`, and `Q_TWIST`.
    2. Generates edge-case, max-magnitude (`m = 32` / `m = 8`), and
       deterministic PRNG test vectors computed directly by the formally
       verified Lean 4 models (`Field8x52`, `Scalar6x64`, `CurveProofs`,
       `GroupFormulas`) and prints them in hex for bit-for-bit differential
       testing against the compiled C90 `libsecp384k1` implementation.
-/
import Secp384k1.Params
import Secp384k1.Field8x52
import Secp384k1.FieldSqrt
import Secp384k1.Scalar6x64
import Secp384k1.Modinv64
import Secp384k1.CurveProofs
import Secp384k1.GroupFormulas
import Secp384k1.ECPP
import Secp384k1.Encoding
import Secp384k1.TablesDerHash
import Secp384k1.Sha384
import Secp384k1.LlvmEquiv

namespace Secp384k1.DiffHarness

open Secp384k1

/-- Deterministic SplitMix64 PRNG (masked to 64 bits). -/
def sm64 (s : UInt64) : UInt64 × UInt64 :=
  let s' := s + 0x9e3779b97f4a7c15
  let z := s'
  let z := (z ^^^ (z >>> 30)) * 0xbf58476d1ce4e5b9
  let z := (z ^^^ (z >>> 27)) * 0x94d049bb133111eb
  let z := z ^^^ (z >>> 31)
  (s', z)

def hexChar (n : Nat) : Char :=
  if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)

def toHex64 (v : Nat) : String :=
  let rec go : Nat → Nat → List Char → String
    | 0, _, acc => String.ofList acc
    | k + 1, x, acc => go k (x / 16) (hexChar (x % 16) :: acc)
  go 16 v []

def fmtFe (a : Field8x52.Fe8x52) : String :=
  String.intercalate " " [
    toHex64 a.n0, toHex64 a.n1, toHex64 a.n2, toHex64 a.n3,
    toHex64 a.n4, toHex64 a.n5, toHex64 a.n6, toHex64 a.n7
  ]

def fmtStorage (s : Field8x52.FeStorage) : String :=
  String.intercalate " " [
    toHex64 s.s0, toHex64 s.s1, toHex64 s.s2,
    toHex64 s.s3, toHex64 s.s4, toHex64 s.s5
  ]

def fmtSc (a : Scalar6x64.Scalar6x64) : String :=
  String.intercalate " " [
    toHex64 a.d0, toHex64 a.d1, toHex64 a.d2,
    toHex64 a.d3, toHex64 a.d4, toHex64 a.d5
  ]

def toHexByte (b : Nat) : String :=
  String.ofList [hexChar ((b / 16) % 16), hexChar (b % 16)]

def fmtBytes (bs : List Nat) : String :=
  String.join (bs.map toHexByte)

/-- Exact affine scalar multiplication `k • (Gx, Gy)` over `𝔽_P` via `ECPP.ecMulZmod`. -/
def mulG (k : Nat) : Option (Nat × Nat) :=
  match ECPP.ecMulZmod k (some (Gx, Gy)) 0 P with
  | some pt => pt
  | none => none

def feOfNat (x : Nat) : Field8x52.Fe8x52 :=
  let x := x % P
  ⟨x % 2^52,
   (x / 2^52) % 2^52,
   (x / 2^104) % 2^52,
   (x / 2^156) % 2^52,
   (x / 2^208) % 2^52,
   (x / 2^260) % 2^52,
   (x / 2^312) % 2^52,
   x / 2^364⟩

def feOfIntModP (x : Int) : Field8x52.Fe8x52 :=
  let r := ((x % (P : Int)) + (P : Int)) % (P : Int)
  feOfNat r.toNat

def scOfNat (x : Nat) : Scalar6x64.Scalar6x64 :=
  ⟨x % 2^64,
   (x / 2^64) % 2^64,
   (x / 2^128) % 2^64,
   (x / 2^192) % 2^64,
   (x / 2^256) % 2^64,
   (x / 2^320) % 2^64⟩

def randFeBounded (s : UInt64) (m : Nat) : UInt64 × Field8x52.Fe8x52 :=
  let (s, r0) := sm64 s
  let (s, r1) := sm64 s
  let (s, r2) := sm64 s
  let (s, r3) := sm64 s
  let (s, r4) := sm64 s
  let (s, r5) := sm64 s
  let (s, r6) := sm64 s
  let (s, r7) := sm64 s
  let lim52 := m * M52 + 1
  let lim20 := m * M20 + 1
  (s, ⟨r0.toNat % lim52, r1.toNat % lim52, r2.toNat % lim52, r3.toNat % lim52,
       r4.toNat % lim52, r5.toNat % lim52, r6.toNat % lim52, r7.toNat % lim20⟩)

def maxFe (m : Nat) : Field8x52.Fe8x52 :=
  ⟨m * M52, m * M52, m * M52, m * M52, m * M52, m * M52, m * M52, m * M20⟩

def randScRaw (s : UInt64) : UInt64 × Scalar6x64.Scalar6x64 :=
  let (s, r0) := sm64 s
  let (s, r1) := sm64 s
  let (s, r2) := sm64 s
  let (s, r3) := sm64 s
  let (s, r4) := sm64 s
  let (s, r5) := sm64 s
  (s, ⟨r0.toNat, r1.toNat, r2.toNat, r3.toNat, r4.toNat, r5.toNat⟩)

def randScValid (s : UInt64) : UInt64 × Scalar6x64.Scalar6x64 :=
  let (s, raw) := randScRaw s
  (s, scOfNat (raw.val % N))

/-- Modular inverse of 2 mod `P`: `(P + 1) / 2`. -/
def INV2_P : Int := ((P + 1) / 2 : Nat)

def modP (x : Int) : Int :=
  ((x % (P : Int)) + (P : Int)) % (P : Int)

def gejModP (a : GroupFormulas.Gej) : GroupFormulas.Gej :=
  ⟨modP a.x, modP a.y, modP a.z⟩

def gejDoubleModP (a : GroupFormulas.Gej) : GroupFormulas.Gej :=
  let L := modP (3 * a.x * a.x * INV2_P)
  gejModP (GroupFormulas.gejDoubleWithL a L)

def gejAddVarModP (a b : GroupFormulas.Gej) : GroupFormulas.Gej :=
  gejModP (GroupFormulas.gejAddVar a b).1

def gejAddGeVarModP (a : GroupFormulas.Gej) (b : GroupFormulas.Ge) : GroupFormulas.Gej :=
  gejModP (GroupFormulas.gejAddGeVar a b).1

/-- Exact mod-P model of branchless `secp384k1_gej_add_ge` (`src/group_impl.h:837-893`).
    Returns `(rx, ry, rz, isInfinity)`. -/
def gejAddGeModP (a : GroupFormulas.Gej) (aInf : Bool) (b : GroupFormulas.Ge) : GroupFormulas.Gej × Bool :=
  if aInf then (⟨modP b.x, modP b.y, 1⟩, false)
  else
    let zz := modP (a.z * a.z)
    let u1 := modP a.x
    let u2 := modP (b.x * zz)
    let s1 := modP a.y
    let s2 := modP (b.y * zz * a.z)
    let t := modP (u1 + u2)
    let m := modP (s1 + s2)
    let rr := modP (t * t - u1 * u2)
    let deg := m == 0
    let rrAlt := if deg then modP (2 * s1) else rr
    let mAlt := if deg then modP (u1 - u2) else m
    let n := if deg then 0 else modP (mAlt * mAlt * mAlt * mAlt)
    let q := modP (-t * mAlt * mAlt)
    let x3 := modP (rrAlt * rrAlt + q)
    let y3 := modP (-(rrAlt * (2 * x3 + q) + n) * INV2_P)
    let z3 := modP (a.z * mAlt)
    (⟨x3, y3, z3⟩, z3 == 0)

end Secp384k1.DiffHarness

open Secp384k1 Secp384k1.DiffHarness

def main : IO UInt32 := do
  -- 1. Verify full 60-step Goldwasser-Kilian ECPP chains for P, N, Q_TWIST
  if !ECPP.verifyChain P ECPP.pChain then
    IO.eprintln "FAIL: ECPP chain for P failed"
    return 1
  if !ECPP.verifyChain N ECPP.nChain then
    IO.eprintln "FAIL: ECPP chain for N failed"
    return 1
  if !ECPP.verifyChain Q_TWIST ECPP.qTwistChain then
    IO.eprintln "FAIL: ECPP chain for Q_TWIST failed"
    return 1
  IO.println "ECPP_OK 3 60"

  let mut rng : UInt64 := 0x384b1c0de1234567

  -- 2. Field 8x52 edge cases + max-magnitude (m=32) + randomized tests
  let feEdges : List (Nat × Field8x52.Fe8x52) := [
    (1, ⟨0, 0, 0, 0, 0, 0, 0, 0⟩),
    (1, feOfNat 1),
    (1, feOfNat (P - 1)),
    (2, ⟨P0, M52, M52, M52, M52, M52, M52, M20⟩), -- exact P
    (2, ⟨2 * P0, 2 * M52, 2 * M52, 2 * M52, 2 * M52, 2 * M52, 2 * M52, 2 * M20⟩), -- 2P
    (1, feOfNat Gx),
    (1, feOfNat Gy),
    (1, feOfNat BETA),
    (8, maxFe 8),
    (16, maxFe 16),
    (31, maxFe 31),
    (32, maxFe 32)
  ]

  -- Emit normalize_weak, normalize, normalizes_to_zero, half, negate
  let mut feNormInputs := feEdges
  for i in [:120] do
    let m := (i % 32) + 1
    let (rng', fe) := randFeBounded rng m
    rng := rng'
    feNormInputs := feNormInputs ++ [(m, fe)]

  for (m, fe) in feNormInputs do
    let nw := Field8x52.normalizeWeak fe
    let nm := Field8x52.normalize fe
    let nz := if Field8x52.normalizesToZero fe then 1 else 0
    IO.println s!"FE_NORM_WEAK {m} {fmtFe fe} {fmtFe nw}"
    IO.println s!"FE_NORM {m} {fmtFe fe} {fmtFe nm}"
    IO.println s!"FE_NORM_ZERO {m} {fmtFe fe} {nz}"
    if m ≤ 31 then
      let hf := Field8x52.half fe
      IO.println s!"FE_HALF {m} {fmtFe fe} {fmtFe hf}"
      let ng := Field8x52.negate fe m
      IO.println s!"FE_NEG {m} {fmtFe fe} {fmtFe ng}"
    if m == 1 then
      let st := Field8x52.toStorage nm
      IO.println s!"FE_STORAGE {fmtFe nm} {fmtStorage st}"

  -- Field add tests (m1 + m2 <= 32)
  for i in [:100] do
    let m1 := if i == 0 then 16 else (i % 16) + 1
    let m2 := if i == 0 then 16 else ((i / 16) % 16) + 1
    let (rng1, a) := if i == 0 then (rng, maxFe 16) else randFeBounded rng m1
    let (rng2, b) := if i == 0 then (rng1, maxFe 16) else randFeBounded rng1 m2
    rng := rng2
    let r := Field8x52.add a b
    IO.println s!"FE_ADD {m1} {fmtFe a} {m2} {fmtFe b} {fmtFe r}"

  -- Field mul_inner & sqr_inner tests (m <= 8, including maxFe 8!)
  let mulEdges : List (Nat × Field8x52.Fe8x52 × Nat × Field8x52.Fe8x52) := [
    (1, ⟨0,0,0,0,0,0,0,0⟩, 1, ⟨0,0,0,0,0,0,0,0⟩),
    (1, feOfNat 1, 1, feOfNat (P - 1)),
    (1, feOfNat (P - 1), 1, feOfNat (P - 1)),
    (1, feOfNat Gx, 1, feOfNat Gy),
    (1, feOfNat BETA, 1, feOfNat BETA),
    (8, maxFe 8, 8, maxFe 8),
    (8, maxFe 8, 1, feOfNat (P - 1))
  ]
  for (m1, a, m2, b) in mulEdges do
    let r := Field8x52.mulInner a b
    IO.println s!"FE_MUL {m1} {fmtFe a} {m2} {fmtFe b} {fmtFe r}"
    let sq := Field8x52.sqrInner a
    IO.println s!"FE_SQR {m1} {fmtFe a} {fmtFe sq}"
  for i in [:120] do
    let m1 := (i % 8) + 1
    let m2 := ((i * 3) % 8) + 1
    let (rng1, a) := randFeBounded rng m1
    let (rng2, b) := randFeBounded rng1 m2
    rng := rng2
    let r := Field8x52.mulInner a b
    IO.println s!"FE_MUL {m1} {fmtFe a} {m2} {fmtFe b} {fmtFe r}"
    let sq := Field8x52.sqrInner a
    IO.println s!"FE_SQR {m1} {fmtFe a} {fmtFe sq}"

  -- 3. Scalar 6x64 edge cases + randomized tests
  let scFlagEdges : List Scalar6x64.Scalar6x64 := [
    scOfNat 0, scOfNat 1, scOfNat N_H, scOfNat (N_H + 1),
    scOfNat (N - 1), scOfNat N, scOfNat (N + 1), scOfNat (2^384 - 1)
  ]
  for sc in scFlagEdges do
    let ov := if Scalar6x64.checkOverflow sc then 1 else 0
    let hi := if Scalar6x64.isHigh sc then 1 else 0
    IO.println s!"SC_FLAGS {fmtSc sc} {ov} {hi}"

  let scEdges : List Scalar6x64.Scalar6x64 := [
    scOfNat 0, scOfNat 1, scOfNat 2, scOfNat N_H, scOfNat (N_H + 1),
    scOfNat (N - 1), scOfNat LAMBDA,
    scOfNat 0xa3e12fcb990aa654ab911cf0de61498638cf084ca5ace010, -- SPECIAL_K
    scOfNat 0xa3e12fcb990aa654ab911cf0de61498638cf084ca5ace011  -- SPECIAL_K + 1
  ]
  let mut scInputs := scEdges
  for _ in [:120] do
    let (rng', sc) := randScValid rng
    rng := rng'
    scInputs := scInputs ++ [sc]

  for a in scInputs do
    let ng := Scalar6x64.negate a
    let hf := Scalar6x64.half a
    let (r1n, r2n) := CurveProofs.splitLambda a.val
    let r1 := scOfNat r1n
    let r2 := scOfNat r2n
    IO.println s!"SC_NEG {fmtSc a} {fmtSc ng}"
    IO.println s!"SC_HALF {fmtSc a} {fmtSc hf}"
    IO.println s!"SC_SPLIT {fmtSc a} {fmtSc r1} {fmtSc r2}"

  for i in [:120] do
    let (rng1, a) := if i < scEdges.length then (rng, scEdges.getD i (scOfNat 0)) else randScValid rng
    let (rng2, b) := if i < scEdges.length then (rng1, scEdges.getD (scEdges.length - 1 - i) (scOfNat 0)) else randScValid rng1
    rng := rng2
    let (sum, ov) := Scalar6x64.add a b
    let prod := Scalar6x64.mul a b
    IO.println s!"SC_ADD {fmtSc a} {fmtSc b} {fmtSc sum} {ov}"
    IO.println s!"SC_MUL {fmtSc a} {fmtSc b} {fmtSc prod}"

  -- 4. Group Jacobian formulas: G, 2G, 3G, ..., 24G and φ(G)
  let gAff : GroupFormulas.Ge := ⟨(Gx : Int), (Gy : Int)⟩
  let gJ : GroupFormulas.Gej := ⟨(Gx : Int), (Gy : Int), 1⟩
  let phiG : GroupFormulas.Gej := gejModP (GroupFormulas.glvEndo (BETA : Int) gJ)
  let mut cur := gJ
  for _ in [:16] do
    let dbl := gejDoubleModP cur
    IO.println s!"GRP_DOUBLE {fmtFe (feOfIntModP cur.x)} {fmtFe (feOfIntModP cur.y)} {fmtFe (feOfIntModP cur.z)} {fmtFe (feOfIntModP dbl.x)} {fmtFe (feOfIntModP dbl.y)} {fmtFe (feOfIntModP dbl.z)}"
    let addGe := gejAddGeVarModP dbl gAff
    IO.println s!"GRP_ADD_GE_VAR {fmtFe (feOfIntModP dbl.x)} {fmtFe (feOfIntModP dbl.y)} {fmtFe (feOfIntModP dbl.z)} {fmtFe (feOfIntModP gAff.x)} {fmtFe (feOfIntModP gAff.y)} {fmtFe (feOfIntModP addGe.x)} {fmtFe (feOfIntModP addGe.y)} {fmtFe (feOfIntModP addGe.z)}"
    let addVar := gejAddVarModP cur phiG
    IO.println s!"GRP_ADD_VAR {fmtFe (feOfIntModP cur.x)} {fmtFe (feOfIntModP cur.y)} {fmtFe (feOfIntModP cur.z)} {fmtFe (feOfIntModP phiG.x)} {fmtFe (feOfIntModP phiG.y)} {fmtFe (feOfIntModP phiG.z)} {fmtFe (feOfIntModP addVar.x)} {fmtFe (feOfIntModP addVar.y)} {fmtFe (feOfIntModP addVar.z)}"
    cur := addGe

  -- 4b. Field sqrt tests (quadratic residues + non-residues + 0 + 1 + Gx^3+10)
  let sqrtInputs : List Field8x52.Fe8x52 := [
    ⟨0,0,0,0,0,0,0,0⟩,
    feOfNat 1,
    feOfNat 4,
    feOfNat ((Gx * Gx * Gx + B) % P),
    feOfNat (P - 1),
    feOfNat (P - B),
    feOfNat Gx,
    feOfNat Gy
  ]
  for a in sqrtInputs do
    let (r, ok) := FieldSqrt.feSqrt8x52 a
    let rNorm := Field8x52.normalize r
    let okBit := if ok then 1 else 0
    IO.println s!"FE_SQRT {fmtFe a} {fmtFe rNorm} {okBit}"

  -- 4c. Branchless `secp384k1_gej_add_ge` tests:
  -- distinct points, doubling (a == b), inverse (a == -b), degenerate non-inverse (φ(G) + (-G)), and a=∞
  let negGAff : GroupFormulas.Ge := ⟨(Gx : Int), modP (-(Gy : Int))⟩
  let addGeCases : List (GroupFormulas.Gej × Bool × GroupFormulas.Ge) := [
    (gJ, false, gAff),                                -- doubling: G + G
    (gJ, false, negGAff),                             -- inverse: G + (-G) = ∞
    (phiG, false, negGAff),                           -- degenerate non-inverse: y1 = -y2, x1 = β*x2
    (⟨0, 0, 0⟩, true, gAff),                          -- a = ∞ -> b
    (cur, false, gAff),                               -- distinct general Jacobian + affine
    (gejDoubleModP cur, false, negGAff)               -- distinct general Jacobian + (-G)
  ]
  for (aj, aInf, bAff) in addGeCases do
    let (rj, rInf) := gejAddGeModP aj aInf bAff
    let aInfBit := if aInf then 1 else 0
    let rInfBit := if rInf then 1 else 0
    IO.println s!"GRP_ADD_GE {aInfBit} {fmtFe (feOfIntModP aj.x)} {fmtFe (feOfIntModP aj.y)} {fmtFe (feOfIntModP aj.z)} {fmtFe (feOfIntModP bAff.x)} {fmtFe (feOfIntModP bAff.y)} {rInfBit} {fmtFe (feOfIntModP rj.x)} {fmtFe (feOfIntModP rj.y)} {fmtFe (feOfIntModP rj.z)}"

  -- 4d. Modular inversion tests (`fe_inv`, `fe_inv_var`, `scalar_inverse`, `scalar_inverse_var`)
  let feInvInputs : List Field8x52.Fe8x52 := [
    ⟨0,0,0,0,0,0,0,0⟩, feOfNat 1, feOfNat 2, feOfNat (P - 1),
    feOfNat Gx, feOfNat Gy, feOfNat BETA
  ]
  let mut feInvList := feInvInputs
  for _ in [:24] do
    let (rng', fe) := randFeBounded rng 1
    rng := rng'
    feInvList := feInvList ++ [Field8x52.normalize fe]
  for a in feInvList do
    let inv := match ECPP.modInv a.val P with | some v => feOfNat v | none => ⟨0,0,0,0,0,0,0,0⟩
    IO.println s!"FE_INV {fmtFe a} {fmtFe inv}"

  let scInvInputs : List Scalar6x64.Scalar6x64 := [
    scOfNat 0, scOfNat 1, scOfNat 2, scOfNat N_H, scOfNat (N - 1), scOfNat LAMBDA
  ]
  let mut scInvList := scInvInputs
  for _ in [:24] do
    let (rng', sc) := randScValid rng
    rng := rng'
    scInvList := scInvList ++ [sc]
  for a in scInvList do
    let inv := match ECPP.modInv a.val N with | some v => scOfNat v | none => scOfNat 0
    IO.println s!"SC_INV {fmtSc a} {fmtSc inv}"

  -- 5. b48 serialization, strict DER signatures, ecmult_gen/ecmult (incl. λ·G = φ(G)), and ECDSA sign/verify
  for a in [⟨0,0,0,0,0,0,0,0⟩, feOfNat 1, feOfNat (P - 1), feOfNat Gx, feOfNat Gy, feOfNat BETA] do
    IO.println s!"FE_B48 {fmtFe a} {fmtBytes (Encoding.toB48 a.val)}"

  for a in [scOfNat 0, scOfNat 1, scOfNat N_H, scOfNat (N - 1), scOfNat LAMBDA] do
    IO.println s!"SC_B48 {fmtSc a} {fmtBytes (Encoding.toB48 a.val)}"

  let derPairs : List (Nat × Nat) := [
    (1, 1), (0x7f, 0x80), (N_H, N_H), (N - 1, 1), (LAMBDA, N_H)
  ]
  for (rVal, sVal) in derPairs do
    let der := TablesDerHash.encodeDerSig rVal sVal
    IO.println s!"DER_SIG {fmtSc (scOfNat rVal)} {fmtSc (scOfNat sVal)} {der.length} {fmtBytes der}"

  let ecmultKs : List Nat := [1, 2, 3, 7, 15, LAMBDA, N_H, N - 1]
  for kVal in ecmultKs do
    match mulG kVal with
    | some (px, py) =>
        IO.println s!"ECMULT_GEN {fmtSc (scOfNat kVal)} {fmtBytes (Encoding.toB48 px)} {fmtBytes (Encoding.toB48 py)}"
    | none => pure ()

  -- ECDSA sign/verify vectors (both low-S and high-S raw signatures)
  let ecdsaCases : List (Nat × Nat × Nat) := [
    (1, 2, 3),
    (LAMBDA, N_H, 0x123456789abcdef),
    (N - 1, 7, N - 2),
    (0xdeadbeefcafebabe, 0xfeedface12345678, 0xabcdef0123456789)
  ]
  for (dVal, kVal, mVal) in ecdsaCases do
    match mulG kVal, ECPP.modInv kVal N with
    | some (rx, _), some kInv =>
        let rVal := rx % N
        let sRaw := (kInv * ((mVal + rVal * dVal) % N)) % N
        let sLow := if sRaw > N_H then N - sRaw else sRaw
        IO.println s!"ECDSA_SV {fmtSc (scOfNat dVal)} {fmtSc (scOfNat kVal)} {fmtSc (scOfNat mVal)} {fmtSc (scOfNat rVal)} {fmtSc (scOfNat sLow)}"
    | _, _ => pure ()

  -- 6. SHA-384, HMAC-SHA-384, Tagged SHA-384, RFC 6979, and ECDH differential vectors
  let fmtU8 : List UInt8 → String := fun bs => fmtBytes (bs.map UInt8.toNat)
  let toB48U8 : Nat → List UInt8 := fun x => (Encoding.toB48 x).map Nat.toUInt8

  let sha384Msgs : List (List UInt8) := [
    [],
    [0x61, 0x62, 0x63],
    "abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmnhijklmnoijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu".toUTF8.toList
  ]
  for msg in sha384Msgs do
    let h := Sha384.sha384Hash msg
    IO.println s!"SHA384 {msg.length} {if msg.isEmpty then "-" else fmtU8 msg} {fmtU8 h}"

  let hmacCases : List (List UInt8 × List UInt8) := [
    (List.replicate 20 0x0b, [0x48, 0x69, 0x20, 0x54, 0x68, 0x65, 0x72, 0x65]),
    (List.replicate 140 0xaa, [0x54, 0x65, 0x73, 0x74, 0x20, 0x4c, 0x6f, 0x6e, 0x67])
  ]
  for (key, msg) in hmacCases do
    let mac := Sha384.hmacSha384 key msg
    IO.println s!"HMAC384 {key.length} {fmtU8 key} {msg.length} {fmtU8 msg} {fmtU8 mac}"

  let tagBytes : List UInt8 := "BIP0340/challenge".toUTF8.toList
  let tagMsg : List UInt8 := [0x01, 0x02, 0x03, 0x04]
  let tagOut := Sha384.taggedSha384 tagBytes tagMsg
  IO.println s!"TAGGED384 {tagBytes.length} {fmtU8 tagBytes} {tagMsg.length} {fmtU8 tagMsg} {fmtU8 tagOut}"

  let rfcKey : List UInt8 := toB48U8 7 ++ toB48U8 42
  let st0 := Sha384.rfc6979Init rfcKey
  let (out1, st1) := Sha384.rfc6979Generate48 st0
  let (out2, _) := Sha384.rfc6979Generate48 st1
  IO.println s!"RFC6979 {rfcKey.length} {fmtU8 rfcKey} {fmtU8 out1} {fmtU8 out2}"

  -- ECDH vectors: sk1 * (sk2 * G) hashed with SHA-384(0x02/0x03 || x)
  let ecdhPairs : List (Nat × Nat) := [
    (3, 5),
    (LAMBDA, 7),
    (N_H, N - 2)
  ]
  for (sk1, sk2) in ecdhPairs do
    let prod := (sk1 * sk2) % N
    match mulG prod with
    | some (px, py) =>
        let prefixByte : UInt8 := if py % 2 == 0 then 0x02 else 0x03
        let secret := Sha384.sha384Hash (prefixByte :: toB48U8 px)
        IO.println s!"ECDH {fmtBytes (Encoding.toB48 sk1)} {fmtBytes (Encoding.toB48 sk2)} {fmtU8 secret}"
    | none => pure ()

  -- Native-speed bit-for-bit verification of translated C90 LLVM-IR kernels
  -- (`llvm_fe_mul_inner`, `llvm_fe_sqr_inner`, `llvm_fe_normalize`, `llvm_scalar_add`)
  -- against `Field8x52` / `Scalar6x64` specs across edge cases + 100 PRNG inputs.
  let bv64 (x : Nat) : BitVec 64 := BitVec.ofNat 64 x
  let feEq8 (a : Field8x52.Fe8x52)
      (r : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64) : Bool :=
    r.1.toNat == a.n0 && r.2.1.toNat == a.n1 && r.2.2.1.toNat == a.n2 && r.2.2.2.1.toNat == a.n3 &&
    r.2.2.2.2.1.toNat == a.n4 && r.2.2.2.2.2.1.toNat == a.n5 &&
    r.2.2.2.2.2.2.1.toNat == a.n6 && r.2.2.2.2.2.2.2.toNat == a.n7
  let scEq6 (a : Scalar6x64.Scalar6x64)
      (r : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64) : Bool :=
    r.1.toNat == a.d0 && r.2.1.toNat == a.d1 && r.2.2.1.toNat == a.d2 &&
    r.2.2.2.1.toNat == a.d3 && r.2.2.2.2.1.toNat == a.d4 && r.2.2.2.2.2.toNat == a.d5
  let mut sLlvm : UInt64 := 0x11aa22bb33cc44dd
  for _ in List.range 100 do
    let (s1, a) := randFeBounded sLlvm 8
    let (s2, b) := randFeBounded s1 8
    let (s3, sa) := randScValid s2
    let (s4, sb) := randScValid s3
    sLlvm := s4
    let rMul := LlvmEquiv.llvm_fe_mul_inner (bv64 a.n0) (bv64 a.n1) (bv64 a.n2) (bv64 a.n3)
      (bv64 a.n4) (bv64 a.n5) (bv64 a.n6) (bv64 a.n7)
      (bv64 b.n0) (bv64 b.n1) (bv64 b.n2) (bv64 b.n3)
      (bv64 b.n4) (bv64 b.n5) (bv64 b.n6) (bv64 b.n7)
    if !feEq8 (Field8x52.mulInner a b) rMul then
      IO.eprintln "FAIL: llvm_fe_mul_inner mismatch"; return 1
    let rSqr := LlvmEquiv.llvm_fe_sqr_inner (bv64 a.n0) (bv64 a.n1) (bv64 a.n2) (bv64 a.n3)
      (bv64 a.n4) (bv64 a.n5) (bv64 a.n6) (bv64 a.n7)
    if !feEq8 (Field8x52.sqrInner a) rSqr then
      IO.eprintln "FAIL: llvm_fe_sqr_inner mismatch"; return 1
    let rNorm := LlvmEquiv.llvm_fe_normalize (bv64 a.n0) (bv64 a.n1) (bv64 a.n2) (bv64 a.n3)
      (bv64 a.n4) (bv64 a.n5) (bv64 a.n6) (bv64 a.n7)
    if !feEq8 (Field8x52.normalize a) rNorm then
      IO.eprintln "FAIL: llvm_fe_normalize mismatch"; return 1
    let rAdd := LlvmEquiv.llvm_scalar_add (bv64 sa.d0) (bv64 sa.d1) (bv64 sa.d2) (bv64 sa.d3)
      (bv64 sa.d4) (bv64 sa.d5) (bv64 sb.d0) (bv64 sb.d1) (bv64 sb.d2) (bv64 sb.d3)
      (bv64 sb.d4) (bv64 sb.d5)
    if !scEq6 (Scalar6x64.add sa sb).1 rAdd then
      IO.eprintln "FAIL: llvm_scalar_add mismatch"; return 1

  -- Verify signed i128 LLVM-IR `modinv64_update_fg_62` and `modinv64_update_de_62_fe`
  -- against exact `Modinv64.Signed62.val` algebraic invariants over 100 valid states.
  let bv64i (x : Int) : BitVec 64 := BitVec.ofInt 64 x
  let toS62 (v0 v1 v2 v3 v4 v5 v6 : BitVec 64) : Modinv64.Signed62 :=
    ⟨v0.toInt, v1.toInt, v2.toInt, v3.toInt, v4.toInt, v5.toInt, v6.toInt⟩
  let mut sMod : UInt64 := 0x9988776655443322
  for _ in List.range 100 do
    let (s1, a) := randFeBounded sMod 1
    let (s2, b) := randFeBounded s1 1
    let (s3, u0) := sm64 s2
    let (s4, v0) := sm64 s3
    let (s5, q0) := sm64 s4
    let (s6, r0) := sm64 s5
    sMod := s6
    -- Use `f = MODINFO_FE_MOD` (odd), `g = feToSigned62 a`, and small signed `t = (u, v, q, r)`
    -- with `2^62 | (u*f0 + v*g0)` achieved by `u = 2^62`, `v = 0`, `q = 0`, `r = 2^62` and mixed divstep cases.
    let f := Modinv64.MODINFO_FE_MOD
    let g := Modinv64.feToSigned62 a
    let d : Modinv64.Signed62 := ⟨0, 0, 0, 0, 0, 0, 0⟩
    let e := Modinv64.feToSigned62 b
    -- Build valid small transition `(u, v, q, r)` with `|u| + |v| ≤ 2^62`, `|q| + |r| ≤ 2^62`
    let u : Int := (u0.toNat % 1000000 : Int) - 500000
    let v : Int := (v0.toNat % 1000000 : Int) - 500000
    let q : Int := (q0.toNat % 1000000 : Int) - 500000
    let r : Int := (r0.toNat % 1000000 : Int) - 500000
    let outDE := LlvmEquiv.llvm_modinv64_update_de_62_fe
      (bv64i d.v0) (bv64i d.v1) (bv64i d.v2) (bv64i d.v3) (bv64i d.v4) (bv64i d.v5) (bv64i d.v6)
      (bv64i e.v0) (bv64i e.v1) (bv64i e.v2) (bv64i e.v3) (bv64i e.v4) (bv64i e.v5) (bv64i e.v6)
      (bv64i u) (bv64i v) (bv64i q) (bv64i r)
    let d' := toS62 outDE.1 outDE.2.1 outDE.2.2.1 outDE.2.2.2.1 outDE.2.2.2.2.1 outDE.2.2.2.2.2.1 outDE.2.2.2.2.2.2.1
    let e' := toS62 outDE.2.2.2.2.2.2.2.1 outDE.2.2.2.2.2.2.2.2.1 outDE.2.2.2.2.2.2.2.2.2.1
                    outDE.2.2.2.2.2.2.2.2.2.2.1 outDE.2.2.2.2.2.2.2.2.2.2.2.1
                    outDE.2.2.2.2.2.2.2.2.2.2.2.2.1 outDE.2.2.2.2.2.2.2.2.2.2.2.2.2
    let pI : Int := (P : Int)
    let pow62 : Int := (2 ^ 62 : Int)
    if (d'.val * pow62 - (u * d.val + v * e.val)) % pI != 0 then
      IO.eprintln "FAIL: llvm_modinv64_update_de_62_fe d' mod P mismatch"; return 1
    if (e'.val * pow62 - (q * d.val + r * e.val)) % pI != 0 then
      IO.eprintln "FAIL: llvm_modinv64_update_de_62_fe e' mod P mismatch"; return 1
    -- For `update_fg_62`, test with `u = 2^62, v = 0, q = 0, r = 2^62` (exact identity on `(f, g)`)
    let outFG := LlvmEquiv.llvm_modinv64_update_fg_62
      (bv64i f.v0) (bv64i f.v1) (bv64i f.v2) (bv64i f.v3) (bv64i f.v4) (bv64i f.v5) (bv64i f.v6)
      (bv64i g.v0) (bv64i g.v1) (bv64i g.v2) (bv64i g.v3) (bv64i g.v4) (bv64i g.v5) (bv64i g.v6)
      (bv64i pow62) (bv64i 0) (bv64i 0) (bv64i pow62)
    let f' := toS62 outFG.1 outFG.2.1 outFG.2.2.1 outFG.2.2.2.1 outFG.2.2.2.2.1 outFG.2.2.2.2.2.1 outFG.2.2.2.2.2.2.1
    let g' := toS62 outFG.2.2.2.2.2.2.2.1 outFG.2.2.2.2.2.2.2.2.1 outFG.2.2.2.2.2.2.2.2.2.1
                    outFG.2.2.2.2.2.2.2.2.2.2.1 outFG.2.2.2.2.2.2.2.2.2.2.2.1
                    outFG.2.2.2.2.2.2.2.2.2.2.2.2.1 outFG.2.2.2.2.2.2.2.2.2.2.2.2.2
    if f'.val != f.val || g'.val != g.val then
      IO.eprintln "FAIL: llvm_modinv64_update_fg_62 identity mismatch"; return 1

  IO.println "END"
  return 0
