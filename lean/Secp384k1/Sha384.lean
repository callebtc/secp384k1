/-
  Secp384k1.Sha384
  ================
  Full FIPS 180-4 SHA-384, RFC 2104 HMAC-SHA-384, BIP-340 tagged SHA-384,
  and RFC 6979 HMAC-SHA-384 deterministic nonce generation matching
  `src/hash_impl.h`.

  Pure functional `List`-based implementation with zero `Array`/`Id.run`,
  so NIST FIPS 180-4 and RFC 4231 test vectors are 100% kernel-checked
  (zero `sorry`, zero `axiom`, zero `native_decide`).
-/

set_option maxRecDepth 16384
set_option maxHeartbeats 1600000

namespace Secp384k1.Sha384

/-- Right rotation of a 64-bit word. -/
def rotr64 (x : UInt64) (n : UInt64) : UInt64 :=
  (x >>> n) ||| (x <<< (64 - n))

def ch64 (x y z : UInt64) : UInt64 := z ^^^ (x &&& (y ^^^ z))
def maj64 (x y z : UInt64) : UInt64 := (x &&& y) ||| (z &&& (x ||| y))

def Sigma0 (x : UInt64) : UInt64 := rotr64 x 28 ^^^ rotr64 x 34 ^^^ rotr64 x 39
def Sigma1 (x : UInt64) : UInt64 := rotr64 x 14 ^^^ rotr64 x 18 ^^^ rotr64 x 41
def sigma0 (x : UInt64) : UInt64 := rotr64 x 1 ^^^ rotr64 x 8 ^^^ (x >>> 7)
def sigma1 (x : UInt64) : UInt64 := rotr64 x 19 ^^^ rotr64 x 61 ^^^ (x >>> 6)

/-- 8-word SHA-384 state. -/
structure Sha384State where
  s0 : UInt64
  s1 : UInt64
  s2 : UInt64
  s3 : UInt64
  s4 : UInt64
  s5 : UInt64
  s6 : UInt64
  s7 : UInt64
  deriving DecidableEq, Repr

/-- FIPS 180-4 SHA-384 initial hash values (`src/hash_impl.h:32-39`). -/
def sha384IV : Sha384State :=
  { s0 := 0xcbbb9d5dc1059ed8, s1 := 0x629a292a367cd507,
    s2 := 0x9159015a3070dd17, s3 := 0x152fecd8f70e5939,
    s4 := 0x67332667ffc00b31, s5 := 0x8eb44a8768581511,
    s6 := 0xdb0c2e0d64f98fa7, s7 := 0x47b5481dbefa4fa4 }

/-- All 80 FIPS 180-4 SHA-384/SHA-512 round constants (`src/hash_impl.h:62-141`). -/
def sha384K : List UInt64 := [
  0x428a2f98d728ae22, 0x7137449123ef65cd, 0xb5c0fbcfec4d3b2f, 0xe9b5dba58189dbbc,
  0x3956c25bf348b538, 0x59f111f1b605d019, 0x923f82a4af194f9b, 0xab1c5ed5da6d8118,
  0xd807aa98a3030242, 0x12835b0145706fbe, 0x243185be4ee4b28c, 0x550c7dc3d5ffb4e2,
  0x72be5d74f27b896f, 0x80deb1fe3b1696b1, 0x9bdc06a725c71235, 0xc19bf174cf692694,
  0xe49b69c19ef14ad2, 0xefbe4786384f25e3, 0x0fc19dc68b8cd5b5, 0x240ca1cc77ac9c65,
  0x2de92c6f592b0275, 0x4a7484aa6ea6e483, 0x5cb0a9dcbd41fbd4, 0x76f988da831153b5,
  0x983e5152ee66dfab, 0xa831c66d2db43210, 0xb00327c898fb213f, 0xbf597fc7beef0ee4,
  0xc6e00bf33da88fc2, 0xd5a79147930aa725, 0x06ca6351e003826f, 0x142929670a0e6e70,
  0x27b70a8546d22ffc, 0x2e1b21385c26c926, 0x4d2c6dfc5ac42aed, 0x53380d139d95b3df,
  0x650a73548baf63de, 0x766a0abb3c77b2a8, 0x81c2c92e47edaee6, 0x92722c851482353b,
  0xa2bfe8a14cf10364, 0xa81a664bbc423001, 0xc24b8b70d0f89791, 0xc76c51a30654be30,
  0xd192e819d6ef5218, 0xd69906245565a910, 0xf40e35855771202a, 0x106aa07032bbd1b8,
  0x19a4c116b8d2d0c8, 0x1e376c085141ab53, 0x2748774cdf8eeb99, 0x34b0bcb5e19b48a8,
  0x391c0cb3c5c95a63, 0x4ed8aa4ae3418acb, 0x5b9cca4f7763e373, 0x682e6ff3d6b2b8a3,
  0x748f82ee5defb2fc, 0x78a5636f43172f60, 0x84c87814a1f0ab72, 0x8cc702081a6439ec,
  0x90befffa23631e28, 0xa4506cebde82bde9, 0xbef9a3f7b2c67915, 0xc67178f2e372532b,
  0xca273eceea26619c, 0xd186b8c721c0c207, 0xeada7dd6cde0eb1e, 0xf57d4f7fee6ed178,
  0x06f067aa72176fba, 0x0a637dc5a2c898a6, 0x113f9804bef90dae, 0x1b710b35131c471b,
  0x28db77f523047d84, 0x32caab7b40c72493, 0x3c9ebe0a15c9bebc, 0x431d67c49c100d4c,
  0x4cc5d4becb3e42b6, 0x597f299cfc657e2a, 0x5fcb6fab3ad6faec, 0x6c44198c4a475817
]

/-- Write big-endian `UInt64` as 8 bytes. -/
def writeBE64 (v : UInt64) : List UInt8 :=
  [ (v >>> 56).toUInt8, (v >>> 48).toUInt8, (v >>> 40).toUInt8, (v >>> 32).toUInt8,
    (v >>> 24).toUInt8, (v >>> 16).toUInt8, (v >>> 8).toUInt8, v.toUInt8 ]

/-- Parse a list of bytes into big-endian `UInt64` words (8 bytes per word). -/
def bytesToWords : List UInt8 → List UInt64
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
      let w := (b0.toUInt64 <<< 56) ||| (b1.toUInt64 <<< 48) |||
               (b2.toUInt64 <<< 40) ||| (b3.toUInt64 <<< 32) |||
               (b4.toUInt64 <<< 24) ||| (b5.toUInt64 <<< 16) |||
               (b6.toUInt64 <<< 8)  |||  b7.toUInt64
      w :: bytesToWords rest
  | _ => []

/-- Rolling 16-word message schedule expansion (`revWin` holds the most recent 16 words in reverse). -/
def expandLoop : Nat → List UInt64 → List UInt64 → List UInt64
  | 0, _, acc => acc.reverse
  | n + 1, revWin, acc =>
      let w2  := revWin.getD 1 0
      let w7  := revWin.getD 6 0
      let w15 := revWin.getD 14 0
      let w16 := revWin.getD 15 0
      let wn := sigma1 w2 + w7 + sigma0 w15 + w16
      expandLoop n (wn :: revWin.take 15) (wn :: acc)

/-- Expand 16 big-endian 64-bit words into the 80-word SHA-384 message schedule. -/
def expandSchedule (w16 : List UInt64) : List UInt64 :=
  expandLoop 64 w16.reverse w16.reverse

/-- Single SHA-384 compression round. -/
def sha384Round (st : Sha384State) (k w : UInt64) : Sha384State :=
  let t1 := st.s7 + Sigma1 st.s4 + ch64 st.s4 st.s5 st.s6 + k + w
  let t2 := Sigma0 st.s0 + maj64 st.s0 st.s1 st.s2
  { s0 := t1 + t2, s1 := st.s0, s2 := st.s1, s3 := st.s2,
    s4 := st.s3 + t1, s5 := st.s4, s6 := st.s5, s7 := st.s6 }

/-- Run all 80 rounds in lockstep over `(sha384K, schedule)`. -/
def runRounds : Sha384State → List UInt64 → List UInt64 → Sha384State
  | st, k :: ks, w :: ws => runRounds (sha384Round st k w) ks ws
  | st, _, _ => st

/-- Compress one 16-word (128-byte) block (`src/hash_impl.h:58-150`). -/
def sha384CompressBlock (st : Sha384State) (w16 : List UInt64) : Sha384State :=
  let r := runRounds st sha384K (expandSchedule w16)
  { s0 := st.s0 + r.s0, s1 := st.s1 + r.s1, s2 := st.s2 + r.s2, s3 := st.s3 + r.s3,
    s4 := st.s4 + r.s4, s5 := st.s5 + r.s5, s6 := st.s6 + r.s6, s7 := st.s7 + r.s7 }

/-- Process a stream of 64-bit words in 16-word (128-byte) chunks. -/
def compressWords (st : Sha384State) : Nat → List UInt64 → Sha384State
  | 0, _ => st
  | n + 1, ws => compressWords (sha384CompressBlock st (ws.take 16)) n (ws.drop 16)

/-- FIPS 180-4 SHA-384 padding (128-byte blocks, 128-bit big-endian bit length). -/
def sha384Pad (msg : List UInt8) : List UInt8 :=
  let len := msg.length
  let padZeros := (239 - (len % 128)) % 128
  let bitLenLo : UInt64 := len.toUInt64 <<< 3
  let bitLenHi : UInt64 := len.toUInt64 >>> 61
  msg ++ [0x80] ++ List.replicate padZeros 0 ++ writeBE64 bitLenHi ++ writeBE64 bitLenLo

/-- Full FIPS 180-4 SHA-384 hash returning 48 bytes. -/
def sha384Hash (msg : List UInt8) : List UInt8 :=
  let padded := sha384Pad msg
  let nBlocks := padded.length / 128
  let st := compressWords sha384IV nBlocks (bytesToWords padded)
  writeBE64 st.s0 ++ writeBE64 st.s1 ++ writeBE64 st.s2 ++
  writeBE64 st.s3 ++ writeBE64 st.s4 ++ writeBE64 st.s5

/-- BIP-340 tagged SHA-384 (`src/hash_impl.h:288-297`):
    `SHA384(SHA384(tag) || SHA384(tag) || msg)`. -/
def taggedSha384 (tag msg : List UInt8) : List UInt8 :=
  let h := sha384Hash tag
  sha384Hash (h ++ h ++ msg)

/-- RFC 2104 HMAC-SHA-384 (`src/hash_impl.h:303-341`). -/
def hmacSha384 (key msg : List UInt8) : List UInt8 :=
  let k0 := if key.length ≤ 128 then key ++ List.replicate (128 - key.length) 0
            else sha384Hash key ++ List.replicate 80 0
  let opad := k0.map (fun b => b ^^^ 0x5c)
  let ipad := k0.map (fun b => b ^^^ 0x36)
  sha384Hash (opad ++ sha384Hash (ipad ++ msg))

/-- RFC 6979 HMAC-SHA-384 DRBG state (`src/hash_impl.h:347-406`). -/
structure Rfc6979State where
  v : List UInt8
  k : List UInt8
  retry : Bool
  deriving DecidableEq, Repr

/-- `secp384k1_rfc6979_hmac_sha384_initialize` (`src/hash_impl.h:347-375`). -/
def rfc6979Init (key : List UInt8) : Rfc6979State :=
  let v0 := List.replicate 48 (0x01 : UInt8)
  let k0 := List.replicate 48 (0x00 : UInt8)
  let k1 := hmacSha384 k0 (v0 ++ [0x00] ++ key)
  let v1 := hmacSha384 k1 v0
  let k2 := hmacSha384 k1 (v1 ++ [0x01] ++ key)
  let v2 := hmacSha384 k2 v1
  { v := v2, k := k2, retry := false }

/-- `secp384k1_rfc6979_hmac_sha384_generate` for 48-byte output (`src/hash_impl.h:377-406`). -/
def rfc6979Generate48 (st : Rfc6979State) : List UInt8 × Rfc6979State :=
  let (k, v) :=
    if st.retry then
      let k' := hmacSha384 st.k (st.v ++ [0x00])
      let v' := hmacSha384 k' st.v
      (k', v')
    else (st.k, st.v)
  let vOut := hmacSha384 k v
  (vOut, { v := vOut, k := k, retry := true })

/-! ### Kernel-Verified NIST FIPS 180-4 & RFC 4231 Test Vectors -/

/-- NIST FIPS 180-4 SHA-384("") test vector (kernel-checked by `decide`). -/
theorem sha384_empty_nist :
    sha384Hash [] =
    [0x38, 0xb0, 0x60, 0xa7, 0x51, 0xac, 0x96, 0x38, 0x4c, 0xd9, 0x32, 0x7e, 0xb1, 0xb1, 0xe3, 0x6a,
     0x21, 0xfd, 0xb7, 0x11, 0x14, 0xbe, 0x07, 0x43, 0x4c, 0x0c, 0xc7, 0xbf, 0x63, 0xf6, 0xe1, 0xda,
     0x27, 0x4e, 0xde, 0xbf, 0xe7, 0x6f, 0x65, 0xfb, 0xd5, 0x1a, 0xd2, 0xf1, 0x48, 0x98, 0xb9, 0x5b] := by
  decide

/-- NIST FIPS 180-4 SHA-384("abc") test vector (kernel-checked by `decide`). -/
theorem sha384_abc_nist :
    sha384Hash [0x61, 0x62, 0x63] =
    [0xcb, 0x00, 0x75, 0x3f, 0x45, 0xa3, 0x5e, 0x8b, 0xb5, 0xa0, 0x3d, 0x69, 0x9a, 0xc6, 0x50, 0x07,
     0x27, 0x2c, 0x32, 0xab, 0x0e, 0xde, 0xd1, 0x63, 0x1a, 0x8b, 0x60, 0x5a, 0x43, 0xff, 0x5b, 0xed,
     0x80, 0x86, 0x07, 0x2b, 0xa1, 0xe7, 0xcc, 0x23, 0x58, 0xba, 0xec, 0xa1, 0x34, 0xc8, 0x25, 0xa7] := by
  decide

/-- RFC 4231 Test Case 1 for HMAC-SHA-384:
    `key = 20 × 0x0b`, `data = "Hi There"` (kernel-checked by `decide`). -/
theorem hmacSha384_rfc4231_tc1 :
    hmacSha384 (List.replicate 20 0x0b)
      [0x48, 0x69, 0x20, 0x54, 0x68, 0x65, 0x72, 0x65] =
    [0xaf, 0xd0, 0x39, 0x44, 0xd8, 0x48, 0x95, 0x62, 0x6b, 0x08, 0x25, 0xf4, 0xab, 0x46, 0x90, 0x7f,
     0x15, 0xf9, 0xda, 0xdb, 0xe4, 0x10, 0x1e, 0xc6, 0x82, 0xaa, 0x03, 0x4c, 0x7c, 0xeb, 0xc5, 0x9c,
     0xfa, 0xea, 0x9e, 0xa9, 0x07, 0x6e, 0xde, 0x7f, 0x4a, 0xf1, 0x52, 0xe8, 0xb2, 0xfa, 0x9c, 0xb6] := by
  decide

/-- `sha384Hash` always outputs 48 bytes. -/
theorem sha384Hash_length_48 (msg : List UInt8) : (sha384Hash msg).length = 48 := by
  simp [sha384Hash, writeBE64]

/-- `hmacSha384` always outputs 48 bytes. -/
theorem hmacSha384_length_48 (key msg : List UInt8) : (hmacSha384 key msg).length = 48 :=
  sha384Hash_length_48 _

/-- `taggedSha384` always outputs 48 bytes. -/
theorem taggedSha384_length_48 (tag msg : List UInt8) : (taggedSha384 tag msg).length = 48 :=
  sha384Hash_length_48 _

/-- `rfc6979Generate48` always outputs 48 bytes. -/
theorem rfc6979Generate48_length_48 (st : Rfc6979State) : (rfc6979Generate48 st).1.length = 48 := by
  simp only [rfc6979Generate48]
  exact hmacSha384_length_48 _ _

end Secp384k1.Sha384
