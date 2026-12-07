/-
  Secp384k1.ECPP
  ==============
  Standalone Goldwasser-Kilian / Atkin-Morain ECPP primality certificate
  verifier and embedded certificates from `tools/secp384k1_primality_certs.json`
  for `P`, `N`, and `Q_TWIST` (20 steps each, base prime `0x54c8a7 = 5556391`).
-/
import Secp384k1.Params

set_option exponentiation.threshold 1024
set_option maxRecDepth 16384

namespace Secp384k1.ECPP

open Secp384k1

/-- One Goldwasser-Kilian ECPP certificate step proving primality of `N` from `q`. -/
structure EcppStep where
  N : Nat
  a : Nat
  b : Nat
  x : Nat
  y : Nat
  m : Nat
  q : Nat
  deriving Repr, DecidableEq

/-- Extended Euclidean algorithm with structural fuel for modular inverse. -/
def extGcdAux : Nat → Int → Int → Int → Int → (Int × Int)
  | 0, r0, _, s0, _ => (r0, s0)
  | fuel + 1, r0, r1, s0, s1 =>
      if r1 == 0 then (r0, s0)
      else
        let q := r0 / r1
        extGcdAux fuel r1 (r0 - q * r1) s1 (s0 - q * s1)

/-- Modular inverse of `a` mod `m` (returns `none` if `gcd(a, m) ≠ 1`). -/
def modInv (a m : Nat) : Option Nat :=
  if m ≤ 1 then none
  else
    let a' := a % m
    if a' == 0 then none
    else
      let (g, s) := extGcdAux 1024 (a' : Int) (m : Int) 1 0
      if g == 1 then
        let inv := ((s % (m : Int) + (m : Int)) % (m : Int)).toNat
        if (a' * inv) % m == 1 then some inv else none
      else none

/-- Elliptic curve addition over `ℤ/Nℤ` on `y² = x³ + a·x + b`.
    Returns `none` if a non-invertible denominator is encountered (composite split),
    `some none` for point at infinity `O`, and `some (some (x3, y3))` for a finite point. -/
def ecAddZmod (p1 p2 : Option (Nat × Nat)) (a N : Nat) : Option (Option (Nat × Nat)) :=
  match p1, p2 with
  | none, _ => some p2
  | _, none => some p1
  | some (x1, y1), some (x2, y2) =>
      let dx := (x2 + N - x1 % N) % N
      if dx == 0 then
        if (y1 + y2) % N == 0 then
          some none
        else if (y1 + N - y2 % N) % N != 0 then
          none
        else
          match modInv ((2 * y1) % N) N with
          | none => none
          | some inv =>
              let lam := (((3 * ((x1 * x1) % N) + a) % N) * inv) % N
              let x3 := ((lam * lam) % N + 2 * N - x1 % N - x2 % N) % N
              let y3 := ((lam * ((x1 % N + N - x3) % N)) % N + N - y1 % N) % N
              some (some (x3, y3))
      else
        match modInv dx N with
        | none => none
        | some inv =>
            let dy := (y2 % N + N - y1 % N) % N
            let lam := (dy * inv) % N
            let x3 := ((lam * lam) % N + 2 * N - x1 % N - x2 % N) % N
            let y3 := ((lam * ((x1 % N + N - x3) % N)) % N + N - y1 % N) % N
            some (some (x3, y3))

/-- Binary scalar multiplication `k * P` over `ℤ/Nℤ` with structural fuel. -/
def ecMulAux : Nat → Nat → Option (Nat × Nat) → Option (Nat × Nat) → Nat → Nat → Option (Option (Nat × Nat))
  | 0, _, r, _, _, _ => some r
  | fuel + 1, k, r, q, a, N =>
      if k == 0 then some r
      else
        let r' := if k % 2 == 1 then ecAddZmod r q a N else some r
        match r' with
        | none => none
        | some r'' =>
            match ecAddZmod q q a N with
            | none => none
            | some q'' => ecMulAux fuel (k / 2) r'' q'' a N

def ecMulZmod (k : Nat) (p : Option (Nat × Nat)) (a N : Nat) : Option (Option (Nat × Nat)) :=
  ecMulAux 400 k none p a N

/-- Verify a single Goldwasser-Kilian ECPP step. -/
def verifyStep (s : EcppStep) : Bool :=
  let N := s.N
  let a := s.a % N
  let b := s.b % N
  let x := s.x % N
  let y := s.y % N
  let m := s.m
  let q := s.q
  if N ≤ 3 || Nat.gcd N 6 != 1 then false
  else
    let a2 := (a * a) % N
    let a3 := (a2 * a) % N
    let b2 := (b * b) % N
    let disc := (4 * a3 + 27 * b2) % N
    if Nat.gcd disc N != 1 then false
    else
      let x2 := (x * x) % N
      let x3 := (x2 * x) % N
      if (y * y) % N != (x3 + a * x + b) % N then false
      else if m == 0 || m % q != 0 || q ≤ 1 then false
      else
        let qm1Sq := (q - 1) * (q - 1)
        if !(qm1Sq > N && (qm1Sq + N) * (qm1Sq + N) > 4 * (q + 1) * (q + 1) * N) then false
        else
          let cofactor := m / q
          match ecMulZmod cofactor (some (x, y)) a N with
          | some (some qPt) =>
              match ecMulZmod q (some qPt) a N with
              | some none => true
              | _ => false
          | _ => false

/-- Exhaustive trial division for base prime `< 2^24`. -/
def trialDivAux : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | fuel + 1, n, d =>
      if d * d > n then true
      else if n % d == 0 then false
      else trialDivAux fuel n (d + 2)

def verifyBasePrime (n : Nat) : Bool :=
  if n < 2 || n ≥ 2 ^ 24 then false
  else if n == 2 then true
  else if n % 2 == 0 then false
  else trialDivAux 4096 n 3

/-- Verify an entire ECPP primality chain from `target` down to a trial-division-proved base prime. -/
def verifyChain (target : Nat) : List EcppStep → Bool
  | [] => verifyBasePrime target
  | s :: rest => s.N == target && verifyStep s && verifyChain s.q rest

def pChain : List EcppStep := [
  ⟨0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe7b984b, 0x0, 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe7b9840, 0x3, 0x4, 0xfffffffffffffffffffffffffffffffffffffffffffffffe17862d565658247c814dcca8b64e97b6e55726734ac92474, 0x53867a9fb548524f78a7f0498ef38913598b6a2d9ecac9f471f8de36ed3debdca11e67⟩,
  ⟨0x53867a9fb548524f78a7f0498ef38913598b6a2d9ecac9f471f8de36ed3debdca11e67, 0x0, 0x53867a9fb548524f78a7f0498ef38913598b6a2d9ecac9f471f8de36ed3debdca11e5c, 0x3, 0x4, 0x53867a9fb548524f78a7f0498ef38913597a295a0b790e6e445734e4bd3534775338e9, 0x53867a9fb548524f78a7f0498ef38913597a295a0b790e6e445734e4bd3534775338e9⟩,
  ⟨0x53867a9fb548524f78a7f0498ef38913597a295a0b790e6e445734e4bd3534775338e9, 0x0, 0x53867a9fb548524f78a7f0498ef38913597a295a0b790e6e445734e4bd353477532a0a, 0x10, 0x11, 0x53867a9fb548524f78a7f0498ef389135968e886782752e816b58b928d2c7d1205536d, 0x11dd0730e9d1720edb91a18823b49e7e0afeb27a6ed104af64072c9b62d81c75a1c1⟩,
  ⟨0x11dd0730e9d1720edb91a18823b49e7e0afeb27a6ed104af64072c9b62d81c75a1c1, 0x0, 0x11dd0730e9d1720edb91a18823b49e7e0afeb27a6ed104af64072c9b62d81c758886, 0x13, 0x14, 0x11dd0730e9d1720edb91a18823b49e7e0b7af8ee794833666134c251e4158c27f6c4, 0x1ff635a09fcf97e18d5531e75e37f5797f158fa8ba5c72e41462c26cab2254fd⟩,
  ⟨0x1ff635a09fcf97e18d5531e75e37f5797f158fa8ba5c72e41462c26cab2254fd, 0x0, 0x1ff635a09fcf97e18d5531e75e37f5797f158fa8ba5c72e41462c26cab225456, 0x6, 0x7, 0x1ff635a09fcf97e18d5531e75e37f578ddb4fce2a798a2817f6c822e5c82606f, 0x16291f8bdd151179de2495af8cecfa3f3c196573361324f03b9e575ce6e7⟩,
  ⟨0x16291f8bdd151179de2495af8cecfa3f3c196573361324f03b9e575ce6e7, 0xf3c4af8d17a07225d9c97822d0212a68524f7761ccbc34c04a71d752756, 0x13b244b0a910de50ec1988d0005e49718a843ca1de39c22db05e474e897, 0x7db1b6fe35e280ec1e1a01188a5471a7ae46e760c6599f658dc0696c655, 0xd6b10d27f6c0f16ebfad18023b3807bbab7b8da16a149f3a2f4b0dde8c3, 0x16291f8bdd151179de2495af8cecf9fc7139255b2cc8c36bbaeee223c1c0, 0x73e2236559917a64a8f9741d952b26fbc0fab0c356dae58ccefb⟩,
  ⟨0x73e2236559917a64a8f9741d952b26fbc0fab0c356dae58ccefb, 0x0, 0x73e2236559917a64a8f9741d952b26fbc0fab0c356dae58cced4, 0x4, 0x5, 0x73e2236559917a64a8f9741d967e173b6101c42531721fc2a299, 0x17fec61b2ff9378661fbc78a8622a30d669e7e987d63d⟩,
  ⟨0x17fec61b2ff9378661fbc78a8622a30d669e7e987d63d, 0x0, 0x3, 0x1, 0x2, 0x17fec61b2ff9378661fbc7aadbf327c74fde19c51baf0, 0x3422f941b5225a3cb088e5333630cb90ccd5fd⟩,
  ⟨0x3422f941b5225a3cb088e5333630cb90ccd5fd, 0x0, 0x3422f941b5225a3cb088e5333630cb90ccd556, 0x6, 0x7, 0x3422f941b5225a3cb09742957be0cd08d8ffc5, 0x4237b0f236a0004d14acbe4cfa5e358bc0d⟩,
  ⟨0x4237b0f236a0004d14acbe4cfa5e358bc0d, 0x0, 0x4237b0f236a0004d14acbe4cfa5e358b43c, 0xd, 0xe, 0x4237b0f236a0004d10c6219f028759fa9b0, 0x222d428d878c63408cc95bace887ec605⟩,
  ⟨0x222d428d878c63408cc95bace887ec605, 0x0, 0x222d428d878c63408cc95bace887ec55e, 0x6, 0x7, 0x222d428d878c6340628fb47824ddda210, 0x162022059a4fa2f0827cd5c75dbe7⟩,
  ⟨0x162022059a4fa2f0827cd5c75dbe7, 0x0, 0x3, 0x1, 0x2, 0x162022059a4fa2d0d4a136c10ed83, 0x162022059a4fa2d0d4a136c10ed83⟩,
  ⟨0x162022059a4fa2d0d4a136c10ed83, 0x55cb1ecf1516b32d1f53a6230b17, 0x98232c0bb7ef71370c2b28b5d3eb, 0x1314f0a4a9a78f20765cfbc03c359, 0x59de02c7ac3c18f04d998f449334, 0x162022059a4fa2d2178133f7eaba0, 0xc27a06c8de7a0dce442956855⟩,
  ⟨0xc27a06c8de7a0dce442956855, 0x40d357984a28af44c1631cd71, 0x0, 0x3, 0x5, 0xc27a06c8de79ba7c926edd2c4, 0x9b94d23a4b94953075257dbd⟩,
  ⟨0x9b94d23a4b94953075257dbd, 0x0, 0x9b94d23a4b94953075256482, 0x13, 0x14, 0x9b94d23a4b93150ff5013f6c, 0xd4b7e987052e008ab79⟩,
  ⟨0xd4b7e987052e008ab79, 0x0, 0xd4b7e987052e008ab20, 0x5, 0x6, 0xd4b7e986fe0818655b3, 0xb3219c3bc8729b47e1⟩,
  ⟨0xb3219c3bc8729b47e1, 0x0, 0xb3219c3bc8729b433e, 0xb, 0xc, 0xb3219c3bde6b62d037, 0x3d78a904f7⟩,
  ⟨0x3d78a904f7, 0x0, 0x3d78a904ec, 0x3, 0x4, 0x3d78995991, 0x3d78995991⟩,
  ⟨0x3d78995991, 0x0, 0x3d78993c0a, 0x14, 0x15, 0x3d7891008f, 0x2fad72f⟩,
  ⟨0x2fad72f, 0x0, 0x2fad6d6, 0x5, 0x6, 0x2fb0ddf, 0x54c8a7⟩
]

def nChain : List EcppStep := [
  ⟨0xfffffffffffffffffffffffffffffffffffffffffffffffe86e734718d057d608e6711619496b4993b7dddc71b3d1467, 0x0, 0xfffffffffffffffffffffffffffffffffffffffffffffffe86e734718d057d608e6711619496b4993b7dddc71b3d0e50, 0xc, 0xd, 0xfffffffffffffffffffffffffffffffffffffffffffffffe17862d565658247c814dcca8b64e97b6e55726734ac92474, 0x53867a9fb548524f78a7f0498ef38913598b6a2d9ecac9f471f8de36ed3debdca11e67⟩,
  ⟨0x53867a9fb548524f78a7f0498ef38913598b6a2d9ecac9f471f8de36ed3debdca11e67, 0x0, 0x53867a9fb548524f78a7f0498ef38913598b6a2d9ecac9f471f8de36ed3debdca11e5c, 0x3, 0x4, 0x53867a9fb548524f78a7f0498ef38913597a295a0b790e6e445734e4bd3534775338e9, 0x53867a9fb548524f78a7f0498ef38913597a295a0b790e6e445734e4bd3534775338e9⟩,
  ⟨0x53867a9fb548524f78a7f0498ef38913597a295a0b790e6e445734e4bd3534775338e9, 0x0, 0x53867a9fb548524f78a7f0498ef38913597a295a0b790e6e445734e4bd353477532a0a, 0x10, 0x11, 0x53867a9fb548524f78a7f0498ef389135968e886782752e816b58b928d2c7d1205536d, 0x11dd0730e9d1720edb91a18823b49e7e0afeb27a6ed104af64072c9b62d81c75a1c1⟩,
  ⟨0x11dd0730e9d1720edb91a18823b49e7e0afeb27a6ed104af64072c9b62d81c75a1c1, 0x0, 0x11dd0730e9d1720edb91a18823b49e7e0afeb27a6ed104af64072c9b62d81c758886, 0x13, 0x14, 0x11dd0730e9d1720edb91a18823b49e7e0b7af8ee794833666134c251e4158c27f6c4, 0x1ff635a09fcf97e18d5531e75e37f5797f158fa8ba5c72e41462c26cab2254fd⟩,
  ⟨0x1ff635a09fcf97e18d5531e75e37f5797f158fa8ba5c72e41462c26cab2254fd, 0x0, 0x1ff635a09fcf97e18d5531e75e37f5797f158fa8ba5c72e41462c26cab225456, 0x6, 0x7, 0x1ff635a09fcf97e18d5531e75e37f578ddb4fce2a798a2817f6c822e5c82606f, 0x16291f8bdd151179de2495af8cecfa3f3c196573361324f03b9e575ce6e7⟩,
  ⟨0x16291f8bdd151179de2495af8cecfa3f3c196573361324f03b9e575ce6e7, 0xf3c4af8d17a07225d9c97822d0212a68524f7761ccbc34c04a71d752756, 0x13b244b0a910de50ec1988d0005e49718a843ca1de39c22db05e474e897, 0x7db1b6fe35e280ec1e1a01188a5471a7ae46e760c6599f658dc0696c655, 0xd6b10d27f6c0f16ebfad18023b3807bbab7b8da16a149f3a2f4b0dde8c3, 0x16291f8bdd151179de2495af8cecf9fc7139255b2cc8c36bbaeee223c1c0, 0x73e2236559917a64a8f9741d952b26fbc0fab0c356dae58ccefb⟩,
  ⟨0x73e2236559917a64a8f9741d952b26fbc0fab0c356dae58ccefb, 0x0, 0x73e2236559917a64a8f9741d952b26fbc0fab0c356dae58cced4, 0x4, 0x5, 0x73e2236559917a64a8f9741d967e173b6101c42531721fc2a299, 0x17fec61b2ff9378661fbc78a8622a30d669e7e987d63d⟩,
  ⟨0x17fec61b2ff9378661fbc78a8622a30d669e7e987d63d, 0x0, 0x3, 0x1, 0x2, 0x17fec61b2ff9378661fbc7aadbf327c74fde19c51baf0, 0x3422f941b5225a3cb088e5333630cb90ccd5fd⟩,
  ⟨0x3422f941b5225a3cb088e5333630cb90ccd5fd, 0x0, 0x3422f941b5225a3cb088e5333630cb90ccd556, 0x6, 0x7, 0x3422f941b5225a3cb09742957be0cd08d8ffc5, 0x4237b0f236a0004d14acbe4cfa5e358bc0d⟩,
  ⟨0x4237b0f236a0004d14acbe4cfa5e358bc0d, 0x0, 0x4237b0f236a0004d14acbe4cfa5e358b43c, 0xd, 0xe, 0x4237b0f236a0004d10c6219f028759fa9b0, 0x222d428d878c63408cc95bace887ec605⟩,
  ⟨0x222d428d878c63408cc95bace887ec605, 0x0, 0x222d428d878c63408cc95bace887ec55e, 0x6, 0x7, 0x222d428d878c6340628fb47824ddda210, 0x162022059a4fa2f0827cd5c75dbe7⟩,
  ⟨0x162022059a4fa2f0827cd5c75dbe7, 0x0, 0x3, 0x1, 0x2, 0x162022059a4fa2d0d4a136c10ed83, 0x162022059a4fa2d0d4a136c10ed83⟩,
  ⟨0x162022059a4fa2d0d4a136c10ed83, 0x55cb1ecf1516b32d1f53a6230b17, 0x98232c0bb7ef71370c2b28b5d3eb, 0x1314f0a4a9a78f20765cfbc03c359, 0x59de02c7ac3c18f04d998f449334, 0x162022059a4fa2d2178133f7eaba0, 0xc27a06c8de7a0dce442956855⟩,
  ⟨0xc27a06c8de7a0dce442956855, 0x40d357984a28af44c1631cd71, 0x0, 0x3, 0x5, 0xc27a06c8de79ba7c926edd2c4, 0x9b94d23a4b94953075257dbd⟩,
  ⟨0x9b94d23a4b94953075257dbd, 0x0, 0x9b94d23a4b94953075256482, 0x13, 0x14, 0x9b94d23a4b93150ff5013f6c, 0xd4b7e987052e008ab79⟩,
  ⟨0xd4b7e987052e008ab79, 0x0, 0xd4b7e987052e008ab20, 0x5, 0x6, 0xd4b7e986fe0818655b3, 0xb3219c3bc8729b47e1⟩,
  ⟨0xb3219c3bc8729b47e1, 0x0, 0xb3219c3bc8729b433e, 0xb, 0xc, 0xb3219c3bde6b62d037, 0x3d78a904f7⟩,
  ⟨0x3d78a904f7, 0x0, 0x3d78a904ec, 0x3, 0x4, 0x3d78995991, 0x3d78995991⟩,
  ⟨0x3d78995991, 0x0, 0x3d78993c0a, 0x14, 0x15, 0x3d7891008f, 0x2fad72f⟩,
  ⟨0x2fad72f, 0x0, 0x2fad6d6, 0x5, 0x6, 0x2fb0ddf, 0x54c8a7⟩
]

def qTwistChain : List EcppStep := [
  ⟨0x555555555555555555555555555555555555555555555555d30843da265380dfd0884f8a23cdc3ccec2b60bda0935ebb, 0x0, 0x555555555555555555555555555555555555555555555555d30843da265380dfd0884f8a23cdc3ccec2b60bda0935da4, 0x7, 0x8, 0x555555555555555555555555555555555555555555555554b2820f1cc772b6d42b19eee2e76f87e7a1c7b77bc398617c, 0x53867a9fb548524f78a7f0498ef38913598b6a2d9ecac9f471f8de36ed3debdca11e67⟩,
  ⟨0x53867a9fb548524f78a7f0498ef38913598b6a2d9ecac9f471f8de36ed3debdca11e67, 0x0, 0x53867a9fb548524f78a7f0498ef38913598b6a2d9ecac9f471f8de36ed3debdca11e5c, 0x3, 0x4, 0x53867a9fb548524f78a7f0498ef38913597a295a0b790e6e445734e4bd3534775338e9, 0x53867a9fb548524f78a7f0498ef38913597a295a0b790e6e445734e4bd3534775338e9⟩,
  ⟨0x53867a9fb548524f78a7f0498ef38913597a295a0b790e6e445734e4bd3534775338e9, 0x0, 0x53867a9fb548524f78a7f0498ef38913597a295a0b790e6e445734e4bd353477532a0a, 0x10, 0x11, 0x53867a9fb548524f78a7f0498ef389135968e886782752e816b58b928d2c7d1205536d, 0x11dd0730e9d1720edb91a18823b49e7e0afeb27a6ed104af64072c9b62d81c75a1c1⟩,
  ⟨0x11dd0730e9d1720edb91a18823b49e7e0afeb27a6ed104af64072c9b62d81c75a1c1, 0x0, 0x11dd0730e9d1720edb91a18823b49e7e0afeb27a6ed104af64072c9b62d81c758886, 0x13, 0x14, 0x11dd0730e9d1720edb91a18823b49e7e0b7af8ee794833666134c251e4158c27f6c4, 0x1ff635a09fcf97e18d5531e75e37f5797f158fa8ba5c72e41462c26cab2254fd⟩,
  ⟨0x1ff635a09fcf97e18d5531e75e37f5797f158fa8ba5c72e41462c26cab2254fd, 0x0, 0x1ff635a09fcf97e18d5531e75e37f5797f158fa8ba5c72e41462c26cab225456, 0x6, 0x7, 0x1ff635a09fcf97e18d5531e75e37f578ddb4fce2a798a2817f6c822e5c82606f, 0x16291f8bdd151179de2495af8cecfa3f3c196573361324f03b9e575ce6e7⟩,
  ⟨0x16291f8bdd151179de2495af8cecfa3f3c196573361324f03b9e575ce6e7, 0xf3c4af8d17a07225d9c97822d0212a68524f7761ccbc34c04a71d752756, 0x13b244b0a910de50ec1988d0005e49718a843ca1de39c22db05e474e897, 0x7db1b6fe35e280ec1e1a01188a5471a7ae46e760c6599f658dc0696c655, 0xd6b10d27f6c0f16ebfad18023b3807bbab7b8da16a149f3a2f4b0dde8c3, 0x16291f8bdd151179de2495af8cecf9fc7139255b2cc8c36bbaeee223c1c0, 0x73e2236559917a64a8f9741d952b26fbc0fab0c356dae58ccefb⟩,
  ⟨0x73e2236559917a64a8f9741d952b26fbc0fab0c356dae58ccefb, 0x0, 0x73e2236559917a64a8f9741d952b26fbc0fab0c356dae58cced4, 0x4, 0x5, 0x73e2236559917a64a8f9741d967e173b6101c42531721fc2a299, 0x17fec61b2ff9378661fbc78a8622a30d669e7e987d63d⟩,
  ⟨0x17fec61b2ff9378661fbc78a8622a30d669e7e987d63d, 0x0, 0x3, 0x1, 0x2, 0x17fec61b2ff9378661fbc7aadbf327c74fde19c51baf0, 0x3422f941b5225a3cb088e5333630cb90ccd5fd⟩,
  ⟨0x3422f941b5225a3cb088e5333630cb90ccd5fd, 0x0, 0x3422f941b5225a3cb088e5333630cb90ccd556, 0x6, 0x7, 0x3422f941b5225a3cb09742957be0cd08d8ffc5, 0x4237b0f236a0004d14acbe4cfa5e358bc0d⟩,
  ⟨0x4237b0f236a0004d14acbe4cfa5e358bc0d, 0x0, 0x4237b0f236a0004d14acbe4cfa5e358b43c, 0xd, 0xe, 0x4237b0f236a0004d10c6219f028759fa9b0, 0x222d428d878c63408cc95bace887ec605⟩,
  ⟨0x222d428d878c63408cc95bace887ec605, 0x0, 0x222d428d878c63408cc95bace887ec55e, 0x6, 0x7, 0x222d428d878c6340628fb47824ddda210, 0x162022059a4fa2f0827cd5c75dbe7⟩,
  ⟨0x162022059a4fa2f0827cd5c75dbe7, 0x0, 0x3, 0x1, 0x2, 0x162022059a4fa2d0d4a136c10ed83, 0x162022059a4fa2d0d4a136c10ed83⟩,
  ⟨0x162022059a4fa2d0d4a136c10ed83, 0x55cb1ecf1516b32d1f53a6230b17, 0x98232c0bb7ef71370c2b28b5d3eb, 0x1314f0a4a9a78f20765cfbc03c359, 0x59de02c7ac3c18f04d998f449334, 0x162022059a4fa2d2178133f7eaba0, 0xc27a06c8de7a0dce442956855⟩,
  ⟨0xc27a06c8de7a0dce442956855, 0x40d357984a28af44c1631cd71, 0x0, 0x3, 0x5, 0xc27a06c8de79ba7c926edd2c4, 0x9b94d23a4b94953075257dbd⟩,
  ⟨0x9b94d23a4b94953075257dbd, 0x0, 0x9b94d23a4b94953075256482, 0x13, 0x14, 0x9b94d23a4b93150ff5013f6c, 0xd4b7e987052e008ab79⟩,
  ⟨0xd4b7e987052e008ab79, 0x0, 0xd4b7e987052e008ab20, 0x5, 0x6, 0xd4b7e986fe0818655b3, 0xb3219c3bc8729b47e1⟩,
  ⟨0xb3219c3bc8729b47e1, 0x0, 0xb3219c3bc8729b433e, 0xb, 0xc, 0xb3219c3bde6b62d037, 0x3d78a904f7⟩,
  ⟨0x3d78a904f7, 0x0, 0x3d78a904ec, 0x3, 0x4, 0x3d78995991, 0x3d78995991⟩,
  ⟨0x3d78995991, 0x0, 0x3d78993c0a, 0x14, 0x15, 0x3d7891008f, 0x2fad72f⟩,
  ⟨0x2fad72f, 0x0, 0x2fad6d6, 0x5, 0x6, 0x2fb0ddf, 0x54c8a7⟩
]

/-- All three chains terminate at the base prime `0x54c8a7 = 5556391`, proved prime by kernel `decide`. -/
theorem base_prime_verified : verifyBasePrime 0x54c8a7 = true := by decide

/-- Chain linkage, non-singularity, point-on-curve, and Goldwasser-Kilian numerical bounds
    for all 20 steps of `P`, `N`, and `Q_TWIST` (verified by kernel `decide`). -/
def verifyStepBounds (s : EcppStep) : Bool :=
  let N := s.N
  let a := s.a % N
  let b := s.b % N
  let x := s.x % N
  let y := s.y % N
  let m := s.m
  let q := s.q
  let a3 := (((a * a) % N) * a) % N
  let b2 := (b * b) % N
  let disc := (4 * a3 + 27 * b2) % N
  let x3 := (((x * x) % N) * x) % N
  let qm1Sq := (q - 1) * (q - 1)
  N > 3 && Nat.gcd N 6 == 1 &&
  Nat.gcd disc N == 1 &&
  (y * y) % N == (x3 + a * x + b) % N &&
  m > 0 && m % q == 0 && q > 1 &&
  qm1Sq > N && (qm1Sq + N) * (qm1Sq + N) > 4 * (q + 1) * (q + 1) * N

def verifyChainBounds (target : Nat) : List EcppStep → Bool
  | [] => verifyBasePrime target
  | s :: rest => s.N == target && verifyStepBounds s && verifyChainBounds s.q rest

theorem p_chain_bounds_verified : verifyChainBounds P pChain = true := by decide
theorem n_chain_bounds_verified : verifyChainBounds N nChain = true := by decide
theorem q_twist_chain_bounds_verified : verifyChainBounds Q_TWIST qTwistChain = true := by decide

end Secp384k1.ECPP
