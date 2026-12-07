set_option exponentiation.threshold 1024

namespace Secp384k1

/-- Field prime `p = 2^384 - 0x18467B5`. -/
def P : Nat :=
  0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe7b984b

/-- Crandall reduction constant `C0 = 2^384 - p = 0x18467B5 = 25454517`. -/
def C0 : Nat := 0x18467B5

/-- Shifted reduction constant `R = C0 * 2^32`, since `2^(8*52) = 2^416 ≡ 2^32 * C0 (mod p)`. -/
def R_CONST : Nat := C0 * 2^32

/-- 52-bit limb mask `M52 = 2^52 - 1`. -/
def M52 : Nat := 0xFFFFFFFFFFFFF

/-- 20-bit top limb mask `M20 = 2^20 - 1`. -/
def M20 : Nat := 0xFFFFF

/-- Lowest 52-bit limb of `p`: `0xFFFFFFE7B984B`. -/
def P0 : Nat := 0xFFFFFFE7B984B

/-- Group order `n` of `secp384k1`. -/
def N : Nat :=
  0xfffffffffffffffffffffffffffffffffffffffffffffffe86e734718d057d608e6711619496b4993b7dddc71b3d1467

/-- Complement `N_C = 2^384 - n` (193 bits). -/
def N_C : Nat := 2^384 - N

/-- Half group order `N_H = n / 2`. -/
def N_H : Nat := N / 2

/-- Curve equation constant `b = 10` in `y^2 = x^3 + 10`. -/
def B : Nat := 10

/-- Quadratic twist prime factor `q_twist` where `#E'(F_p) = 3 * q_twist`. -/
def Q_TWIST : Nat :=
  0x555555555555555555555555555555555555555555555555d30843da265380dfd0884f8a23cdc3ccec2b60bda0935ebb

/-- Cube root of unity `beta` in `F_p` for GLV endomorphism `φ(x, y) = (beta * x, y)`. -/
def BETA : Nat :=
  0xfd555c6a4f68ff0c6d755a8354984168edfc9a3e962a52f171bf6ebe1418be85c51d1e52a9ff5c4fdf2e645920891f0d

/-- Endomorphism eigenvalue `lambda` in `Z_n` such that `lambda * P = φ(P)`. -/
def LAMBDA : Nat :=
  0x6417e77252cbc928b6a90cd652f36bb0b64eed39bcd29d27074e3e536baf28a67554cde7aae22ad4d7451e986aa807c8

/-- Generator `G = (Gx, Gy)` of `secp384k1`. -/
def Gx : Nat :=
  0xa7b1e206f9d3d7f8a4f19de3de57a6692a6877201701c7af742de371bcbba9c4e77634f3ff4ad0c4a2ba9c395c21b3b7

def Gy : Nat :=
  0xb0e851823f76687991bef698cf98c23c01a852af26ff38e5fb3bf83731a9ae40599818792cf1a1952592789ca35e1abc

/-- 64-bit limbs of `N`. -/
def N0 : Nat := 0x3B7DDDC71B3D1467
def N1 : Nat := 0x8E6711619496B499
def N2 : Nat := 0x86E734718D057D60
def N3 : Nat := 0xFFFFFFFFFFFFFFFE
def N4 : Nat := 0xFFFFFFFFFFFFFFFF
def N5 : Nat := 0xFFFFFFFFFFFFFFFF

/-- 64-bit limbs of `N_C = 2^384 - N`. -/
def NC0 : Nat := 0xC4822238E4C2EB99
def NC1 : Nat := 0x7198EE9E6B694B66
def NC2 : Nat := 0x7918CB8E72FA829F
def NC3 : Nat := 1

/-- 64-bit limbs of `N_H = N / 2`. -/
def NH0 : Nat := 0x9DBEEEE38D9E8A33
def NH1 : Nat := 0x473388B0CA4B5A4C
def NH2 : Nat := 0x43739A38C682BEB0
def NH3 : Nat := 0xFFFFFFFFFFFFFFFF
def NH4 : Nat := 0xFFFFFFFFFFFFFFFF
def NH5 : Nat := 0x7FFFFFFFFFFFFFFF

theorem p_eq : P = 2^384 - C0 := by decide
theorem p_limbs_eq : P = P0 + M52 * 2^52 + M52 * 2^104 + M52 * 2^156 + M52 * 2^208 + M52 * 2^260 + M52 * 2^312 + M20 * 2^364 := by decide
theorem n_limbs_eq : N = N0 + N1 * 2^64 + N2 * 2^128 + N3 * 2^192 + N4 * 2^256 + N5 * 2^320 := by decide
theorem nc_limbs_eq : N_C = NC0 + NC1 * 2^64 + NC2 * 2^128 + NC3 * 2^192 := by decide
theorem nh_limbs_eq : N_H = NH0 + NH1 * 2^64 + NH2 * 2^128 + NH3 * 2^192 + NH4 * 2^256 + NH5 * 2^320 := by decide
theorem n_plus_nc : N + N_C = 2^384 := by decide
theorem n_odd : N % 2 = 1 := by decide
theorem two_nh_plus_one : 2 * N_H + 1 = N := by decide
theorem p_pos : 0 < P := by decide
theorem n_pos : 0 < N := by decide

end Secp384k1
