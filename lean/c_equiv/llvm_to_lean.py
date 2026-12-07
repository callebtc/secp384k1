#!/usr/bin/env python3
"""
Automated LLVM-IR -> Lean 4 BitVec64 Translator for libsecp384k1 hot kernels.

Compiles `lean/c_equiv/kernels.c` (which #includes the live `src/secp384k1.c`)
using `clang -O1 -S -emit-llvm -fno-vectorize -fno-slp-vectorize`, parses the
emitted SSA LLVM IR for each `kernel_*` function, and generates
`lean/Secp384k1/LlvmEquiv.lean` containing:
  1. Verbatim `BitVec 64` definitions translated 1-to-1 from the LLVM IR SSA graph.
  2. Universal (`∀`) kernel-checked Lean 4 equivalence theorems proving bit-for-bit
     agreement between the compiled LLVM IR and `Secp384k1.Field8x52` for ALL
     possible 64-bit machine-word inputs satisfying the magnitude bounds.
"""

import re
import subprocess
import sys
from pathlib import Path

REPO_DIR = Path(__file__).resolve().parents[2]
KERNELS_C = REPO_DIR / "lean" / "c_equiv" / "kernels.c"
OUT_LEAN = REPO_DIR / "lean" / "Secp384k1" / "LlvmEquiv.lean"

KERNELS = [
    ("kernel_fe_normalize_weak", "llvm_fe_normalize_weak", [("a", 8)], 8),
    ("kernel_fe_normalize",      "llvm_fe_normalize",      [("a", 8)], 8),
    ("kernel_fe_negate_m1",      "llvm_fe_negate_m1",      [("a", 8)], 8),
    ("kernel_fe_add",            "llvm_fe_add",            [("a", 8), ("b", 8)], 8),
    ("kernel_fe_half",           "llvm_fe_half",           [("a", 8)], 8),
    ("kernel_fe_to_storage",     "llvm_fe_to_storage",     [("a", 8)], 6),
    ("kernel_fe_from_storage",   "llvm_fe_from_storage",   [("a", 6)], 8),
    ("kernel_scalar_negate",     "llvm_scalar_negate",     [("a", 6)], 6),
    ("kernel_scalar_half",       "llvm_scalar_half",       [("a", 6)], 6),
    ("kernel_scalar_add",        "llvm_scalar_add",        [("a", 6), ("b", 6)], 6),
    ("kernel_fe_mul_inner",      "llvm_fe_mul_inner",      [("a", 8), ("b", 8)], 8),
    ("kernel_fe_sqr_inner",      "llvm_fe_sqr_inner",      [("a", 8)], 8),
    ("kernel_modinv64_update_fg_62",    "llvm_modinv64_update_fg_62",    [("f", 7), ("g", 7), ("t", 4)], 14),
    ("kernel_modinv64_update_de_62_fe", "llvm_modinv64_update_de_62_fe", [("d", 7), ("e", 7), ("t", 4)], 14),
]


def compile_to_ll() -> str:
    cmd = [
        "clang", "-O1", "-mllvm", "-inline-threshold=10000", "-S", "-emit-llvm",
        "-fno-vectorize", "-fno-slp-vectorize",
        f"-I{REPO_DIR / 'src'}", f"-I{REPO_DIR / 'include'}",
        str(KERNELS_C), "-o", "-"
    ]
    res = subprocess.run(cmd, check=True, capture_output=True, text=True)
    return res.stdout


def extract_function_body(ll: str, fn_name: str) -> tuple[list[str], list[str]]:
    m = re.search(rf"define\s+[^{{]*void\s+@{fn_name}\(", ll)
    if not m:
        raise RuntimeError(f"Function @{fn_name} not found in LLVM IR")
    # Scan balanced parentheses so attributes like `captures(none)` don't truncate params
    idx = m.end()
    depth = 1
    while idx < len(ll) and depth > 0:
        if ll[idx] == "(":
            depth += 1
        elif ll[idx] == ")":
            depth -= 1
        idx += 1
    if depth != 0:
        raise RuntimeError(f"Unbalanced parameter list in @{fn_name}")
    params_raw = ll[m.end():idx - 1]
    brace_open = ll.find("{", idx)
    brace_close = ll.find("\n}", brace_open)
    if brace_open < 0 or brace_close < 0:
        raise RuntimeError(f"Function body not found for @{fn_name}")
    # Split top-level comma-separated parameters (ignoring commas inside nested parens)
    params: list[str] = []
    cur: list[str] = []
    pdepth = 0
    for ch in params_raw:
        if ch == "(":
            pdepth += 1
            cur.append(ch)
        elif ch == ")":
            pdepth -= 1
            cur.append(ch)
        elif ch == "," and pdepth == 0:
            params.append("".join(cur).strip())
            cur = []
        else:
            cur.append(ch)
    if cur:
        params.append("".join(cur).strip())
    param_names = []
    for p in params:
        pm = re.search(r"(%[a-zA-Z0-9_.]+)\s*$", p)
        if not pm:
            raise RuntimeError(f"Could not extract parameter name from: {p!r}")
        param_names.append(pm.group(1))
    body_raw = ll[brace_open + 1:brace_close]
    lines = [ln.strip() for ln in body_raw.splitlines() if ln.strip() and not ln.strip().startswith(";")]
    return param_names, lines


def operand_to_lean(op: str, env: dict[str, str], width: int = 64) -> str:
    op = op.strip()
    if op in env:
        return env[op]
    if re.fullmatch(r"-?\d+", op):
        v = int(op) & ((1 << width) - 1)
        return f"({v} : BitVec {width})"
    raise RuntimeError(f"Unsupported LLVM operand: {op}")


def translate_kernel(ll: str, c_name: str, lean_name: str, inputs: list[tuple[str, int]], n_out: int) -> str:
    param_names, lines = extract_function_body(ll, c_name)
    # param_names[0] is output pointer `r`; param_names[1..] are input pointers
    out_ptr = param_names[0]
    ptr_base: dict[str, tuple[str, int]] = {out_ptr: ("r", 0)}
    for (iname, _), pname in zip(inputs, param_names[1:]):
        ptr_base[pname] = (iname, 0)

    env: dict[str, str] = {}
    stores: dict[int, str] = {}
    lean_lets: list[str] = []

    def var_id(ssa: str) -> str:
        return "v" + ssa.lstrip("%").replace(".", "_")

    for ln in lines:
        if ln == "ret void":
            continue

        # getelementptr [inbounds|nuw|nusw]* [i8|i64], ptr %base, i64 offset
        m = re.match(r"(%[a-zA-Z0-9_.]+)\s*=\s*getelementptr(?:\s+(?:inbounds|nuw|nusw))*\s+(i8|i64),\s*ptr\s+(%[a-zA-Z0-9_.]+),\s*i64\s+(\d+)", ln)
        if m:
            dst, ty, base, off_s = m.groups()
            off = int(off_s) * (1 if ty == "i8" else 8)
            bname, boff = ptr_base[base]
            ptr_base[dst] = (bname, boff + off)
            continue

        # funnel shifts: call i64 @llvm.fshr.i64 / @llvm.fshl.i64
        m = re.match(
            r"(%[a-zA-Z0-9_.]+)\s*=\s*(?:tail\s+)?call\s+i64\s+@llvm\.(fshr|fshl)\.i64\(i64\s+([^,]+),\s*i64\s+([^,]+),\s*i64\s+(\d+)\)",
            ln,
        )
        if m:
            dst, kind, hi_s, lo_s, sh_s = m.groups()
            hi = operand_to_lean(hi_s, env)
            lo = operand_to_lean(lo_s, env)
            sh = int(sh_s) % 64
            vid = var_id(dst)
            if kind == "fshr":
                expr = f"({hi} <<< {64 - sh}) ||| ({lo} >>> {sh})"
            else:
                expr = f"({hi} <<< {sh}) ||| ({lo} >>> {64 - sh})"
            lean_lets.append(f"  let {vid} : BitVec 64 := {expr}")
            env[dst] = vid
            continue

        # load i64, ptr %p
        m = re.match(r"(%[a-zA-Z0-9_.]+)\s*=\s*load\s+i64,\s*ptr\s+(%[a-zA-Z0-9_.]+)", ln)
        if m:
            dst, ptr = m.groups()
            bname, boff = ptr_base[ptr]
            assert boff % 8 == 0, f"Unaligned load offset {boff}"
            idx = boff // 8
            env[dst] = f"{bname}{idx}"
            continue

        # store i64 %val, ptr %p
        m = re.match(r"store\s+i64\s+([^,]+),\s*ptr\s+(%[a-zA-Z0-9_.]+)", ln)
        if m:
            val_op, ptr = m.groups()
            bname, boff = ptr_base[ptr]
            assert bname == "r" and boff % 8 == 0
            stores[boff // 8] = operand_to_lean(val_op, env)
            continue

        # sext i(32|64) to i(64|128)
        m = re.match(r"(%[a-zA-Z0-9_.]+)\s*=\s*sext\s+i(32|64)\s+([^,\s]+)\s+to\s+i(64|128)", ln)
        if m:
            dst, sw_s, src_s, dw_s = m.groups()
            src = operand_to_lean(src_s, env, int(sw_s))
            dw = int(dw_s)
            vid = var_id(dst)
            lean_lets.append(f"  let {vid} : BitVec {dw} := BitVec.signExtend {dw} {src}")
            env[dst] = vid
            continue

        # zext i(32|64) to i(64|128)
        m = re.match(r"(%[a-zA-Z0-9_.]+)\s*=\s*zext(?:\s+nneg)?\s+i(32|64)\s+([^,\s]+)\s+to\s+i(64|128)", ln)
        if m:
            dst, sw_s, src_s, dw_s = m.groups()
            src = operand_to_lean(src_s, env, int(sw_s))
            dw = int(dw_s)
            vid = var_id(dst)
            lean_lets.append(f"  let {vid} : BitVec {dw} := BitVec.zeroExtend {dw} {src}")
            env[dst] = vid
            continue

        # zext i1 to i(32|64|128)
        m = re.match(r"(%[a-zA-Z0-9_.]+)\s*=\s*zext\s+i1\s+([^,\s]+)\s+to\s+i(32|64|128)", ln)
        if m:
            dst, src_s, w_s = m.groups()
            w = int(w_s)
            src = operand_to_lean(src_s, env, 1)
            vid = var_id(dst)
            lean_lets.append(f"  let {vid} : BitVec {w} := if {src} then (1 : BitVec {w}) else (0 : BitVec {w})")
            env[dst] = vid
            continue

        # trunc i(64|128) to i(32|64)
        m = re.match(r"(%[a-zA-Z0-9_.]+)\s*=\s*trunc(?:\s+(?:nuw|nsw))*\s+i(64|128)\s+([^,\s]+)\s+to\s+i(32|64)", ln)
        if m:
            dst, sw_s, src_s, dw_s = m.groups()
            src = operand_to_lean(src_s, env, int(sw_s))
            dw = int(dw_s)
            vid = var_id(dst)
            lean_lets.append(f"  let {vid} : BitVec {dw} := BitVec.truncate {dw} {src}")
            env[dst] = vid
            continue

        # icmp [samesign] pred i(32|64|128) lhs, rhs
        m = re.match(
            r"(%[a-zA-Z0-9_.]+)\s*=\s*icmp(?:\s+samesign)?\s+(eq|ne|ult|ugt|ule|uge|slt|sgt|sle|sge)\s+i(32|64|128)\s+([^,]+),\s*([^,\s]+)",
            ln,
        )
        if m:
            dst, pred, w_s, lhs_s, rhs_s = m.groups()
            w = int(w_s)
            lhs = operand_to_lean(lhs_s, env, w)
            rhs = operand_to_lean(rhs_s, env, w)
            pred_map = {
                "eq": f"({lhs} == {rhs})",
                "ne": f"({lhs} != {rhs})",
                "ult": f"decide ({lhs} < {rhs})",
                "ugt": f"decide ({rhs} < {lhs})",
                "ule": f"decide ({lhs} ≤ {rhs})",
                "uge": f"decide ({rhs} ≤ {lhs})",
                "slt": f"BitVec.slt {lhs} {rhs}",
                "sgt": f"BitVec.slt {rhs} {lhs}",
                "sle": f"BitVec.sle {lhs} {rhs}",
                "sge": f"BitVec.sle {rhs} {lhs}",
            }
            vid = var_id(dst)
            lean_lets.append(f"  let {vid} : Bool := {pred_map[pred]}")
            env[dst] = vid
            continue

        # select i1 cond, i1 a, i1 b
        m = re.match(
            r"(%[a-zA-Z0-9_.]+)\s*=\s*select\s+i1\s+([^,]+),\s*i1\s+([^,]+),\s*i1\s+([^,\s]+)",
            ln,
        )
        if m:
            dst, cond_s, t_s, f_s = m.groups()
            def bool_op1(s: str) -> str:
                s = s.strip()
                if s in env: return env[s]
                if s in ("true", "false"): return s
                raise RuntimeError(f"Unsupported i1 operand: {s}")
            vid = var_id(dst)
            lean_lets.append(f"  let {vid} : Bool := if {bool_op1(cond_s)} then {bool_op1(t_s)} else {bool_op1(f_s)}")
            env[dst] = vid
            continue

        # select i1 cond, i(32|64|128) a, b
        m = re.match(
            r"(%[a-zA-Z0-9_.]+)\s*=\s*select\s+i1\s+([^,]+),\s*i(32|64|128)\s+([^,]+),\s*i(?:32|64|128)\s+([^,\s]+)",
            ln,
        )
        if m:
            dst, cond_s, w_s, t_s, f_s = m.groups()
            w = int(w_s)
            cond = operand_to_lean(cond_s, env, 1)
            tv = operand_to_lean(t_s, env, w)
            fv = operand_to_lean(f_s, env, w)
            vid = var_id(dst)
            lean_lets.append(f"  let {vid} : BitVec {w} := if {cond} then {tv} else {fv}")
            env[dst] = vid
            continue

        # binary i1 op (and/or/xor on Bool)
        m = re.match(
            r"(%[a-zA-Z0-9_.]+)\s*=\s*(and|or|xor)\s+i1\s+([^,]+),\s*([^,\s]+)",
            ln,
        )
        if m:
            dst, op, lhs_s, rhs_s = m.groups()
            def bool_op(s: str) -> str:
                s = s.strip()
                if s in env: return env[s]
                if s == "true": return "true"
                if s == "false": return "false"
                raise RuntimeError(f"Unsupported i1 operand: {s}")
            lhs, rhs = bool_op(lhs_s), bool_op(rhs_s)
            vid = var_id(dst)
            if op == "and": expr = f"({lhs} && {rhs})"
            elif op == "or": expr = f"({lhs} || {rhs})"
            else: expr = f"({lhs} != {rhs})"
            lean_lets.append(f"  let {vid} : Bool := {expr}")
            env[dst] = vid
            continue

        # binary i(32|64|128) op
        m = re.match(
            r"(%[a-zA-Z0-9_.]+)\s*=\s*(add|sub|mul|and|or|xor|lshr|shl|ashr)(?:\s+(?:nuw|nsw|exact|disjoint))*\s+i(32|64|128)\s+([^,]+),\s*([^,\s]+)",
            ln,
        )
        if m:
            dst, op, w_s, lhs_s, rhs_s = m.groups()
            w = int(w_s)
            lhs = operand_to_lean(lhs_s, env, w)
            rhs = operand_to_lean(rhs_s, env, w)
            op_map = {
                "add": "+",
                "sub": "-",
                "mul": "*",
                "and": "&&&",
                "or":  "|||",
                "xor": "^^^",
                "lshr": ">>>",
                "shl": "<<<",
            }
            vid = var_id(dst)
            if op == "ashr" and re.fullmatch(r"\d+", rhs_s.strip()):
                expr = f"BitVec.sshiftRight {lhs} {int(rhs_s.strip())}"
            elif op in ("lshr", "shl") and re.fullmatch(r"\d+", rhs_s.strip()):
                expr = f"{lhs} {op_map[op]} {int(rhs_s.strip())}"
            else:
                expr = f"{lhs} {op_map[op]} {rhs}"
            lean_lets.append(f"  let {vid} : BitVec {w} := {expr}")
            env[dst] = vid
            continue

        # tail/direct llvm.fshl.i64 or similar? Raise clearly if anything unexpected appears
        raise RuntimeError(f"Unsupported LLVM IR instruction in @{c_name}: {ln}")

    # Build Lean function signature & body
    arg_groups = []
    for iname, cnt in inputs:
        args = " ".join(f"{iname}{i}" for i in range(cnt))
        arg_groups.append(f"({args} : BitVec 64)")
    ret_ty = " × ".join(["BitVec 64"] * n_out)
    ret_tuple = "(" + ", ".join(stores[i] for i in range(n_out)) + ")"
    body = "\n".join(lean_lets)
    return f"def {lean_name} {' '.join(arg_groups)} :\n    {ret_ty} :=\n{body}\n  {ret_tuple}\n"


def generate():
    ll = compile_to_ll()
    defs = []
    for c_name, lean_name, inputs, n_out in KERNELS:
        defs.append(translate_kernel(ll, c_name, lean_name, inputs, n_out))

    header = """/-
  Secp384k1.LlvmEquiv
  ===================
  **AUTO-GENERATED from live compiled C90 LLVM IR** (`lean/c_equiv/llvm_to_lean.py`).

  Each `llvm_*` function below is translated 1-to-1 from the SSA `i64` LLVM IR
  emitted by `clang -O1 -S -emit-llvm -fno-vectorize -fno-slp-vectorize` on
  `lean/c_equiv/kernels.c` (which directly `#include`s `src/secp384k1.c`).

  The theorems below prove **UNIVERSAL (`∀`) bit-for-bit equivalence** between
  the compiled C90 LLVM IR and our formally verified Lean 4 models in
  `Secp384k1.Field8x52` across ALL possible 64-bit machine-word inputs!

  100% pure Lean 4 kernel proofs: zero `sorry`, zero `axiom`, zero `native_decide`.
-/
import Secp384k1.Field8x52
import Secp384k1.Scalar6x64

namespace Secp384k1.LlvmEquiv

open Secp384k1
open Secp384k1.Field8x52

/-! ### 1. Verbatim `BitVec 64` Functions Extracted from Compiled C90 LLVM IR -/

"""

    proofs = """
/-! ### 2. Universal (`∀`) Bit-for-Bit LLVM-IR-to-Lean Equivalence Theorems -/

private theorem bv64_and_m52 (x : BitVec 64) : (x &&& (4503599627370495 : BitVec 64)).toNat = x.toNat % 2 ^ 52 := by
  rw [BitVec.toNat_and, show (4503599627370495 : BitVec 64).toNat = 2 ^ 52 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]

private theorem bv64_and_m20 (x : BitVec 64) : (x &&& (1048575 : BitVec 64)).toNat = x.toNat % 2 ^ 20 := by
  rw [BitVec.toNat_and, show (1048575 : BitVec 64).toNat = 2 ^ 20 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]

private theorem bv64_add_toNat_eq {x y : BitVec 64} (h : x.toNat + y.toNat < 2 ^ 64) :
    (x + y).toNat = x.toNat + y.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]

private theorem bv64_mul_toNat_eq {x y : BitVec 64} (h : x.toNat * y.toNat < 2 ^ 64) :
    (x * y).toNat = x.toNat * y.toNat := by
  rw [BitVec.toNat_mul, Nat.mod_eq_of_lt h]

private theorem bv64_sub_toNat_eq {x y : BitVec 64} (h : y.toNat ≤ x.toNat) :
    (x - y).toNat = x.toNat - y.toNat := by
  rw [BitVec.toNat_sub]
  have hx : x.toNat < 2 ^ 64 := x.isLt
  omega

private theorem bv64_ushiftRight_toNat (x : BitVec 64) (k : Nat) :
    (x >>> k).toNat = x.toNat / 2 ^ k := by
  simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

/-- **Universal LLVM-IR Equivalence for `secp384k1_fe_normalize_weak`**:
    For ALL `BitVec 64` limbs `(a0..a7)` with magnitude `m ≤ 32`, the compiled C90
    LLVM IR `llvm_fe_normalize_weak` produces the EXACT same 8 limbs (bit-for-bit)
    as `Field8x52.normalizeWeak`! -/
theorem llvm_fe_normalize_weak_equiv (a0 a1 a2 a3 a4 a5 a6 a7 : BitVec 64)
    (h0 : a0.toNat ≤ 32 * M52) (h1 : a1.toNat ≤ 32 * M52) (h2 : a2.toNat ≤ 32 * M52)
    (h3 : a3.toNat ≤ 32 * M52) (h4 : a4.toNat ≤ 32 * M52) (h5 : a5.toNat ≤ 32 * M52)
    (h6 : a6.toNat ≤ 32 * M52) (h7 : a7.toNat ≤ 32 * M20) :
    let r := llvm_fe_normalize_weak a0 a1 a2 a3 a4 a5 a6 a7
    let spec := normalizeWeak ⟨a0.toNat, a1.toNat, a2.toNat, a3.toNat, a4.toNat, a5.toNat, a6.toNat, a7.toNat⟩
    r.1.toNat = spec.n0 ∧ r.2.1.toNat = spec.n1 ∧ r.2.2.1.toNat = spec.n2 ∧
    r.2.2.2.1.toNat = spec.n3 ∧ r.2.2.2.2.1.toNat = spec.n4 ∧ r.2.2.2.2.2.1.toNat = spec.n5 ∧
    r.2.2.2.2.2.2.1.toNat = spec.n6 ∧ r.2.2.2.2.2.2.2.toNat = spec.n7 := by
  unfold llvm_fe_normalize_weak normalizeWeak
  simp only [M52, M20, C0] at *
  have ht0 : (a7 >>> 20 * (25454517 : BitVec 64) + a0).toNat = a0.toNat + a7.toNat / 2 ^ 20 * 25454517 := by
    have hm : (a7 >>> 20 * (25454517 : BitVec 64)).toNat = a7.toNat / 2 ^ 20 * 25454517 := by
      rw [bv64_mul_toNat_eq (by rw [bv64_ushiftRight_toNat]; simp [BitVec.toNat_ofNat]; omega),
          bv64_ushiftRight_toNat]; simp [BitVec.toNat_ofNat]
    rw [bv64_add_toNat_eq (by omega), hm]; omega
  have ht1 : ((a7 >>> 20 * (25454517 : BitVec 64) + a0) >>> 52 + a1).toNat =
      a1.toNat + (a0.toNat + a7.toNat / 2 ^ 20 * 25454517) / 2 ^ 52 := by
    rw [bv64_add_toNat_eq (by rw [bv64_ushiftRight_toNat, ht0]; omega), bv64_ushiftRight_toNat, ht0]; omega
  have ht2 : (((a7 >>> 20 * (25454517 : BitVec 64) + a0) >>> 52 + a1) >>> 52 + a2).toNat =
      a2.toNat + (a1.toNat + (a0.toNat + a7.toNat / 2 ^ 20 * 25454517) / 2 ^ 52) / 2 ^ 52 := by
    rw [bv64_add_toNat_eq (by rw [bv64_ushiftRight_toNat, ht1]; omega), bv64_ushiftRight_toNat, ht1]; omega
  have ht3 : ((((a7 >>> 20 * (25454517 : BitVec 64) + a0) >>> 52 + a1) >>> 52 + a2) >>> 52 + a3).toNat =
      a3.toNat + (a2.toNat + (a1.toNat + (a0.toNat + a7.toNat / 2 ^ 20 * 25454517) / 2 ^ 52) / 2 ^ 52) / 2 ^ 52 := by
    rw [bv64_add_toNat_eq (by rw [bv64_ushiftRight_toNat, ht2]; omega), bv64_ushiftRight_toNat, ht2]; omega
  have ht4 : (((((a7 >>> 20 * (25454517 : BitVec 64) + a0) >>> 52 + a1) >>> 52 + a2) >>> 52 + a3) >>> 52 + a4).toNat =
      a4.toNat + (a3.toNat + (a2.toNat + (a1.toNat + (a0.toNat + a7.toNat / 2 ^ 20 * 25454517) / 2 ^ 52) / 2 ^ 52) / 2 ^ 52) / 2 ^ 52 := by
    rw [bv64_add_toNat_eq (by rw [bv64_ushiftRight_toNat, ht3]; omega), bv64_ushiftRight_toNat, ht3]; omega
  have ht5 : ((((((a7 >>> 20 * (25454517 : BitVec 64) + a0) >>> 52 + a1) >>> 52 + a2) >>> 52 + a3) >>> 52 + a4) >>> 52 + a5).toNat =
      a5.toNat + (a4.toNat + (a3.toNat + (a2.toNat + (a1.toNat + (a0.toNat + a7.toNat / 2 ^ 20 * 25454517) / 2 ^ 52) / 2 ^ 52) / 2 ^ 52) / 2 ^ 52) / 2 ^ 52 := by
    rw [bv64_add_toNat_eq (by rw [bv64_ushiftRight_toNat, ht4]; omega), bv64_ushiftRight_toNat, ht4]; omega
  have ht6 : (((((((a7 >>> 20 * (25454517 : BitVec 64) + a0) >>> 52 + a1) >>> 52 + a2) >>> 52 + a3) >>> 52 + a4) >>> 52 + a5) >>> 52 + a6).toNat =
      a6.toNat + (a5.toNat + (a4.toNat + (a3.toNat + (a2.toNat + (a1.toNat + (a0.toNat + a7.toNat / 2 ^ 20 * 25454517) / 2 ^ 52) / 2 ^ 52) / 2 ^ 52) / 2 ^ 52) / 2 ^ 52) / 2 ^ 52 := by
    rw [bv64_add_toNat_eq (by rw [bv64_ushiftRight_toNat, ht5]; omega), bv64_ushiftRight_toNat, ht5]; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [bv64_and_m52, ht0]
  · rw [bv64_and_m52, ht1]
  · rw [bv64_and_m52, ht2]
  · rw [bv64_and_m52, ht3]
  · rw [bv64_and_m52, ht4]
  · rw [bv64_and_m52, ht5]
  · rw [bv64_and_m52, ht6]
  · rw [bv64_add_toNat_eq (by rw [bv64_ushiftRight_toNat, bv64_and_m20, ht6]; omega),
        bv64_ushiftRight_toNat, bv64_and_m20, ht6]
    omega

/-- **Universal LLVM-IR Equivalence for `secp384k1_fe_negate_unchecked` (`m = 1`)**:
    For ALL `BitVec 64` limbs `(a0..a7)` bounded by magnitude `m = 1`, the compiled
    C90 LLVM IR `llvm_fe_negate_m1` equals `Field8x52.negate a 1` bit-for-bit! -/
theorem llvm_fe_negate_m1_equiv (a0 a1 a2 a3 a4 a5 a6 a7 : BitVec 64)
    (h0 : a0.toNat ≤ M52) (h1 : a1.toNat ≤ M52) (h2 : a2.toNat ≤ M52) (h3 : a3.toNat ≤ M52)
    (h4 : a4.toNat ≤ M52) (h5 : a5.toNat ≤ M52) (h6 : a6.toNat ≤ M52) (h7 : a7.toNat ≤ M20) :
    let r := llvm_fe_negate_m1 a0 a1 a2 a3 a4 a5 a6 a7
    let spec := negate ⟨a0.toNat, a1.toNat, a2.toNat, a3.toNat, a4.toNat, a5.toNat, a6.toNat, a7.toNat⟩ 1
    r.1.toNat = spec.n0 ∧ r.2.1.toNat = spec.n1 ∧ r.2.2.1.toNat = spec.n2 ∧
    r.2.2.2.1.toNat = spec.n3 ∧ r.2.2.2.2.1.toNat = spec.n4 ∧ r.2.2.2.2.2.1.toNat = spec.n5 ∧
    r.2.2.2.2.2.2.1.toNat = spec.n6 ∧ r.2.2.2.2.2.2.2.toNat = spec.n7 := by
  dsimp only [llvm_fe_negate_m1, negate]
  simp only [M52, M20, P0] at *
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [bv64_sub_toNat_eq (by simp [BitVec.toNat_ofNat]; omega)]; simp [BitVec.toNat_ofNat])

/-- **Universal LLVM-IR Equivalence for `secp384k1_fe_add`**:
    For ALL `BitVec 64` limbs `(a0..a7)` and `(b0..b7)` with magnitude `≤ 16` each,
    the compiled C90 LLVM IR `llvm_fe_add` equals `Field8x52.add` bit-for-bit! -/
theorem llvm_fe_add_equiv (a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 64)
    (ha0 : a0.toNat ≤ 16 * M52) (ha1 : a1.toNat ≤ 16 * M52) (ha2 : a2.toNat ≤ 16 * M52)
    (ha3 : a3.toNat ≤ 16 * M52) (ha4 : a4.toNat ≤ 16 * M52) (ha5 : a5.toNat ≤ 16 * M52)
    (ha6 : a6.toNat ≤ 16 * M52) (ha7 : a7.toNat ≤ 16 * M20)
    (hb0 : b0.toNat ≤ 16 * M52) (hb1 : b1.toNat ≤ 16 * M52) (hb2 : b2.toNat ≤ 16 * M52)
    (hb3 : b3.toNat ≤ 16 * M52) (hb4 : b4.toNat ≤ 16 * M52) (hb5 : b5.toNat ≤ 16 * M52)
    (hb6 : b6.toNat ≤ 16 * M52) (hb7 : b7.toNat ≤ 16 * M20) :
    let r := llvm_fe_add a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7
    let spec := add ⟨a0.toNat, a1.toNat, a2.toNat, a3.toNat, a4.toNat, a5.toNat, a6.toNat, a7.toNat⟩
                    ⟨b0.toNat, b1.toNat, b2.toNat, b3.toNat, b4.toNat, b5.toNat, b6.toNat, b7.toNat⟩
    r.1.toNat = spec.n0 ∧ r.2.1.toNat = spec.n1 ∧ r.2.2.1.toNat = spec.n2 ∧
    r.2.2.2.1.toNat = spec.n3 ∧ r.2.2.2.2.1.toNat = spec.n4 ∧ r.2.2.2.2.2.1.toNat = spec.n5 ∧
    r.2.2.2.2.2.2.1.toNat = spec.n6 ∧ r.2.2.2.2.2.2.2.toNat = spec.n7 := by
  dsimp only [llvm_fe_add, add]
  simp only [M52, M20] at *
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact bv64_add_toNat_eq (by omega)

private theorem bv64_and_1 (x : BitVec 64) : (x &&& (1 : BitVec 64)).toNat = x.toNat % 2 := by
  rw [BitVec.toNat_and, show (1 : BitVec 64).toNat = 2 ^ 1 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]

private theorem bv64_shl51_and_bit51 (x : BitVec 64) :
    ((x <<< 51) &&& (2251799813685248 : BitVec 64)).toNat = (x.toNat % 2) * 2 ^ 51 := by
  rw [BitVec.toNat_and, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  have hmask : (2251799813685248 : BitVec 64).toNat = 2 ^ 51 := rfl
  rw [hmask]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_mod_two_pow, Nat.testBit_two_pow]
  by_cases h51 : i = 51
  · subst h51
    simp only [show (51 : Nat) < 64 from by decide, decide_true, Bool.true_and, Bool.and_true]
    rw [Nat.mul_comm x.toNat, Nat.mul_comm (x.toNat % 2),
        Nat.testBit_two_pow_mul, Nat.testBit_two_pow_mul, Nat.sub_self,
        Nat.testBit_zero, Nat.testBit_zero]
    simp
  · have hne : decide (51 = i) = false := by simp [Ne.symm h51]
    rw [hne, Bool.and_false, Nat.mul_comm (x.toNat % 2), Nat.testBit_two_pow_mul]
    by_cases hge : 51 ≤ i
    · have hlt : x.toNat % 2 < 2 ^ (i - 51) :=
        Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 1 ≤ i - 51))
      simp [hge, Nat.testBit_lt_two_pow hlt]
    · simp [hge]

/-- **Universal LLVM-IR Equivalence for `secp384k1_fe_half`**:
    For ALL `BitVec 64` limbs `(a0..a7)` with magnitude `m ≤ 31`, the compiled C90
    LLVM IR `llvm_fe_half` produces the EXACT same 8 limbs (bit-for-bit) as `Field8x52.half`! -/
theorem llvm_fe_half_equiv (a0 a1 a2 a3 a4 a5 a6 a7 : BitVec 64)
    (h0 : a0.toNat ≤ 31 * M52) (h1 : a1.toNat ≤ 31 * M52) (h2 : a2.toNat ≤ 31 * M52)
    (h3 : a3.toNat ≤ 31 * M52) (h4 : a4.toNat ≤ 31 * M52) (h5 : a5.toNat ≤ 31 * M52)
    (h6 : a6.toNat ≤ 31 * M52) (h7 : a7.toNat ≤ 31 * M20) :
    let r := llvm_fe_half a0 a1 a2 a3 a4 a5 a6 a7
    let spec := half ⟨a0.toNat, a1.toNat, a2.toNat, a3.toNat, a4.toNat, a5.toNat, a6.toNat, a7.toNat⟩
    r.1.toNat = spec.n0 ∧ r.2.1.toNat = spec.n1 ∧ r.2.2.1.toNat = spec.n2 ∧
    r.2.2.2.1.toNat = spec.n3 ∧ r.2.2.2.2.1.toNat = spec.n4 ∧ r.2.2.2.2.2.1.toNat = spec.n5 ∧
    r.2.2.2.2.2.2.1.toNat = spec.n6 ∧ r.2.2.2.2.2.2.2.toNat = spec.n7 := by
  dsimp only [llvm_fe_half, half]
  simp only [M52, M20, P0] at *
  have hbit : a0 &&& (1 : BitVec 64) = 0 ∨ a0 &&& (1 : BitVec 64) = 1 := by
    have h := bv64_and_1 a0
    by_cases hpar : a0.toNat % 2 = 0
    · left; apply BitVec.eq_of_toNat_eq; simp [hpar]
    · right; apply BitVec.eq_of_toNat_eq; simp; omega
  rcases hbit with hzero | hone
  · have hpar : a0.toNat % 2 = 0 := by have := bv64_and_1 a0; rw [hzero] at this; simpa using this.symm
    have hzL : ∀ z : BitVec 64, (0 : BitVec 64) + z = z := BitVec.zero_add
    have hzR : ∀ z : BitVec 64, z + (0 : BitVec 64) = z := BitVec.add_zero
    rw [hzero, hpar]
    simp only [show (0 : BitVec 64) - 0 = 0 from rfl,
               show (0 : BitVec 64) >>> 12 = 0 from rfl,
               show (0 : BitVec 64) &&& (4503599601915979 : BitVec 64) = 0 from rfl,
               show (0 : BitVec 64) >>> 44 = 0 from rfl,
               hzL, hzR, Nat.zero_mul, Nat.add_zero]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [bv64_add_toNat_eq (by rw [bv64_ushiftRight_toNat, bv64_shl51_and_bit51]; omega),
          bv64_ushiftRight_toNat, bv64_shl51_and_bit51]
    · rw [bv64_add_toNat_eq (by rw [bv64_ushiftRight_toNat, bv64_shl51_and_bit51]; omega),
          bv64_ushiftRight_toNat, bv64_shl51_and_bit51]; omega
    · rw [bv64_add_toNat_eq (by rw [bv64_ushiftRight_toNat, bv64_shl51_and_bit51]; omega),
          bv64_ushiftRight_toNat, bv64_shl51_and_bit51]; omega
    · rw [bv64_add_toNat_eq (by rw [bv64_ushiftRight_toNat, bv64_shl51_and_bit51]; omega),
          bv64_ushiftRight_toNat, bv64_shl51_and_bit51]; omega
    · rw [bv64_add_toNat_eq (by rw [bv64_ushiftRight_toNat, bv64_shl51_and_bit51]; omega),
          bv64_ushiftRight_toNat, bv64_shl51_and_bit51]; omega
    · rw [bv64_add_toNat_eq (by rw [bv64_ushiftRight_toNat, bv64_shl51_and_bit51]; omega),
          bv64_ushiftRight_toNat, bv64_shl51_and_bit51]; omega
    · rw [bv64_add_toNat_eq (by rw [bv64_ushiftRight_toNat, bv64_shl51_and_bit51]; omega),
          bv64_ushiftRight_toNat, bv64_shl51_and_bit51]; omega
    · rw [bv64_ushiftRight_toNat]
  · have hpar : a0.toNat % 2 = 1 := by have := bv64_and_1 a0; rw [hone] at this; simpa using this.symm
    rw [hone, hpar]
    simp only [show ((0 : BitVec 64) - 1) >>> 12 = (4503599627370495 : BitVec 64) from by decide,
               show (4503599627370495 : BitVec 64) &&& (4503599601915979 : BitVec 64) = (4503599601915979 : BitVec 64) from by decide,
               show ((0 : BitVec 64) - 1) >>> 44 = (1048575 : BitVec 64) from by decide,
               Nat.one_mul]
    have hs0 : ((4503599601915979 : BitVec 64) + a0).toNat = a0.toNat + 4503599601915979 := by
      rw [bv64_add_toNat_eq (by simp [BitVec.toNat_ofNat]; omega)]; simp [BitVec.toNat_ofNat]; omega
    have hs1 : ((4503599627370495 : BitVec 64) + a1).toNat = a1.toNat + 4503599627370495 := by
      rw [bv64_add_toNat_eq (by simp [BitVec.toNat_ofNat]; omega)]; simp [BitVec.toNat_ofNat]; omega
    have hs2 : (a2 + (4503599627370495 : BitVec 64)).toNat = a2.toNat + 4503599627370495 := by
      rw [bv64_add_toNat_eq (by simp [BitVec.toNat_ofNat]; omega)]; simp [BitVec.toNat_ofNat]
    have hs3 : (a3 + (4503599627370495 : BitVec 64)).toNat = a3.toNat + 4503599627370495 := by
      rw [bv64_add_toNat_eq (by simp [BitVec.toNat_ofNat]; omega)]; simp [BitVec.toNat_ofNat]
    have hs4 : (a4 + (4503599627370495 : BitVec 64)).toNat = a4.toNat + 4503599627370495 := by
      rw [bv64_add_toNat_eq (by simp [BitVec.toNat_ofNat]; omega)]; simp [BitVec.toNat_ofNat]
    have hs5 : (a5 + (4503599627370495 : BitVec 64)).toNat = a5.toNat + 4503599627370495 := by
      rw [bv64_add_toNat_eq (by simp [BitVec.toNat_ofNat]; omega)]; simp [BitVec.toNat_ofNat]
    have hs6 : (a6 + (4503599627370495 : BitVec 64)).toNat = a6.toNat + 4503599627370495 := by
      rw [bv64_add_toNat_eq (by simp [BitVec.toNat_ofNat]; omega)]; simp [BitVec.toNat_ofNat]
    have hs7 : (a7 + (1048575 : BitVec 64)).toNat = a7.toNat + 1048575 := by
      rw [bv64_add_toNat_eq (by simp [BitVec.toNat_ofNat]; omega)]; simp [BitVec.toNat_ofNat]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [bv64_add_toNat_eq (by rw [bv64_ushiftRight_toNat, bv64_shl51_and_bit51, hs0, hs1]; omega),
          bv64_ushiftRight_toNat, bv64_shl51_and_bit51, hs0, hs1]
    · rw [bv64_add_toNat_eq (by rw [bv64_ushiftRight_toNat, bv64_shl51_and_bit51, hs1, hs2]; omega),
          bv64_ushiftRight_toNat, bv64_shl51_and_bit51, hs1, hs2]; omega
    · rw [bv64_add_toNat_eq (by rw [bv64_ushiftRight_toNat, bv64_shl51_and_bit51, hs2, hs3]; omega),
          bv64_ushiftRight_toNat, bv64_shl51_and_bit51, hs2, hs3]; omega
    · rw [bv64_add_toNat_eq (by rw [bv64_ushiftRight_toNat, bv64_shl51_and_bit51, hs3, hs4]; omega),
          bv64_ushiftRight_toNat, bv64_shl51_and_bit51, hs3, hs4]; omega
    · rw [bv64_add_toNat_eq (by rw [bv64_ushiftRight_toNat, bv64_shl51_and_bit51, hs4, hs5]; omega),
          bv64_ushiftRight_toNat, bv64_shl51_and_bit51, hs4, hs5]; omega
    · rw [bv64_add_toNat_eq (by rw [bv64_ushiftRight_toNat, bv64_shl51_and_bit51, hs5, hs6]; omega),
          bv64_ushiftRight_toNat, bv64_shl51_and_bit51, hs5, hs6]; omega
    · rw [bv64_add_toNat_eq (by rw [bv64_ushiftRight_toNat, bv64_shl51_and_bit51, hs6, hs7]; omega),
          bv64_ushiftRight_toNat, bv64_shl51_and_bit51, hs6, hs7]; omega
    · rw [bv64_ushiftRight_toNat, hs7]

private theorem bv64_or_eq_add_of_and_zero {x y : BitVec 64} (h : x &&& y = 0) :
    (x ||| y).toNat = x.toNat + y.toNat := by
  rw [← BitVec.add_eq_or_of_and_eq_zero x y h, BitVec.toNat_add_of_and_eq_zero h]

private theorem bv64_shl_or_lo {hi lo : BitVec 64} {k : Nat} (hk : k ≤ 64) (hlo : lo.toNat < 2 ^ k) :
    ((hi <<< k) ||| lo).toNat = lo.toNat + (hi.toNat % 2 ^ (64 - k)) * 2 ^ k := by
  have hand : (hi <<< k) &&& lo = 0 := by
    apply BitVec.eq_of_getElem_eq
    intro i hi_lt
    simp only [BitVec.getElem_and, BitVec.getElem_shiftLeft]
    by_cases hik : i < k
    · simp [hik]
    · have hlo_i : lo[i] = false := by
        rw [BitVec.getElem_eq_testBit_toNat]
        exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlo (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [hlo_i]
  rw [bv64_or_eq_add_of_and_zero hand, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  have hmod : (hi.toNat * 2 ^ k) % 2 ^ 64 = (hi.toNat % 2 ^ (64 - k)) * 2 ^ k := by
    have h64 : (2 : Nat) ^ 64 = 2 ^ (64 - k) * 2 ^ k := by rw [← Nat.pow_add, Nat.sub_add_cancel hk]
    rw [h64, Nat.mul_mod_mul_right]
  rw [hmod, Nat.add_comm]

private theorem bv64_lo_or_shl {hi lo : BitVec 64} {k : Nat} (hk : k ≤ 64) (hlo : lo.toNat < 2 ^ k) :
    (lo ||| (hi <<< k)).toNat = lo.toNat + (hi.toNat % 2 ^ (64 - k)) * 2 ^ k := by
  rw [BitVec.or_comm]; exact bv64_shl_or_lo hk hlo

private theorem bv64_shl_and_band_or_lo {hi lo : BitVec 64} {k : Nat} (hk : k ≤ 52)
    (hlo : lo.toNat < 2 ^ k) (mask : BitVec 64) (hmask : mask.toNat = 2 ^ 52 - 2 ^ k) :
    (((hi <<< k) &&& mask) ||| lo).toNat = lo.toNat + (hi.toNat % 2 ^ (52 - k)) * 2 ^ k := by
  have hband : ((hi <<< k) &&& mask).toNat = (hi.toNat % 2 ^ (52 - k)) * 2 ^ k := by
    rw [BitVec.toNat_and, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hmask]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.testBit_mod_two_pow]
    have hsub_tb : (2 ^ 52 - 2 ^ k).testBit i = (decide (k ≤ i) && decide (i < 52)) := by
      have hfact : 2 ^ 52 - 2 ^ k = (2 ^ (52 - k) - 1) * 2 ^ k := by
        rw [Nat.sub_mul, Nat.one_mul, ← Nat.pow_add, Nat.sub_add_cancel hk]
      rw [hfact, Nat.mul_comm, Nat.testBit_two_pow_mul]
      by_cases hki : k ≤ i
      · simp only [hki, decide_true, Bool.true_and, Nat.testBit_two_pow_sub_one]
        by_cases hi52 : i < 52 <;> simp <;> omega
      · simp [hki]
    rw [hsub_tb, Nat.mul_comm hi.toNat, Nat.mul_comm (hi.toNat % 2 ^ (52 - k)),
        Nat.testBit_two_pow_mul, Nat.testBit_two_pow_mul, Nat.testBit_mod_two_pow]
    by_cases hki : k ≤ i <;> by_cases hi52 : i < 52
    · have hi64 : i < 64 := by omega
      have hlt : i - k < 52 - k := by omega
      simp [hki, hi52, hi64, hlt]
    · have hge : ¬(i - k < 52 - k) := by omega
      simp [hki, hi52, hge]
    · simp [hki]
    · simp [hki]
  have hand : ((hi <<< k) &&& mask) &&& lo = 0 := by
    apply BitVec.eq_of_getElem_eq
    intro i hi_lt
    simp only [BitVec.getElem_and, BitVec.getElem_shiftLeft]
    by_cases hik : i < k
    · simp [hik]
    · have hlo_i : lo[i] = false := by
        rw [BitVec.getElem_eq_testBit_toNat]
        exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlo (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [hlo_i]
  rw [bv64_or_eq_add_of_and_zero hand, hband, Nat.add_comm]

/-- **Universal LLVM-IR Equivalence for `secp384k1_fe_to_storage`**:
    For ALL normalized `BitVec 64` limbs (`a0..a6 < 2^52`, `a7 < 2^20`), the compiled
    C90 LLVM IR `llvm_fe_to_storage` equals `Field8x52.toStorage` bit-for-bit! -/
theorem llvm_fe_to_storage_equiv (a0 a1 a2 a3 a4 a5 a6 a7 : BitVec 64)
    (h0 : a0.toNat < 2 ^ 52) (h1 : a1.toNat < 2 ^ 52) (h2 : a2.toNat < 2 ^ 52)
    (h3 : a3.toNat < 2 ^ 52) (h4 : a4.toNat < 2 ^ 52) (h5 : a5.toNat < 2 ^ 52)
    (h6 : a6.toNat < 2 ^ 52) (h7 : a7.toNat < 2 ^ 20) :
    let r := llvm_fe_to_storage a0 a1 a2 a3 a4 a5 a6 a7
    let spec := toStorage ⟨a0.toNat, a1.toNat, a2.toNat, a3.toNat, a4.toNat, a5.toNat, a6.toNat, a7.toNat⟩
    r.1.toNat = spec.s0 ∧ r.2.1.toNat = spec.s1 ∧ r.2.2.1.toNat = spec.s2 ∧
    r.2.2.2.1.toNat = spec.s3 ∧ r.2.2.2.2.1.toNat = spec.s4 ∧ r.2.2.2.2.2.toNat = spec.s5 := by
  unfold llvm_fe_to_storage toStorage
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact bv64_shl_or_lo (by decide) h0
  · rw [bv64_shl_or_lo (by decide) (by rw [bv64_ushiftRight_toNat]; omega), bv64_ushiftRight_toNat]
  · rw [bv64_shl_or_lo (by decide) (by rw [bv64_ushiftRight_toNat]; omega), bv64_ushiftRight_toNat]
  · rw [bv64_shl_or_lo (by decide) (by rw [bv64_ushiftRight_toNat]; omega), bv64_ushiftRight_toNat]
  · have h45 : ((a5 <<< 4) ||| (a4 >>> 48)).toNat = a4.toNat / 2 ^ 48 + a5.toNat * 2 ^ 4 := by
      rw [bv64_shl_or_lo (by decide) (by rw [bv64_ushiftRight_toNat]; omega), bv64_ushiftRight_toNat,
          Nat.mod_eq_of_lt (by omega)]
    rw [bv64_lo_or_shl (by decide) (by omega), h45]
  · rw [bv64_shl_or_lo (by decide) (by rw [bv64_ushiftRight_toNat]; omega), bv64_ushiftRight_toNat,
        Nat.mod_eq_of_lt (by omega)]

/-- **Universal LLVM-IR Equivalence for `secp384k1_fe_from_storage`**:
    For ALL 6 `BitVec 64` storage words `(a0..a5)`, the compiled C90 LLVM IR
    `llvm_fe_from_storage` equals `Field8x52.fromStorage` bit-for-bit! -/
theorem llvm_fe_from_storage_equiv (a0 a1 a2 a3 a4 a5 : BitVec 64) :
    let r := llvm_fe_from_storage a0 a1 a2 a3 a4 a5
    let spec := fromStorage ⟨a0.toNat, a1.toNat, a2.toNat, a3.toNat, a4.toNat, a5.toNat⟩
    r.1.toNat = spec.n0 ∧ r.2.1.toNat = spec.n1 ∧ r.2.2.1.toNat = spec.n2 ∧
    r.2.2.2.1.toNat = spec.n3 ∧ r.2.2.2.2.1.toNat = spec.n4 ∧ r.2.2.2.2.2.1.toNat = spec.n5 ∧
    r.2.2.2.2.2.2.1.toNat = spec.n6 ∧ r.2.2.2.2.2.2.2.toNat = spec.n7 := by
  unfold llvm_fe_from_storage fromStorage
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact bv64_and_m52 a0
  · rw [bv64_shl_and_band_or_lo (k := 12) (by decide) (by rw [bv64_ushiftRight_toNat]; have := a0.isLt; omega) _ rfl,
        bv64_ushiftRight_toNat]
  · rw [bv64_shl_and_band_or_lo (k := 24) (by decide) (by rw [bv64_ushiftRight_toNat]; have := a1.isLt; omega) _ rfl,
        bv64_ushiftRight_toNat]
  · rw [bv64_shl_and_band_or_lo (k := 36) (by decide) (by rw [bv64_ushiftRight_toNat]; have := a2.isLt; omega) _ rfl,
        bv64_ushiftRight_toNat]
  · rw [bv64_shl_and_band_or_lo (k := 48) (by decide) (by rw [bv64_ushiftRight_toNat]; have := a3.isLt; omega) _ rfl,
        bv64_ushiftRight_toNat]
  · rw [bv64_and_m52, bv64_ushiftRight_toNat]
  · rw [bv64_shl_and_band_or_lo (k := 8) (by decide) (by rw [bv64_ushiftRight_toNat]; have := a4.isLt; omega) _ rfl,
        bv64_ushiftRight_toNat]
  · exact bv64_ushiftRight_toNat a5 44

private theorem bv64_xor_allOnes (x : BitVec 64) :
    (x ^^^ (18446744073709551615 : BitVec 64)).toNat = 2 ^ 64 - 1 - x.toNat := by
  have h1 : (18446744073709551615 : BitVec 64) = BitVec.allOnes 64 := rfl
  rw [h1, BitVec.xor_allOnes, BitVec.toNat_not]

private theorem bv128_zext_toNat (x : BitVec 64) :
    (BitVec.zeroExtend 128 x).toNat = x.toNat := by
  simp only [BitVec.zeroExtend, BitVec.toNat_setWidth]
  have hx := x.isLt
  exact Nat.mod_eq_of_lt (by omega)

private theorem bv128_trunc_toNat (x : BitVec 128) :
    (BitVec.truncate 64 x).toNat = x.toNat % 2 ^ 64 := by
  simp [BitVec.truncate, BitVec.toNat_setWidth]

private theorem bv128_ushiftRight_toNat (x : BitVec 128) (k : Nat) :
    (x >>> k).toNat = x.toNat / 2 ^ k := by
  simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

private theorem bv128_add_toNat_eq {x y : BitVec 128} (h : x.toNat + y.toNat < 2 ^ 128) :
    (x + y).toNat = x.toNat + y.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]

private theorem bv64_or_eq_zero_iff (x y : BitVec 64) : x ||| y = 0 ↔ x = 0 ∧ y = 0 := by
  constructor
  · intro h
    constructor
    · apply BitVec.eq_of_getElem_eq
      intro i hi
      have hbi := congrArg (fun v : BitVec 64 => v[i]) h
      simp_all
    · apply BitVec.eq_of_getElem_eq
      intro i hi
      have hbi := congrArg (fun v : BitVec 64 => v[i]) h
      simp_all
  · rintro ⟨rfl, rfl⟩; rfl

/-- **Universal `i128` LLVM-IR Equivalence for `secp384k1_scalar_negate`**:
    For ALL valid 384-bit scalars `a = (a0..a5 : BitVec 64)` (`a.val < N`), the compiled
    C90 `i128` LLVM IR `llvm_scalar_negate` produces the EXACT same 6 limbs (bit-for-bit)
    as `Scalar6x64.negate`! -/
theorem llvm_scalar_negate_equiv (a0 a1 a2 a3 a4 a5 : BitVec 64)
    (hvalid : (⟨a0.toNat, a1.toNat, a2.toNat, a3.toNat, a4.toNat, a5.toNat⟩ : Scalar6x64.Scalar6x64).val < N) :
    let r := llvm_scalar_negate a0 a1 a2 a3 a4 a5
    let spec := Scalar6x64.negate ⟨a0.toNat, a1.toNat, a2.toNat, a3.toNat, a4.toNat, a5.toNat⟩
    r.1.toNat = spec.d0 ∧ r.2.1.toNat = spec.d1 ∧ r.2.2.1.toNat = spec.d2 ∧
    r.2.2.2.1.toNat = spec.d3 ∧ r.2.2.2.2.1.toNat = spec.d4 ∧ r.2.2.2.2.2.toNat = spec.d5 := by
  dsimp only [llvm_scalar_negate, Scalar6x64.negate]
  have ha0 := a0.isLt; have ha1 := a1.isLt; have ha2 := a2.isLt
  have ha3 := a3.isLt; have ha4 := a4.isLt; have ha5 := a5.isLt
  by_cases hzero : a0 = 0 ∧ a1 = 0 ∧ a2 = 0 ∧ a3 = 0 ∧ a4 = 0 ∧ a5 = 0
  · rcases hzero with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    decide
  · have hor_ne : ((((a1 ||| a0) ||| a2) ||| a3) ||| a4) ||| a5 ≠ 0 := by
      intro h
      simp only [bv64_or_eq_zero_iff] at h
      exact hzero ⟨h.1.1.1.1.2, h.1.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
    have hcond_llvm : ((((((a1 ||| a0) ||| a2) ||| a3) ||| a4) ||| a5) == (0 : BitVec 64)) = false :=
      beq_eq_false_iff_ne.mpr hor_ne
    have hcond_spec : (a0.toNat == 0 && a1.toNat == 0 && a2.toNat == 0 &&
                       a3.toNat == 0 && a4.toNat == 0 && a5.toNat == 0) = false := by
      cases hc : (a0.toNat == 0 && a1.toNat == 0 && a2.toNat == 0 &&
                  a3.toNat == 0 && a4.toNat == 0 && a5.toNat == 0)
      · rfl
      · simp only [Bool.and_eq_true, beq_iff_eq] at hc
        exfalso
        exact hzero ⟨BitVec.eq_of_toNat_eq hc.1.1.1.1.1, BitVec.eq_of_toNat_eq hc.1.1.1.1.2,
                     BitVec.eq_of_toNat_eq hc.1.1.1.2, BitVec.eq_of_toNat_eq hc.1.1.2,
                     BitVec.eq_of_toNat_eq hc.1.2, BitVec.eq_of_toNat_eq hc.2⟩
    simp only [hcond_llvm, hcond_spec, Bool.false_eq_true, ↓reduceIte, N0, N1, N2, N3, N4, N5]
    have ht0 : (BitVec.zeroExtend 128 (a0 ^^^ (18446744073709551615 : BitVec 64)) +
                (4286826267551798376 : BitVec 128)).toNat =
               (2 ^ 64 - 1 - a0.toNat) + (4286826267551798375 + 1) := by
      rw [bv128_add_toNat_eq (by rw [bv128_zext_toNat, bv64_xor_allOnes]; simp [BitVec.toNat_ofNat]; omega),
          bv128_zext_toNat, bv64_xor_allOnes]; simp [BitVec.toNat_ofNat]
    have ht1 : (BitVec.zeroExtend 128 (a1 ^^^ (18446744073709551615 : BitVec 64)) +
                (10261189386789368985 : BitVec 128) +
                (BitVec.zeroExtend 128 (a0 ^^^ (18446744073709551615 : BitVec 64)) +
                 (4286826267551798376 : BitVec 128)) >>> 64).toNat =
               ((2 ^ 64 - 1 - a0.toNat) + (4286826267551798375 + 1)) / 2 ^ 64 +
               (2 ^ 64 - 1 - a1.toNat) + 10261189386789368985 := by
      have ha : (BitVec.zeroExtend 128 (a1 ^^^ (18446744073709551615 : BitVec 64)) +
                 (10261189386789368985 : BitVec 128)).toNat =
                (2 ^ 64 - 1 - a1.toNat) + 10261189386789368985 := by
        rw [bv128_add_toNat_eq (by rw [bv128_zext_toNat, bv64_xor_allOnes]; simp [BitVec.toNat_ofNat]; omega),
            bv128_zext_toNat, bv64_xor_allOnes]; simp [BitVec.toNat_ofNat]
      rw [bv128_add_toNat_eq (by rw [ha, bv128_ushiftRight_toNat, ht0]; omega),
          ha, bv128_ushiftRight_toNat, ht0]; omega
    have ht2 : (BitVec.zeroExtend 128 (a2 ^^^ (18446744073709551615 : BitVec 64)) +
                (9720795983004400992 : BitVec 128) +
                (BitVec.zeroExtend 128 (a1 ^^^ (18446744073709551615 : BitVec 64)) +
                 (10261189386789368985 : BitVec 128) +
                 (BitVec.zeroExtend 128 (a0 ^^^ (18446744073709551615 : BitVec 64)) +
                  (4286826267551798376 : BitVec 128)) >>> 64) >>> 64).toNat =
               (((2 ^ 64 - 1 - a0.toNat) + (4286826267551798375 + 1)) / 2 ^ 64 +
                (2 ^ 64 - 1 - a1.toNat) + 10261189386789368985) / 2 ^ 64 +
               (2 ^ 64 - 1 - a2.toNat) + 9720795983004400992 := by
      have ha : (BitVec.zeroExtend 128 (a2 ^^^ (18446744073709551615 : BitVec 64)) +
                 (9720795983004400992 : BitVec 128)).toNat =
                (2 ^ 64 - 1 - a2.toNat) + 9720795983004400992 := by
        rw [bv128_add_toNat_eq (by rw [bv128_zext_toNat, bv64_xor_allOnes]; simp [BitVec.toNat_ofNat]; omega),
            bv128_zext_toNat, bv64_xor_allOnes]; simp [BitVec.toNat_ofNat]
      rw [bv128_add_toNat_eq (by rw [ha, bv128_ushiftRight_toNat, ht1]; omega),
          ha, bv128_ushiftRight_toNat, ht1]; omega
    have ht3 : (BitVec.zeroExtend 128 (a3 ^^^ (18446744073709551615 : BitVec 64)) +
                (18446744073709551614 : BitVec 128) +
                (BitVec.zeroExtend 128 (a2 ^^^ (18446744073709551615 : BitVec 64)) +
                 (9720795983004400992 : BitVec 128) +
                 (BitVec.zeroExtend 128 (a1 ^^^ (18446744073709551615 : BitVec 64)) +
                  (10261189386789368985 : BitVec 128) +
                  (BitVec.zeroExtend 128 (a0 ^^^ (18446744073709551615 : BitVec 64)) +
                   (4286826267551798376 : BitVec 128)) >>> 64) >>> 64) >>> 64).toNat =
               ((((2 ^ 64 - 1 - a0.toNat) + (4286826267551798375 + 1)) / 2 ^ 64 +
                 (2 ^ 64 - 1 - a1.toNat) + 10261189386789368985) / 2 ^ 64 +
                (2 ^ 64 - 1 - a2.toNat) + 9720795983004400992) / 2 ^ 64 +
               (2 ^ 64 - 1 - a3.toNat) + 18446744073709551614 := by
      have ha : (BitVec.zeroExtend 128 (a3 ^^^ (18446744073709551615 : BitVec 64)) +
                 (18446744073709551614 : BitVec 128)).toNat =
                (2 ^ 64 - 1 - a3.toNat) + 18446744073709551614 := by
        rw [bv128_add_toNat_eq (by rw [bv128_zext_toNat, bv64_xor_allOnes]; simp [BitVec.toNat_ofNat]; omega),
            bv128_zext_toNat, bv64_xor_allOnes]; simp [BitVec.toNat_ofNat]
      rw [bv128_add_toNat_eq (by rw [ha, bv128_ushiftRight_toNat, ht2]; omega),
          ha, bv128_ushiftRight_toNat, ht2]; omega
    have ht4 : (BitVec.zeroExtend 128 (a4 ^^^ (18446744073709551615 : BitVec 64)) +
                (18446744073709551615 : BitVec 128) +
                (BitVec.zeroExtend 128 (a3 ^^^ (18446744073709551615 : BitVec 64)) +
                 (18446744073709551614 : BitVec 128) +
                 (BitVec.zeroExtend 128 (a2 ^^^ (18446744073709551615 : BitVec 64)) +
                  (9720795983004400992 : BitVec 128) +
                  (BitVec.zeroExtend 128 (a1 ^^^ (18446744073709551615 : BitVec 64)) +
                   (10261189386789368985 : BitVec 128) +
                   (BitVec.zeroExtend 128 (a0 ^^^ (18446744073709551615 : BitVec 64)) +
                    (4286826267551798376 : BitVec 128)) >>> 64) >>> 64) >>> 64) >>> 64).toNat =
               (((((2 ^ 64 - 1 - a0.toNat) + (4286826267551798375 + 1)) / 2 ^ 64 +
                  (2 ^ 64 - 1 - a1.toNat) + 10261189386789368985) / 2 ^ 64 +
                 (2 ^ 64 - 1 - a2.toNat) + 9720795983004400992) / 2 ^ 64 +
                (2 ^ 64 - 1 - a3.toNat) + 18446744073709551614) / 2 ^ 64 +
               (2 ^ 64 - 1 - a4.toNat) + 18446744073709551615 := by
      have ha : (BitVec.zeroExtend 128 (a4 ^^^ (18446744073709551615 : BitVec 64)) +
                 (18446744073709551615 : BitVec 128)).toNat =
                (2 ^ 64 - 1 - a4.toNat) + 18446744073709551615 := by
        rw [bv128_add_toNat_eq (by rw [bv128_zext_toNat, bv64_xor_allOnes]; simp [BitVec.toNat_ofNat]; omega),
            bv128_zext_toNat, bv64_xor_allOnes]; simp [BitVec.toNat_ofNat]
      rw [bv128_add_toNat_eq (by rw [ha, bv128_ushiftRight_toNat, ht3]; omega),
          ha, bv128_ushiftRight_toNat, ht3]; omega
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [bv128_trunc_toNat, ht0]
    · rw [bv128_trunc_toNat, ht1]
    · rw [bv128_trunc_toNat, ht2]
    · rw [bv128_trunc_toNat, ht3]
    · rw [bv128_trunc_toNat, ht4]
    · rw [BitVec.toNat_add, BitVec.toNat_sub, bv128_trunc_toNat, bv128_ushiftRight_toNat, ht4]
      have hconst : (18446744073709551614 : BitVec 64).toNat = 18446744073709551614 := rfl
      rw [hconst]
      omega

private theorem bv64_fshl63_toNat (hi lo : BitVec 64) :
    ((hi <<< 63) ||| (lo >>> 1)).toNat = lo.toNat / 2 + (hi.toNat % 2) * 2 ^ 63 := by
  have hlo : (lo >>> 1).toNat < 2 ^ 63 := by
    rw [bv64_ushiftRight_toNat]; have := lo.isLt; omega
  rw [bv64_shl_or_lo (by decide) hlo, bv64_ushiftRight_toNat]

private theorem bv64_carry_add (x y : BitVec 64) :
    (if decide (x + y < x) = true then (1 : BitVec 64) else 0).toNat = (x.toNat + y.toNat) / 2 ^ 64 := by
  have hx := x.isLt; have hy := y.isLt
  by_cases hc : x.toNat + y.toNat < 2 ^ 64
  · have hsum : (x + y).toNat = x.toNat + y.toNat := bv64_add_toNat_eq hc
    have hnotlt : ¬(x + y < x) := by
      intro hlt; rw [BitVec.lt_def, hsum] at hlt; omega
    simp only [hnotlt, decide_false, Bool.false_eq_true, ↓reduceIte, show (0 : BitVec 64).toNat = 0 from rfl]
    omega
  · have hsum : (x + y).toNat = x.toNat + y.toNat - 2 ^ 64 := by
      rw [BitVec.toNat_add]; omega
    have hlt : x + y < x := by
      rw [BitVec.lt_def, hsum]; omega
    simp only [hlt, decide_true, ↓reduceIte, show (1 : BitVec 64).toNat = 1 from rfl]
    omega

private theorem bv128_carry_add (x y : BitVec 64) :
    (if decide (x + y < x) = true then (1 : BitVec 128) else 0).toNat = (x.toNat + y.toNat) / 2 ^ 64 := by
  have hx := x.isLt; have hy := y.isLt
  by_cases hc : x.toNat + y.toNat < 2 ^ 64
  · have hsum : (x + y).toNat = x.toNat + y.toNat := bv64_add_toNat_eq hc
    have hnotlt : ¬(x + y < x) := by
      intro hlt; rw [BitVec.lt_def, hsum] at hlt; omega
    simp only [hnotlt, decide_false, Bool.false_eq_true, ↓reduceIte, show (0 : BitVec 128).toNat = 0 from rfl]
    omega
  · have hsum : (x + y).toNat = x.toNat + y.toNat - 2 ^ 64 := by
      rw [BitVec.toNat_add]; omega
    have hlt : x + y < x := by
      rw [BitVec.lt_def, hsum]; omega
    simp only [hlt, decide_true, ↓reduceIte, show (1 : BitVec 128).toNat = 1 from rfl]
    omega

private theorem llvm_scalar_half_even (a0 a1 a2 a3 a4 a5 : BitVec 64)
    (h0 : a0 &&& (1 : BitVec 64) = 0) :
    llvm_scalar_half a0 a1 a2 a3 a4 a5 =
      ((a1 <<< 63) ||| (a0 >>> 1), (a2 <<< 63) ||| (a1 >>> 1),
       (a3 <<< 63) ||| (a2 >>> 1), (a4 <<< 63) ||| (a3 >>> 1),
       (a5 <<< 63) ||| (a4 >>> 1), a5 >>> 1) := by
  unfold llvm_scalar_half
  extract_lets v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 v32 v33 v34
               v35 v36 v37 v38 v39 v40 v41 v42 v43 v44 v45 v46 v47 v48 v49 v50 v51 v52
  have h15 : v15 = 0 := by dsimp only [v15, v14]; rw [h0]; rfl
  have h17 : v17 = 0 := by dsimp only [v17]; rw [h15]; exact BitVec.zero_and
  have h18 : v18 = v16 := by dsimp only [v18]; rw [h17]; exact BitVec.add_zero _
  have h19 : v19 = false := by dsimp only [v19]; rw [h18]; exact decide_eq_false (BitVec.lt_irrefl _)
  have h21 : v21 = 0 := by dsimp only [v21]; rw [h15]; exact BitVec.zero_and
  have h22 : v22 = 0 := by dsimp only [v22]; rw [h19]; rfl
  have h23 : v23 = 0 := by dsimp only [v23]; rw [h21, h22]; rfl
  have h24 : v24 = v20 := by dsimp only [v24]; rw [h23]; exact BitVec.zero_add _
  have h25 : v25 = false := by
    dsimp only [v25]; rw [h24, h23]
    exact decide_eq_false (by rw [BitVec.lt_def]; simp)
  have h26 : v26 = 0 := by dsimp only [v26]; rw [h25]; rfl
  have h29 : v29 = 0 := by dsimp only [v29]; rw [h15]; exact BitVec.zero_and
  have h30 : v30 = 0 := by dsimp only [v30]; rw [h29]; rfl
  have h31 : v31 = v28 := by dsimp only [v31]; rw [h30]; exact BitVec.add_zero _
  have h32 : v32 = v28 := by dsimp only [v32]; rw [h31, h26]; exact BitVec.add_zero _
  have htrunc : ∀ x : BitVec 64, BitVec.truncate 64 (BitVec.zeroExtend 128 x) = x := fun x =>
    BitVec.eq_of_toNat_eq (by rw [bv128_trunc_toNat, bv128_zext_toNat, Nat.mod_eq_of_lt x.isLt])
  have hshr : ∀ x : BitVec 64, BitVec.zeroExtend 128 x >>> 64 = 0 := fun x =>
    BitVec.eq_of_toNat_eq (by rw [bv128_ushiftRight_toNat, bv128_zext_toNat]; simp; have := x.isLt; omega)
  have h33 : v33 = v27 := by dsimp only [v33]; rw [h32]; exact htrunc v27
  have h34 : v34 = 0 := by dsimp only [v34]; rw [h32]; exact hshr v27
  have h37 : v37 = 0 := by dsimp only [v37]; rw [h15]; rfl
  have h38 : v38 = v36 := by dsimp only [v38]; rw [h37]; exact BitVec.add_zero _
  have h39 : v39 = v36 := by dsimp only [v39]; rw [h38, h34]; exact BitVec.add_zero _
  have h40 : v40 = v35 := by dsimp only [v40]; rw [h39]; exact htrunc v35
  have h41 : v41 = 0 := by dsimp only [v41]; rw [h39]; exact hshr v35
  have h44 : v44 = v43 := by dsimp only [v44]; rw [h37]; exact BitVec.add_zero _
  have h45 : v45 = v43 := by dsimp only [v45]; rw [h44, h41]; exact BitVec.add_zero _
  have h46 : v46 = v42 := by dsimp only [v46]; rw [h45]; exact htrunc v42
  have h47 : v47 = 0 := by dsimp only [v47]; rw [h45]; exact hshr v42
  have h48 : v48 = 0 := by dsimp only [v48]; rw [h47]; rfl
  have h50 : v50 = 0 := by dsimp only [v50]; rw [h15]; exact BitVec.zero_and
  have h51 : v51 = v49 := by dsimp only [v51]; rw [h50]; exact BitVec.add_zero _
  have h52 : v52 = v49 := by dsimp only [v52]; rw [h51, h48]; exact BitVec.add_zero _
  rw [h18, h24, h33, h40, h46, h52]

private theorem llvm_scalar_half_odd (a0 a1 a2 a3 a4 a5 : BitVec 64)
    (h1 : a0 &&& (1 : BitVec 64) = 1) :
    let t0 := (a0.toNat / 2 + a1.toNat % 2 * 2 ^ 63) + (11366785170630674995 + 1)
    let t1 := t0 / 2 ^ 64 + (a1.toNat / 2 + a2.toNat % 2 * 2 ^ 63) + 5130594693394684492
    let t2 := t1 / 2 ^ 64 + (a2.toNat / 2 + a3.toNat % 2 * 2 ^ 63) + 4860397991502200496
    let t3 := t2 / 2 ^ 64 + (a3.toNat / 2 + a4.toNat % 2 * 2 ^ 63) + 18446744073709551615
    let t4 := t3 / 2 ^ 64 + (a4.toNat / 2 + a5.toNat % 2 * 2 ^ 63) + 18446744073709551615
    (fun p : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 =>
      p.1.toNat = t0 % 2 ^ 64 ∧ p.2.1.toNat = t1 % 2 ^ 64 ∧
      p.2.2.1.toNat = t2 % 2 ^ 64 ∧ p.2.2.2.1.toNat = t3 % 2 ^ 64 ∧
      p.2.2.2.2.1.toNat = t4 % 2 ^ 64 ∧
      p.2.2.2.2.2.toNat = t4 / 2 ^ 64 + a5.toNat / 2 + 9223372036854775807)
      (llvm_scalar_half a0 a1 a2 a3 a4 a5) := by
  intro t0 t1 t2 t3 t4
  unfold llvm_scalar_half
  extract_lets v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 v32 v33 v34
               v35 v36 v37 v38 v39 v40 v41 v42 v43 v44 v45 v46 v47 v48 v49 v50 v51 v52
  dsimp only
  have h15 : v15 = BitVec.allOnes 64 := by dsimp only [v15, v14]; rw [h1]; rfl
  have h17 : v17 = (11366785170630674996 : BitVec 64) := by dsimp only [v17]; rw [h15]; exact BitVec.allOnes_and
  have h21 : v21 = (5130594693394684492 : BitVec 64) := by dsimp only [v21]; rw [h15]; exact BitVec.allOnes_and
  have h29 : v29 = (4860397991502200496 : BitVec 64) := by dsimp only [v29]; rw [h15]; exact BitVec.allOnes_and
  have h50 : v50 = (9223372036854775807 : BitVec 64) := by dsimp only [v50]; rw [h15]; exact BitVec.allOnes_and
  have hf0 : v16.toNat = a0.toNat / 2 + a1.toNat % 2 * 2 ^ 63 := bv64_fshl63_toNat a1 a0
  have hf1 : v20.toNat = a1.toNat / 2 + a2.toNat % 2 * 2 ^ 63 := bv64_fshl63_toNat a2 a1
  have hf2 : v27.toNat = a2.toNat / 2 + a3.toNat % 2 * 2 ^ 63 := bv64_fshl63_toNat a3 a2
  have hf3 : v35.toNat = a3.toNat / 2 + a4.toNat % 2 * 2 ^ 63 := bv64_fshl63_toNat a4 a3
  have hf4 : v42.toNat = a4.toNat / 2 + a5.toNat % 2 * 2 ^ 63 := bv64_fshl63_toNat a5 a4
  have h16lt := v16.isLt; have h20lt := v20.isLt; have h27lt := v27.isLt
  have h35lt := v35.isLt; have h42lt := v42.isLt; have ha5 := a5.isLt
  have hstep128 : ∀ (x y : BitVec 64) (c : BitVec 128), c.toNat ≤ 1 →
      (BitVec.zeroExtend 128 x + BitVec.zeroExtend 128 y + c).toNat = x.toNat + y.toNat + c.toNat := by
    intro x y c hc
    have hx := x.isLt; have hy := y.isLt
    have hxy : (BitVec.zeroExtend 128 x + BitVec.zeroExtend 128 y).toNat = x.toNat + y.toNat := by
      rw [bv128_add_toNat_eq (by rw [bv128_zext_toNat, bv128_zext_toNat]; omega),
          bv128_zext_toNat, bv128_zext_toNat]
    rw [bv128_add_toNat_eq (by rw [hxy]; omega), hxy]
  have ht0_lt : t0 < 2 * 2 ^ 64 := by dsimp only [t0]; omega
  have ht1_lt : t1 < 2 * 2 ^ 64 := by dsimp only [t1]; omega
  have ht2_lt : t2 < 2 * 2 ^ 64 := by dsimp only [t2]; omega
  have ht3_lt : t3 < 2 * 2 ^ 64 := by dsimp only [t3]; omega
  have ht4_lt : t4 < 2 * 2 ^ 64 := by dsimp only [t4]; omega
  have h18_eq : v18 = v16 + (11366785170630674996 : BitVec 64) := by dsimp only [v18]; rw [h17]
  have h18 : v18.toNat = t0 % 2 ^ 64 := by
    rw [h18_eq, BitVec.toNat_add, hf0]; dsimp only [t0]; simp [BitVec.toNat_ofNat]
  have h19_eq : v19 = decide (v16 + (11366785170630674996 : BitVec 64) < v16) := by
    dsimp only [v19]; rw [h18_eq]
  have h22 : v22.toNat = t0 / 2 ^ 64 := by
    dsimp only [v22]; simp only [h19_eq]
    rw [bv64_carry_add v16 (11366785170630674996 : BitVec 64), hf0]
    dsimp only [t0]; simp [BitVec.toNat_ofNat]
  have hand0 : (5130594693394684492 : BitVec 64) &&& v22 = 0 := by
    dsimp only [v22]; split
    · apply BitVec.eq_of_toNat_eq; rw [bv64_and_1]; rfl
    · exact BitVec.and_zero
  have h23_eq : v23 = (5130594693394684492 : BitVec 64) ||| v22 := by dsimp only [v23]; rw [h21]
  have h23 : v23.toNat = 5130594693394684492 + t0 / 2 ^ 64 := by
    rw [h23_eq, bv64_or_eq_add_of_and_zero hand0, h22]; rfl
  have h24 : v24.toNat = t1 % 2 ^ 64 := by
    dsimp only [v24]; rw [BitVec.toNat_add, h23, hf1]; apply congrArg (· % 2 ^ 64); dsimp only [t1]; omega
  have h26 : v26.toNat = t1 / 2 ^ 64 := by
    dsimp only [v26, v25, v24]; rw [bv128_carry_add, h23, hf1]; apply congrArg (· / 2 ^ 64); dsimp only [t1]; omega
  have h32 : v32.toNat = t2 := by
    dsimp only [v32, v31, v30, v28]; rw [h29, hstep128 _ _ _ (by rw [h26]; omega), hf2, h26]
    dsimp only [t2]; simp [BitVec.toNat_ofNat]; omega
  have h34 : v34.toNat = t2 / 2 ^ 64 := by dsimp only [v34]; rw [bv128_ushiftRight_toNat, h32]
  have h37_toNat : v15.toNat = 18446744073709551615 := by rw [h15]; rfl
  have h39 : v39.toNat = t3 := by
    dsimp only [v39, v38, v37, v36]; rw [hstep128 _ _ _ (by rw [h34]; omega), hf3, h37_toNat, h34]
    dsimp only [t3]; omega
  have h41 : v41.toNat = t3 / 2 ^ 64 := by dsimp only [v41]; rw [bv128_ushiftRight_toNat, h39]
  have h45 : v45.toNat = t4 := by
    dsimp only [v45, v44, v43, v37]; rw [hstep128 _ _ _ (by rw [h41]; omega), hf4, h37_toNat, h41]
    dsimp only [t4]; omega
  have h48 : v48.toNat = t4 / 2 ^ 64 := by
    dsimp only [v48, v47]; rw [bv128_trunc_toNat, bv128_ushiftRight_toNat, h45, Nat.mod_eq_of_lt (by omega)]
  refine ⟨h18, h24, ?_, ?_, ?_, ?_⟩
  · dsimp only [v33]; rw [bv128_trunc_toNat, h32]
  · dsimp only [v40]; rw [bv128_trunc_toNat, h39]
  · dsimp only [v46]; rw [bv128_trunc_toNat, h45]
  · dsimp only [v52, v51, v49]; rw [h50]
    have h5a : ((a5 >>> 1) + (9223372036854775807 : BitVec 64)).toNat = a5.toNat / 2 + 9223372036854775807 := by
      rw [bv64_add_toNat_eq (by rw [bv64_ushiftRight_toNat]; simp [BitVec.toNat_ofNat]; omega),
          bv64_ushiftRight_toNat]; simp [BitVec.toNat_ofNat]
    have hlt5 : ((a5 >>> 1) + (9223372036854775807 : BitVec 64)).toNat + v48.toNat < 2 ^ 64 := by
      rw [h5a, h48]; clear_value t0 t1 t2 t3 t4; omega
    rw [bv64_add_toNat_eq hlt5, h5a, h48]; clear_value t0 t1 t2 t3 t4; omega

private theorem half_limb_div64 {x y : Nat} (hx : x < 2 ^ 64) :
    (x / 2 + y % 2 * 2 ^ 63) / 2 ^ 64 = 0 := Nat.div_eq_of_lt (by omega)

private theorem half_limb_mod64 {x y : Nat} (hx : x < 2 ^ 64) :
    (x / 2 + y % 2 * 2 ^ 63) % 2 ^ 64 = x / 2 + y % 2 * 2 ^ 63 := Nat.mod_eq_of_lt (by omega)

private theorem scalar_half_even_spec (d0 d1 d2 d3 d4 d5 : Nat)
    (h0 : d0 < 2 ^ 64) (h1 : d1 < 2 ^ 64) (h2 : d2 < 2 ^ 64)
    (h3 : d3 < 2 ^ 64) (h4 : d4 < 2 ^ 64) (hpar : d0 % 2 = 0) :
    Scalar6x64.half ⟨d0, d1, d2, d3, d4, d5⟩ =
      ⟨d0 / 2 + d1 % 2 * 2 ^ 63, d1 / 2 + d2 % 2 * 2 ^ 63,
       d2 / 2 + d3 % 2 * 2 ^ 63, d3 / 2 + d4 % 2 * 2 ^ 63,
       d4 / 2 + d5 % 2 * 2 ^ 63, d5 / 2⟩ := by
  unfold Scalar6x64.half
  dsimp only
  rw [hpar]
  repeat rw [Nat.zero_mul]
  repeat rw [Nat.add_zero]
  rw [half_limb_div64 h0, Nat.zero_add,
      half_limb_div64 h1, Nat.zero_add,
      half_limb_div64 h2, Nat.zero_add,
      half_limb_div64 h3, Nat.zero_add,
      half_limb_div64 h4, Nat.zero_add,
      half_limb_mod64 h0, half_limb_mod64 h1, half_limb_mod64 h2,
      half_limb_mod64 h3, half_limb_mod64 h4]

/-- **Universal `i128` LLVM-IR Equivalence for `secp384k1_scalar_half`**:
    For ALL 384-bit scalars `a = (a0..a5 : BitVec 64)`, the compiled C90 `i128`
    LLVM IR `llvm_scalar_half` produces the EXACT same 6 limbs (bit-for-bit)
    as `Scalar6x64.half`! -/
theorem llvm_scalar_half_equiv (a0 a1 a2 a3 a4 a5 : BitVec 64) :
    let r := llvm_scalar_half a0 a1 a2 a3 a4 a5
    let spec := Scalar6x64.half ⟨a0.toNat, a1.toNat, a2.toNat, a3.toNat, a4.toNat, a5.toNat⟩
    r.1.toNat = spec.d0 ∧ r.2.1.toNat = spec.d1 ∧ r.2.2.1.toNat = spec.d2 ∧
    r.2.2.2.1.toNat = spec.d3 ∧ r.2.2.2.2.1.toNat = spec.d4 ∧ r.2.2.2.2.2.toNat = spec.d5 := by
  have ha0 := a0.isLt; have ha1 := a1.isLt; have ha2 := a2.isLt
  have ha3 := a3.isLt; have ha4 := a4.isLt
  have hbit : a0 &&& (1 : BitVec 64) = 0 ∨ a0 &&& (1 : BitVec 64) = 1 := by
    have h := bv64_and_1 a0
    by_cases hpar : a0.toNat % 2 = 0
    · left; apply BitVec.eq_of_toNat_eq; simp [hpar]
    · right; apply BitVec.eq_of_toNat_eq; simp; omega
  rcases hbit with hzero | hone
  · have hpar : a0.toNat % 2 = 0 := by have := bv64_and_1 a0; rw [hzero] at this; simpa using this.symm
    dsimp only
    rw [llvm_scalar_half_even a0 a1 a2 a3 a4 a5 hzero,
        scalar_half_even_spec _ _ _ _ _ _ ha0 ha1 ha2 ha3 ha4 hpar]
    exact ⟨bv64_fshl63_toNat a1 a0, bv64_fshl63_toNat a2 a1, bv64_fshl63_toNat a3 a2,
           bv64_fshl63_toNat a4 a3, bv64_fshl63_toNat a5 a4, bv64_ushiftRight_toNat a5 1⟩
  · have hpar : a0.toNat % 2 = 1 := by have := bv64_and_1 a0; rw [hone] at this; simpa using this.symm
    have hspec : Scalar6x64.half ⟨a0.toNat, a1.toNat, a2.toNat, a3.toNat, a4.toNat, a5.toNat⟩ =
        let t0 := a0.toNat / 2 + a1.toNat % 2 * 2 ^ 63 + (11366785170630674995 + 1)
        let t1 := t0 / 2 ^ 64 + (a1.toNat / 2 + a2.toNat % 2 * 2 ^ 63) + 5130594693394684492
        let t2 := t1 / 2 ^ 64 + (a2.toNat / 2 + a3.toNat % 2 * 2 ^ 63) + 4860397991502200496
        let t3 := t2 / 2 ^ 64 + (a3.toNat / 2 + a4.toNat % 2 * 2 ^ 63) + 18446744073709551615
        let t4 := t3 / 2 ^ 64 + (a4.toNat / 2 + a5.toNat % 2 * 2 ^ 63) + 18446744073709551615
        ⟨t0 % 2 ^ 64, t1 % 2 ^ 64, t2 % 2 ^ 64, t3 % 2 ^ 64, t4 % 2 ^ 64,
         t4 / 2 ^ 64 + a5.toNat / 2 + 9223372036854775807⟩ := by
      unfold Scalar6x64.half
      dsimp only
      rw [hpar]
      simp only [NH0, NH1, NH2, NH3, NH4, NH5, Nat.one_mul]
    dsimp only
    rw [hspec]
    exact llvm_scalar_half_odd a0 a1 a2 a3 a4 a5 hone

private theorem bv64_m52_getElem (i : Nat) (hi : i < 64) :
    (4503599627370495 : BitVec 64)[i] = decide (i < 52) := by
  rw [BitVec.getElem_eq_testBit_toNat]
  have hm : (4503599627370495 : BitVec 64).toNat = 2 ^ 52 - 1 := rfl
  rw [hm, Nat.testBit_two_pow_sub_one]

private theorem bv64_and6_m52_iff (x1 x2 x3 x4 x5 x6 : BitVec 64) :
    (((((x2 &&& x1) &&& x3) &&& x4) &&& (x5 &&& (4503599627370495 : BitVec 64))) &&& x6) =
      (4503599627370495 : BitVec 64) ↔
    (x1 &&& (4503599627370495 : BitVec 64)).toNat = 4503599627370495 ∧
    (x2 &&& (4503599627370495 : BitVec 64)).toNat = 4503599627370495 ∧
    (x3 &&& (4503599627370495 : BitVec 64)).toNat = 4503599627370495 ∧
    (x4 &&& (4503599627370495 : BitVec 64)).toNat = 4503599627370495 ∧
    (x5 &&& (4503599627370495 : BitVec 64)).toNat = 4503599627370495 ∧
    (x6 &&& (4503599627370495 : BitVec 64)).toNat = 4503599627370495 := by
  have heq : ∀ x : BitVec 64, (x &&& (4503599627370495 : BitVec 64)).toNat = 4503599627370495 ↔
      ∀ i (hi : i < 64), i < 52 → x[i] = true := by
    intro x
    constructor
    · intro h i hi h52
      have hbv : x &&& (4503599627370495 : BitVec 64) = (4503599627370495 : BitVec 64) :=
        BitVec.eq_of_toNat_eq h
      have hbi := congrArg (fun v : BitVec 64 => v[i]) hbv
      simp only [BitVec.getElem_and, bv64_m52_getElem i hi, h52, decide_true, Bool.and_true] at hbi
      exact hbi
    · intro h
      have hbv : x &&& (4503599627370495 : BitVec 64) = (4503599627370495 : BitVec 64) := by
        apply BitVec.eq_of_getElem_eq
        intro i hi
        simp only [BitVec.getElem_and, bv64_m52_getElem i hi]
        by_cases h52 : i < 52
        · simp [h52, h i hi h52]
        · simp [h52]
      exact congrArg BitVec.toNat hbv
  simp only [heq]
  constructor
  · intro h
    have hall : ∀ i (hi : i < 64), i < 52 →
        x2[i] = true ∧ x1[i] = true ∧ x3[i] = true ∧ x4[i] = true ∧ x5[i] = true ∧ x6[i] = true := by
      intro i hi h52
      have hbi := congrArg (fun v : BitVec 64 => v[i]) h
      simp only [BitVec.getElem_and, bv64_m52_getElem i hi, h52, decide_true, Bool.and_true,
                 Bool.and_eq_true] at hbi
      exact ⟨hbi.1.1.1.1.1, hbi.1.1.1.1.2, hbi.1.1.1.2, hbi.1.1.2, hbi.1.2, hbi.2⟩
    exact ⟨fun i hi h52 => (hall i hi h52).2.1,
           fun i hi h52 => (hall i hi h52).1,
           fun i hi h52 => (hall i hi h52).2.2.1,
           fun i hi h52 => (hall i hi h52).2.2.2.1,
           fun i hi h52 => (hall i hi h52).2.2.2.2.1,
           fun i hi h52 => (hall i hi h52).2.2.2.2.2⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    apply BitVec.eq_of_getElem_eq
    intro i hi
    simp only [BitVec.getElem_and, bv64_m52_getElem i hi]
    by_cases h52 : i < 52
    · simp [h52, h1 i hi h52, h2 i hi h52, h3 i hi h52, h4 i hi h52, h5 i hi h52, h6 i hi h52]
    · simp [h52]

private theorem fe_norm_s1_lt {a prev m : Nat} (hm : m ≤ 32)
    (ha : a ≤ 4503599627370495 * (2 * m)) (hp : prev < 2 ^ 60) :
    a + prev / 2 ^ 52 < 2 ^ 60 := by omega

private theorem fe_norm_s1_lt64 {a prev m : Nat} (hm : m ≤ 32)
    (ha : a ≤ 4503599627370495 * (2 * m)) (hp : prev < 2 ^ 60) :
    prev / 2 ^ 52 + a < 2 ^ 64 := by omega

private theorem fe_norm_s3_lt {a prev : Nat}
    (ha : a ≤ 4503599627370495) (hp : prev < 2 ^ 53) :
    a + prev / 2 ^ 52 < 2 ^ 53 := by omega

private theorem fe_norm_s3_lt64 {a prev : Nat}
    (ha : a ≤ 4503599627370495) (hp : prev < 2 ^ 53) :
    prev / 2 ^ 52 + a < 2 ^ 64 := by omega

private theorem llvm_fe_normalize_aux (a0 a1 a2 a3 a4 a5 a6 a7 : BitVec 64) {m : Nat} (hm : m ≤ 32)
    (hb : (⟨a0.toNat, a1.toNat, a2.toNat, a3.toNat, a4.toNat, a5.toNat, a6.toNat, a7.toNat⟩ : Fe8x52).Bounded m) :
    let spec := normalize ⟨a0.toNat, a1.toNat, a2.toNat, a3.toNat, a4.toNat, a5.toNat, a6.toNat, a7.toNat⟩
    (fun p : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 =>
      p.1.toNat = spec.n0 ∧ p.2.1.toNat = spec.n1 ∧ p.2.2.1.toNat = spec.n2 ∧
      p.2.2.2.1.toNat = spec.n3 ∧ p.2.2.2.2.1.toNat = spec.n4 ∧ p.2.2.2.2.2.1.toNat = spec.n5 ∧
      p.2.2.2.2.2.2.1.toNat = spec.n6 ∧ p.2.2.2.2.2.2.2.toNat = spec.n7)
      (llvm_fe_normalize a0 a1 a2 a3 a4 a5 a6 a7) := by
  have hb' := hb
  rcases hb with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  have hwb := normalizeWeak_bounds hm hb'
  dsimp only [Fe8x52.Bounded, M52, M20] at h0 h1 h2 h3 h4 h5 h6 h7 hwb
  intro spec
  unfold llvm_fe_normalize
  extract_lets v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 v32 v33 v34 v35
               v36 v37 v38 v39 v40 v41 v42 v43 v44 v45 v46 v47 v48 v49 v50 v51 v52 v53 v54 v55
               v56 v57 v58 v59 v60 v61 v62 v63 v64 v65 v66 v67 v68 v69 v70 v71 v72 v73 v74 v75 v76 v77 v78 v79
  dsimp only
  -- Stage 1: v18..v46 = normalizeWeak (O(1)-per-step helper bounds, zero omega blowup)
  have hv18 : v18.toNat = a7.toNat / 2 ^ 20 := bv64_ushiftRight_toNat a7 20
  have hv19 : v19.toNat = a7.toNat % 2 ^ 20 := bv64_and_m20 a7
  have hv20 : v20.toNat = a7.toNat / 2 ^ 20 * 25454517 := by
    dsimp only [v20]
    rw [bv64_mul_toNat_eq (by rw [hv18]; simp [BitVec.toNat_ofNat]; omega), hv18]
    simp [BitVec.toNat_ofNat]
  have hv21 : v21.toNat = a0.toNat + a7.toNat / 2 ^ 20 * 25454517 := by
    dsimp only [v21]; rw [bv64_add_toNat_eq (by rw [hv20]; omega), hv20, Nat.add_comm]
  have hv21_lt : v21.toNat < 2 ^ 60 := by rw [hv21]; omega
  have hv22 : v22.toNat = v21.toNat / 2 ^ 52 := bv64_ushiftRight_toNat v21 52
  have hv23 : v23.toNat = a1.toNat + v21.toNat / 2 ^ 52 := by
    dsimp only [v23]; rw [bv64_add_toNat_eq (by rw [hv22]; exact fe_norm_s1_lt64 hm h1 hv21_lt), hv22, Nat.add_comm]
  have hv23_lt : v23.toNat < 2 ^ 60 := by rw [hv23]; exact fe_norm_s1_lt hm h1 hv21_lt
  have hv24 : v24.toNat = v21.toNat % 2 ^ 52 := bv64_and_m52 v21
  have hv25 : v25.toNat = v23.toNat / 2 ^ 52 := bv64_ushiftRight_toNat v23 52
  have hv26 : v26.toNat = a2.toNat + v23.toNat / 2 ^ 52 := by
    dsimp only [v26]; rw [bv64_add_toNat_eq (by rw [hv25]; exact fe_norm_s1_lt64 hm h2 hv23_lt), hv25, Nat.add_comm]
  have hv26_lt : v26.toNat < 2 ^ 60 := by rw [hv26]; exact fe_norm_s1_lt hm h2 hv23_lt
  have hv27 : v27.toNat = v23.toNat % 2 ^ 52 := bv64_and_m52 v23
  have hv28 : v28.toNat = v26.toNat / 2 ^ 52 := bv64_ushiftRight_toNat v26 52
  have hv29 : v29.toNat = a3.toNat + v26.toNat / 2 ^ 52 := by
    dsimp only [v29]; rw [bv64_add_toNat_eq (by rw [hv28]; exact fe_norm_s1_lt64 hm h3 hv26_lt), hv28, Nat.add_comm]
  have hv29_lt : v29.toNat < 2 ^ 60 := by rw [hv29]; exact fe_norm_s1_lt hm h3 hv26_lt
  have hv30 : v30.toNat = v26.toNat % 2 ^ 52 := bv64_and_m52 v26
  have hv32 : v32.toNat = v29.toNat / 2 ^ 52 := bv64_ushiftRight_toNat v29 52
  have hv33 : v33.toNat = a4.toNat + v29.toNat / 2 ^ 52 := by
    dsimp only [v33]; rw [bv64_add_toNat_eq (by rw [hv32]; exact fe_norm_s1_lt64 hm h4 hv29_lt), hv32, Nat.add_comm]
  have hv33_lt : v33.toNat < 2 ^ 60 := by rw [hv33]; exact fe_norm_s1_lt hm h4 hv29_lt
  have hv34 : v34.toNat = v29.toNat % 2 ^ 52 := bv64_and_m52 v29
  have hv36 : v36.toNat = v33.toNat / 2 ^ 52 := bv64_ushiftRight_toNat v33 52
  have hv37 : v37.toNat = a5.toNat + v33.toNat / 2 ^ 52 := by
    dsimp only [v37]; rw [bv64_add_toNat_eq (by rw [hv36]; exact fe_norm_s1_lt64 hm h5 hv33_lt), hv36, Nat.add_comm]
  have hv37_lt : v37.toNat < 2 ^ 60 := by rw [hv37]; exact fe_norm_s1_lt hm h5 hv33_lt
  have hv38 : v38.toNat = v33.toNat % 2 ^ 52 := bv64_and_m52 v33
  have hv40 : v40.toNat = v37.toNat / 2 ^ 52 := bv64_ushiftRight_toNat v37 52
  have hv41 : v41.toNat = a6.toNat + v37.toNat / 2 ^ 52 := by
    dsimp only [v41]; rw [bv64_add_toNat_eq (by rw [hv40]; exact fe_norm_s1_lt64 hm h6 hv37_lt), hv40, Nat.add_comm]
  have hv41_lt : v41.toNat < 2 ^ 60 := by rw [hv41]; exact fe_norm_s1_lt hm h6 hv37_lt
  have hv42 : v42.toNat = v37.toNat % 2 ^ 52 := bv64_and_m52 v37
  have hv44 : v44.toNat = v41.toNat / 2 ^ 52 := bv64_ushiftRight_toNat v41 52
  have hv45_lt64 : v44.toNat + v19.toNat < 2 ^ 64 := by
    rw [hv44, hv19]
    have h41d : v41.toNat / 2 ^ 52 < 2 ^ 8 := Nat.div_lt_of_lt_mul hv41_lt
    have ha7m : a7.toNat % 2 ^ 20 < 2 ^ 20 := Nat.mod_lt _ (by decide)
    omega
  have hv45 : v45.toNat = a7.toNat % 2 ^ 20 + v41.toNat / 2 ^ 52 := by
    dsimp only [v45]; rw [bv64_add_toNat_eq hv45_lt64, hv44, hv19, Nat.add_comm]
  have hv46 : v46.toNat = v41.toNat % 2 ^ 52 := bv64_and_m52 v41
  -- Connect to w := normalizeWeak
  let w := normalizeWeak ⟨a0.toNat, a1.toNat, a2.toNat, a3.toNat, a4.toNat, a5.toNat, a6.toNat, a7.toNat⟩
  have hw_def : w = normalizeWeak ⟨a0.toNat, a1.toNat, a2.toNat, a3.toNat, a4.toNat, a5.toNat, a6.toNat, a7.toNat⟩ := rfl
  have hw_eq : w.n0 = v24.toNat ∧ w.n1 = v27.toNat ∧ w.n2 = v30.toNat ∧ w.n3 = v34.toNat ∧
               w.n4 = v38.toNat ∧ w.n5 = v42.toNat ∧ w.n6 = v46.toNat ∧ w.n7 = v45.toNat := by
    rw [hw_def]; unfold normalizeWeak; dsimp only [C0]
    refine ⟨by rw [hv24, hv21], by rw [hv27, hv23, hv21], by rw [hv30, hv26, hv23, hv21],
            by rw [hv34, hv29, hv26, hv23, hv21], by rw [hv38, hv33, hv29, hv26, hv23, hv21],
            by rw [hv42, hv37, hv33, hv29, hv26, hv23, hv21],
            by rw [hv46, hv41, hv37, hv33, hv29, hv26, hv23, hv21],
            by rw [hv45, hv41, hv37, hv33, hv29, hv26, hv23, hv21]⟩
  rcases hw_eq with ⟨hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7⟩
  have hw7_tight : v45.toNat ≤ 1048575 + 65 := by rw [← hw7]; exact hwb.2.2.2.2.2.2.2.1
  -- Stage 2: v55 = x (0 or 1) matching Field8x52.normalize
  have hv48 : v48.toNat = v45.toNat / 2 ^ 20 := bv64_ushiftRight_toNat v45 20
  have hv48_le : v48.toNat ≤ 1 := by omega
  have hv49 : v49 = (v45.toNat == 1048575) := by
    dsimp only [v49]
    by_cases he : v45.toNat = 1048575
    · have hbv : v45 = (1048575 : BitVec 64) := BitVec.eq_of_toNat_eq he
      rw [hbv]; rfl
    · have hbv : v45 ≠ (1048575 : BitVec 64) := fun h => he (congrArg BitVec.toNat h)
      rw [beq_eq_false_iff_ne.mpr hbv, beq_eq_false_iff_ne.mpr he]
  have hv50 : v50 = ((v27.toNat == 4503599627370495) && (v30.toNat == 4503599627370495) &&
                     (v34.toNat == 4503599627370495) && (v38.toNat == 4503599627370495) &&
                     (v42.toNat == 4503599627370495) && (v46.toNat == 4503599627370495)) := by
    dsimp only [v50]
    have hiff := bv64_and6_m52_iff v23 v26 v29 v33 v37 v41
    change (v47 == (4503599627370495 : BitVec 64)) = _
    by_cases h : v47 = (4503599627370495 : BitVec 64)
    · have hr := hiff.mp h
      rw [h]
      dsimp only [v27, v30, v34, v38, v42, v46]
      rw [hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2]
      rfl
    · have hne : ¬((v27.toNat = 4503599627370495) ∧ (v30.toNat = 4503599627370495) ∧
                   (v34.toNat = 4503599627370495) ∧ (v38.toNat = 4503599627370495) ∧
                   (v42.toNat = 4503599627370495) ∧ (v46.toNat = 4503599627370495)) := fun hr => h (hiff.mpr hr)
      rw [beq_eq_false_iff_ne.mpr h]
      symm
      rw [Bool.eq_false_iff]
      intro hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      exact hne ⟨hc.1.1.1.1.1, hc.1.1.1.1.2, hc.1.1.1.2, hc.1.1.2, hc.1.2, hc.2⟩
  have hv52 : v52 = decide (v24.toNat ≥ 4503599601915979) := by
    dsimp only [v52]
    have hc : (4503599601915978 : BitVec 64).toNat = 4503599601915978 := rfl
    by_cases h : v24.toNat ≥ 4503599601915979
    · have hlt : (4503599601915978 : BitVec 64) < v24 := by rw [BitVec.lt_def, hc]; omega
      rw [decide_eq_true hlt, decide_eq_true h]
    · have hlt : ¬((4503599601915978 : BitVec 64) < v24) := by rw [BitVec.lt_def, hc]; omega
      rw [decide_eq_false hlt, decide_eq_false h]
  let x : Nat := if ((w.n7 / 2 ^ 20 != 0) ||
      ((w.n7 == M20) && (w.n1 == M52) && (w.n2 == M52) &&
       (w.n3 == M52) && (w.n4 == M52) && (w.n5 == M52) && (w.n6 == M52) && (w.n0 >= P0))) then 1 else 0
  have hx_def : x = if ((w.n7 / 2 ^ 20 != 0) ||
      ((w.n7 == M20) && (w.n1 == M52) && (w.n2 == M52) &&
       (w.n3 == M52) && (w.n4 == M52) && (w.n5 == M52) && (w.n6 == M52) && (w.n0 >= P0))) then 1 else 0 := rfl
  have hv55 : v55.toNat = x := by
    dsimp only [v55, v54, v53, v51]
    simp only [hv49, hv50, hv52, hx_def, hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, M20, M52, P0]
    by_cases hhi : v45.toNat / 2 ^ 20 = 1
    · have hv48_1 : v48 = (1 : BitVec 64) := BitVec.eq_of_toNat_eq (by rw [hv48, hhi]; rfl)
      have hne : (v45.toNat == 1048575) = false := beq_eq_false_iff_ne.mpr (by omega)
      rw [hv48_1, hne, hhi]
      simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      rfl
    · have hv48_0 : v48 = (0 : BitVec 64) := BitVec.eq_of_toNat_eq (by rw [hv48]; simp; omega)
      have h0 : v45.toNat / 2 ^ 20 = 0 := by omega
      rw [hv48_0, h0]
      simp only [bne_self_eq_false, Bool.false_or]
      have hcomm : ∀ (b0 b1 b2 b3 b4 b5 b6 b7 : Bool),
          (b0 && (((((b1 && b2) && b3) && b4) && b5 && b6) && b7)) =
          (((((((b7 && b1) && b2) && b3) && b4) && b5) && b6) && b0) := by
        intro b0 b1 b2 b3 b4 b5 b6 b7
        cases b0 <;> cases b7 <;> simp [Bool.and_assoc]
      rw [hcomm]
      split <;> rfl
  have hx_le : x ≤ 1 := by rw [hx_def]; split <;> omega
  -- Stage 3: v56..v79 = normalizeStep w x (O(1)-per-step helper bounds, zero omega blowup)
  have hw0_le : w.n0 ≤ 4503599627370495 := hwb.1
  have hw1_le : w.n1 ≤ 4503599627370495 := hwb.2.1
  have hw2_le : w.n2 ≤ 4503599627370495 := hwb.2.2.1
  have hw3_le : w.n3 ≤ 4503599627370495 := hwb.2.2.2.1
  have hw4_le : w.n4 ≤ 4503599627370495 := hwb.2.2.2.2.1
  have hw5_le : w.n5 ≤ 4503599627370495 := hwb.2.2.2.2.2.1
  have hw6_le : w.n6 ≤ 4503599627370495 := hwb.2.2.2.2.2.2.1
  have hv56 : v56.toNat = x * 25454517 := by
    dsimp only [v56]
    rw [bv64_mul_toNat_eq (by rw [hv55]; simp [BitVec.toNat_ofNat]; exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hx_le) (by decide)), hv55]
    simp [BitVec.toNat_ofNat]
  have hv57_lt64 : v56.toNat + v24.toNat < 2 ^ 64 := by
    rw [hv56, ← hw0]
    exact Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.mul_le_mul_right _ hx_le) hw0_le) (by decide)
  have hv57 : v57.toNat = w.n0 + x * 25454517 := by
    dsimp only [v57]; rw [bv64_add_toNat_eq hv57_lt64, hv56, hw0, Nat.add_comm]
  have hv57_lt : v57.toNat < 2 ^ 53 := by
    rw [hv57]
    exact Nat.lt_of_le_of_lt (Nat.add_le_add hw0_le (Nat.mul_le_mul_right _ hx_le)) (by decide)
  have hv58 : v58.toNat = v57.toNat / 2 ^ 52 := bv64_ushiftRight_toNat v57 52
  have hv59 : v59.toNat = w.n1 + v57.toNat / 2 ^ 52 := by
    dsimp only [v59]; rw [bv64_add_toNat_eq (by rw [hv58, ← hw1]; exact fe_norm_s3_lt64 hw1_le hv57_lt), hv58, hw1, Nat.add_comm]
  have hv59_lt : v59.toNat < 2 ^ 53 := by rw [hv59]; exact fe_norm_s3_lt hw1_le hv57_lt
  have hv61 : v61.toNat = v59.toNat / 2 ^ 52 := bv64_ushiftRight_toNat v59 52
  have hv62 : v62.toNat = w.n2 + v59.toNat / 2 ^ 52 := by
    dsimp only [v62]; rw [bv64_add_toNat_eq (by rw [hv61, ← hw2]; exact fe_norm_s3_lt64 hw2_le hv59_lt), hv61, hw2, Nat.add_comm]
  have hv62_lt : v62.toNat < 2 ^ 53 := by rw [hv62]; exact fe_norm_s3_lt hw2_le hv59_lt
  have hv64 : v64.toNat = v62.toNat / 2 ^ 52 := bv64_ushiftRight_toNat v62 52
  have hv65 : v65.toNat = w.n3 + v62.toNat / 2 ^ 52 := by
    dsimp only [v65]; rw [bv64_add_toNat_eq (by rw [hv64, ← hw3]; exact fe_norm_s3_lt64 hw3_le hv62_lt), hv64, hw3, Nat.add_comm]
  have hv65_lt : v65.toNat < 2 ^ 53 := by rw [hv65]; exact fe_norm_s3_lt hw3_le hv62_lt
  have hv67 : v67.toNat = v65.toNat / 2 ^ 52 := bv64_ushiftRight_toNat v65 52
  have hv68 : v68.toNat = w.n4 + v65.toNat / 2 ^ 52 := by
    dsimp only [v68]; rw [bv64_add_toNat_eq (by rw [hv67, ← hw4]; exact fe_norm_s3_lt64 hw4_le hv65_lt), hv67, hw4, Nat.add_comm]
  have hv68_lt : v68.toNat < 2 ^ 53 := by rw [hv68]; exact fe_norm_s3_lt hw4_le hv65_lt
  have hv70 : v70.toNat = v68.toNat / 2 ^ 52 := bv64_ushiftRight_toNat v68 52
  have hv71 : v71.toNat = w.n5 + v68.toNat / 2 ^ 52 := by
    dsimp only [v71]; rw [bv64_add_toNat_eq (by rw [hv70, ← hw5]; exact fe_norm_s3_lt64 hw5_le hv68_lt), hv70, hw5, Nat.add_comm]
  have hv71_lt : v71.toNat < 2 ^ 53 := by rw [hv71]; exact fe_norm_s3_lt hw5_le hv68_lt
  have hv73 : v73.toNat = v71.toNat / 2 ^ 52 := bv64_ushiftRight_toNat v71 52
  have hv74 : v74.toNat = w.n6 + v71.toNat / 2 ^ 52 := by
    dsimp only [v74]; rw [bv64_add_toNat_eq (by rw [hv73, ← hw6]; exact fe_norm_s3_lt64 hw6_le hv71_lt), hv73, hw6, Nat.add_comm]
  have hv74_lt : v74.toNat < 2 ^ 53 := by rw [hv74]; exact fe_norm_s3_lt hw6_le hv71_lt
  have hv76 : v76.toNat = v74.toNat / 2 ^ 52 := bv64_ushiftRight_toNat v74 52
  have hv77_lt64 : v76.toNat + v45.toNat < 2 ^ 64 := by
    rw [hv76]
    have h74d : v74.toNat / 2 ^ 52 < 2 := Nat.div_lt_of_lt_mul hv74_lt
    exact Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.le_of_lt h74d) hw7_tight) (by decide)
  have hv77 : v77.toNat = w.n7 + v74.toNat / 2 ^ 52 := by
    dsimp only [v77]; rw [bv64_add_toNat_eq hv77_lt64, hv76, hw7, Nat.add_comm]
  have hspec_eq : spec = normalizeStep w x := rfl
  rw [hspec_eq]
  unfold normalizeStep
  dsimp only [C0]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [v60]; rw [bv64_and_m52, hv57]
  · dsimp only [v63]; rw [bv64_and_m52, hv59, hv57]
  · dsimp only [v66]; rw [bv64_and_m52, hv62, hv59, hv57]
  · dsimp only [v69]; rw [bv64_and_m52, hv65, hv62, hv59, hv57]
  · dsimp only [v72]; rw [bv64_and_m52, hv68, hv65, hv62, hv59, hv57]
  · dsimp only [v75]; rw [bv64_and_m52, hv71, hv68, hv65, hv62, hv59, hv57]
  · dsimp only [v78]; rw [bv64_and_m52, hv74, hv71, hv68, hv65, hv62, hv59, hv57]
  · dsimp only [v79]; rw [bv64_and_m20, hv77, hv74, hv71, hv68, hv65, hv62, hv59, hv57]

/-- **Universal LLVM-IR Equivalence for `secp384k1_fe_impl_normalize`**:
    For ALL `BitVec 64` field elements bounded by magnitude `m ≤ 32`, the compiled
    C90 LLVM IR `llvm_fe_normalize` produces the EXACT same canonical normalized
    8 limbs (bit-for-bit) as `Field8x52.normalize`! -/
theorem llvm_fe_normalize_equiv (a0 a1 a2 a3 a4 a5 a6 a7 : BitVec 64) {m : Nat} (hm : m ≤ 32)
    (hb : (⟨a0.toNat, a1.toNat, a2.toNat, a3.toNat, a4.toNat, a5.toNat, a6.toNat, a7.toNat⟩ : Fe8x52).Bounded m) :
    let r := llvm_fe_normalize a0 a1 a2 a3 a4 a5 a6 a7
    let spec := normalize ⟨a0.toNat, a1.toNat, a2.toNat, a3.toNat, a4.toNat, a5.toNat, a6.toNat, a7.toNat⟩
    r.1.toNat = spec.n0 ∧ r.2.1.toNat = spec.n1 ∧ r.2.2.1.toNat = spec.n2 ∧
    r.2.2.2.1.toNat = spec.n3 ∧ r.2.2.2.2.1.toNat = spec.n4 ∧ r.2.2.2.2.2.1.toNat = spec.n5 ∧
    r.2.2.2.2.2.2.1.toNat = spec.n6 ∧ r.2.2.2.2.2.2.2.toNat = spec.n7 :=
  llvm_fe_normalize_aux a0 a1 a2 a3 a4 a5 a6 a7 hm hb

end Secp384k1.LlvmEquiv
"""

    OUT_LEAN.write_text(header + "\n".join(defs) + proofs)
    print(f"Generated {OUT_LEAN} ({len(KERNELS)} LLVM-IR kernels translated)")


if __name__ == "__main__":
    generate()
