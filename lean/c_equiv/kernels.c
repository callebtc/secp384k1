/*
 * Non-static entry points for LLVM-IR symbolic equivalence verification.
 * Compiled with `clang -O1 -S -emit-llvm -fno-vectorize -fno-slp-vectorize`
 * and translated directly from SSA LLVM IR into Lean 4 BitVec64 theorems
 * proving universal bit-for-bit equivalence against `Field8x52` / `Scalar6x64`.
 */

#include <stdint.h>
#include <stddef.h>

#define SECP384K1_WIDEMUL_INT128 1
#include "secp384k1.c"

void kernel_fe_normalize_weak(uint64_t *r, const uint64_t *a) {
    secp384k1_fe x;
    int i;
    for (i = 0; i < 8; i++) x.n[i] = a[i];
    secp384k1_fe_impl_normalize_weak(&x);
    for (i = 0; i < 8; i++) r[i] = x.n[i];
}

void kernel_fe_negate_m1(uint64_t *r, const uint64_t *a) {
    secp384k1_fe x, out;
    int i;
    for (i = 0; i < 8; i++) x.n[i] = a[i];
    secp384k1_fe_impl_negate_unchecked(&out, &x, 1);
    for (i = 0; i < 8; i++) r[i] = out.n[i];
}

void kernel_fe_add(uint64_t *r, const uint64_t *a, const uint64_t *b) {
    secp384k1_fe x, y;
    int i;
    for (i = 0; i < 8; i++) { x.n[i] = a[i]; y.n[i] = b[i]; }
    secp384k1_fe_impl_add(&x, &y);
    for (i = 0; i < 8; i++) r[i] = x.n[i];
}

void kernel_fe_half(uint64_t *r, const uint64_t *a) {
    secp384k1_fe x;
    int i;
    for (i = 0; i < 8; i++) x.n[i] = a[i];
    secp384k1_fe_impl_half(&x);
    for (i = 0; i < 8; i++) r[i] = x.n[i];
}

void kernel_fe_to_storage(uint64_t *r, const uint64_t *a) {
    secp384k1_fe x;
    secp384k1_fe_storage s;
    int i;
    for (i = 0; i < 8; i++) x.n[i] = a[i];
    secp384k1_fe_impl_to_storage(&s, &x);
    for (i = 0; i < 6; i++) r[i] = s.n[i];
}

void kernel_fe_from_storage(uint64_t *r, const uint64_t *a) {
    secp384k1_fe x;
    secp384k1_fe_storage s;
    int i;
    for (i = 0; i < 6; i++) s.n[i] = a[i];
    secp384k1_fe_impl_from_storage(&x, &s);
    for (i = 0; i < 8; i++) r[i] = x.n[i];
}

void kernel_scalar_negate(uint64_t *r, const uint64_t *a) {
    secp384k1_scalar x, out;
    int i;
    for (i = 0; i < 6; i++) x.d[i] = a[i];
    secp384k1_scalar_negate(&out, &x);
    for (i = 0; i < 6; i++) r[i] = out.d[i];
}

void kernel_scalar_half(uint64_t *r, const uint64_t *a) {
    secp384k1_scalar x, out;
    int i;
    for (i = 0; i < 6; i++) x.d[i] = a[i];
    secp384k1_scalar_half(&out, &x);
    for (i = 0; i < 6; i++) r[i] = out.d[i];
}

void kernel_fe_normalize(uint64_t *r, const uint64_t *a) {
    secp384k1_fe x;
    int i;
    for (i = 0; i < 8; i++) x.n[i] = a[i];
    secp384k1_fe_impl_normalize(&x);
    for (i = 0; i < 8; i++) r[i] = x.n[i];
}

void kernel_scalar_add(uint64_t *r, const uint64_t *a, const uint64_t *b) {
    secp384k1_scalar x, y, out;
    int i;
    for (i = 0; i < 6; i++) { x.d[i] = a[i]; y.d[i] = b[i]; }
    (void)secp384k1_scalar_add(&out, &x, &y);
    for (i = 0; i < 6; i++) r[i] = out.d[i];
}

void kernel_fe_mul_inner(uint64_t *r, const uint64_t *a, const uint64_t *b) {
    uint64_t x[8], y[8], out[8];
    int i;
    for (i = 0; i < 8; i++) { x[i] = a[i]; y[i] = b[i]; }
    secp384k1_fe_mul_inner(out, x, y);
    for (i = 0; i < 8; i++) r[i] = out[i];
}

void kernel_fe_sqr_inner(uint64_t *r, const uint64_t *a) {
    uint64_t x[8], out[8];
    int i;
    for (i = 0; i < 8; i++) x[i] = a[i];
    secp384k1_fe_sqr_inner(out, x);
    for (i = 0; i < 8; i++) r[i] = out[i];
}

void kernel_modinv64_update_fg_62(uint64_t *r, const uint64_t *f_in, const uint64_t *g_in, const uint64_t *t_in) {
    secp384k1_modinv64_signed62 f, g;
    secp384k1_modinv64_trans2x2 t;
    int i;
    for (i = 0; i < 7; i++) { f.v[i] = (int64_t)f_in[i]; g.v[i] = (int64_t)g_in[i]; }
    t.u = (int64_t)t_in[0]; t.v = (int64_t)t_in[1];
    t.q = (int64_t)t_in[2]; t.r = (int64_t)t_in[3];
    secp384k1_modinv64_update_fg_62(&f, &g, &t);
    for (i = 0; i < 7; i++) r[i] = (uint64_t)f.v[i];
    for (i = 0; i < 7; i++) r[7 + i] = (uint64_t)g.v[i];
}

void kernel_modinv64_update_de_62_fe(uint64_t *r, const uint64_t *d_in, const uint64_t *e_in, const uint64_t *t_in) {
    secp384k1_modinv64_signed62 d, e;
    secp384k1_modinv64_trans2x2 t;
    int i;
    for (i = 0; i < 7; i++) { d.v[i] = (int64_t)d_in[i]; e.v[i] = (int64_t)e_in[i]; }
    t.u = (int64_t)t_in[0]; t.v = (int64_t)t_in[1];
    t.q = (int64_t)t_in[2]; t.r = (int64_t)t_in[3];
    secp384k1_modinv64_update_de_62(&d, &e, &t, &secp384k1_const_modinfo_fe);
    for (i = 0; i < 7; i++) r[i] = (uint64_t)d.v[i];
    for (i = 0; i < 7; i++) r[7 + i] = (uint64_t)e.v[i];
}
