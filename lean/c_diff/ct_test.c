/*
 * Constant-Time Verification Harness (Valgrind / ctgrind / MSan)
 * for libsecp384k1 formally verified primitives.
 *
 * Marks secret inputs as undefined via `SECP384K1_CHECKMEM_UNDEFINE`
 * (which maps to `VALGRIND_MAKE_MEM_UNDEFINED` under `-DVALGRIND` or
 * `__msan_allocated_memory` under `-fsanitize=memory`), executes each
 * constant-time primitive, declassifies only public outputs via
 * `SECP384K1_CHECKMEM_DEFINE`, and asserts algebraic correctness.
 *
 * Under `valgrind --error-exitcode=1`, any secret-dependent branch or
 * secret-dependent memory access triggers an immediate failure.
 */

#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

#include "secp384k1.c"

static void fill_bytes(unsigned char out[48], unsigned char seed) {
    int i;
    for (i = 0; i < 48; i++) {
        out[i] = (unsigned char)((seed * 37u + (unsigned)i * 17u + 11u) & 0xffu);
    }
    out[0] &= 0x7fu; /* ensure < P and < N */
}

static void ct_test_field(void) {
    unsigned char raw_a[48], raw_b[48];
    secp384k1_fe a, b, inv, prod, one, neg, half, tmp;
    int flag;

    fill_bytes(raw_a, 1);
    fill_bytes(raw_b, 2);

    secp384k1_fe_set_b48_mod(&a, raw_a);
    secp384k1_fe_set_b48_mod(&b, raw_b);
    secp384k1_fe_set_int(&one, 1);

    /* Taint field elements and cmov flag as secret */
    flag = 1;
    SECP384K1_CHECKMEM_UNDEFINE(&a, sizeof(a));
    SECP384K1_CHECKMEM_UNDEFINE(&b, sizeof(b));
    SECP384K1_CHECKMEM_UNDEFINE(&flag, sizeof(flag));

    /* Constant-time field arithmetic */
    secp384k1_fe_mul(&prod, &a, &b);
    secp384k1_fe_sqr(&tmp, &a);
    secp384k1_fe_negate(&neg, &a, 1);
    secp384k1_fe_add(&neg, &a);
    secp384k1_fe_normalize(&neg);
    half = a;
    secp384k1_fe_half(&half);
    secp384k1_fe_cmov(&tmp, &b, flag);

    /* Constant-time safegcd field inversion: a * inv == 1 (mod P) */
    secp384k1_fe_inv(&inv, &a);
    secp384k1_fe_mul(&prod, &a, &inv);
    secp384k1_fe_normalize(&prod);

    /* Declassify outputs and verify algebraic correctness */
    SECP384K1_CHECKMEM_DEFINE(&neg, sizeof(neg));
    SECP384K1_CHECKMEM_DEFINE(&prod, sizeof(prod));
    SECP384K1_CHECKMEM_DEFINE(&half, sizeof(half));
    SECP384K1_CHECKMEM_DEFINE(&tmp, sizeof(tmp));

    if (!secp384k1_fe_is_zero(&neg)) {
        fprintf(stderr, "CT FAIL: fe_negate + fe_add != 0\n");
        exit(1);
    }
    if (!secp384k1_fe_equal(&prod, &one)) {
        fprintf(stderr, "CT FAIL: fe_inv * a != 1\n");
        exit(1);
    }
}

static void ct_test_scalar(void) {
    unsigned char raw_k[48], raw_m[48];
    secp384k1_scalar k, m, inv, prod, sum, neg, half, r1, r2;
    int overflow = 0, flag = 1;

    fill_bytes(raw_k, 3);
    fill_bytes(raw_m, 4);
    secp384k1_scalar_set_b48(&k, raw_k, &overflow);
    secp384k1_scalar_set_b48(&m, raw_m, &overflow);

    /* Taint scalars as secret */
    SECP384K1_CHECKMEM_UNDEFINE(&k, sizeof(k));
    SECP384K1_CHECKMEM_UNDEFINE(&m, sizeof(m));
    SECP384K1_CHECKMEM_UNDEFINE(&flag, sizeof(flag));

    /* Constant-time scalar arithmetic */
    (void)secp384k1_scalar_add(&sum, &k, &m);
    secp384k1_scalar_negate(&neg, &k);
    (void)secp384k1_scalar_add(&neg, &neg, &k);
    secp384k1_scalar_half(&half, &k);
    secp384k1_scalar_cmov(&sum, &m, flag);
    secp384k1_scalar_split_lambda(&r1, &r2, &k);

    /* Constant-time safegcd scalar inversion: k * inv == 1 (mod N) */
    secp384k1_scalar_inverse(&inv, &k);
    secp384k1_scalar_mul(&prod, &k, &inv);

    /* Declassify outputs and verify algebraic correctness */
    SECP384K1_CHECKMEM_DEFINE(&neg, sizeof(neg));
    SECP384K1_CHECKMEM_DEFINE(&prod, sizeof(prod));
    SECP384K1_CHECKMEM_DEFINE(&r1, sizeof(r1));
    SECP384K1_CHECKMEM_DEFINE(&r2, sizeof(r2));
    SECP384K1_CHECKMEM_DEFINE(&half, sizeof(half));
    SECP384K1_CHECKMEM_DEFINE(&sum, sizeof(sum));

    if (!secp384k1_scalar_is_zero(&neg)) {
        fprintf(stderr, "CT FAIL: scalar_negate + scalar_add != 0\n");
        exit(1);
    }
    if (!secp384k1_scalar_is_one(&prod)) {
        fprintf(stderr, "CT FAIL: scalar_inverse * k != 1\n");
        exit(1);
    }
}

static void ct_test_group_and_ecdsa(secp384k1_context *ctx) {
    unsigned char raw_sk[48], raw_msg[48], raw_nonce[48], raw_blind[48];
    secp384k1_scalar sk, msg, nonce, sigr, sigs;
    secp384k1_ge pk, g_aff;
    secp384k1_gej rj, aj;
    int overflow = 0, ret = 0, ok = 0;

    fill_bytes(raw_sk, 5);
    fill_bytes(raw_msg, 6);
    fill_bytes(raw_nonce, 7);
    fill_bytes(raw_blind, 8);

    secp384k1_scalar_set_b48(&sk, raw_sk, &overflow);
    secp384k1_scalar_set_b48(&msg, raw_msg, &overflow);
    secp384k1_scalar_set_b48(&nonce, raw_nonce, &overflow);

    /* Re-blind ecmult_gen context with tainted secret seed */
    SECP384K1_CHECKMEM_UNDEFINE(raw_blind, sizeof(raw_blind));
    secp384k1_ecmult_gen_blind(&ctx->ecmult_gen_ctx, &ctx->hash_ctx, raw_blind);

    /* Constant-time ecmult_gen with tainted secret key */
    SECP384K1_CHECKMEM_UNDEFINE(&sk, sizeof(sk));
    secp384k1_ecmult_gen_ge(&ctx->ecmult_gen_ctx, &pk, &sk);

    /* Constant-time Brier-Joye gej_add_ge and gej_double on tainted point */
    secp384k1_gej_set_ge(&aj, &pk);
    g_aff = secp384k1_ge_const_g;
    secp384k1_gej_add_ge(&rj, &aj, &g_aff);
    secp384k1_gej_double(&rj, &rj);

    /* Constant-time ECDSA sign with tainted secret key and tainted nonce */
    SECP384K1_CHECKMEM_UNDEFINE(&nonce, sizeof(nonce));
    ret = secp384k1_ecdsa_sig_sign(&ctx->ecmult_gen_ctx, &sigr, &sigs, &sk, &msg, &nonce, NULL);

    /* Declassify public key, signature, and return status */
    SECP384K1_CHECKMEM_DEFINE(&pk, sizeof(pk));
    SECP384K1_CHECKMEM_DEFINE(&rj, sizeof(rj));
    SECP384K1_CHECKMEM_DEFINE(&sigr, sizeof(sigr));
    SECP384K1_CHECKMEM_DEFINE(&sigs, sizeof(sigs));
    SECP384K1_CHECKMEM_DEFINE(&ret, sizeof(ret));

    if (!ret) {
        fprintf(stderr, "CT FAIL: ecdsa_sig_sign returned 0\n");
        exit(1);
    }

    ok = secp384k1_ecdsa_sig_verify(&sigr, &sigs, &pk, &msg);
    if (!ok) {
        fprintf(stderr, "CT FAIL: ecdsa_sig_verify failed on CT-signed signature\n");
        exit(1);
    }
}

int main(void) {
    secp384k1_context *ctx = secp384k1_context_create(SECP384K1_CONTEXT_NONE);
    if (!ctx) {
        fprintf(stderr, "CT FAIL: context_create failed\n");
        return 1;
    }

    ct_test_field();
    ct_test_scalar();
    ct_test_group_and_ecdsa(ctx);

    secp384k1_context_destroy(ctx);
    printf("CT PASS: field, scalar, group, ecmult_gen, ecdsa_sign (checkmem_running=%d)\n",
           SECP384K1_CHECKMEM_RUNNING());
    return 0;
}
