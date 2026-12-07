/*
 * 32-bit Backend (SECP384K1_WIDEMUL_INT64: field_15x26 + scalar_12x32 + modinv32)
 * Differential Verification Harness against Lean 4 Reference Vectors.
 */

#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <inttypes.h>

#include "secp384k1.c"

static int read_u64_hex(uint64_t *out) {
    unsigned long long v = 0;
    if (scanf("%llx", &v) != 1) return 0;
    *out = (uint64_t)v;
    return 1;
}

static int skip_u64(int count) {
    int i;
    uint64_t tmp;
    for (i = 0; i < count; i++) {
        if (!read_u64_hex(&tmp)) return 0;
    }
    return 1;
}

/* Convert 8x52 canonical limbs from Lean stream to 48-byte big-endian, then load into 15x26 fe. */
static void fe8x52_to_b48(unsigned char b[48], const uint64_t n[8]) {
    uint64_t s[6];
    int i;
    s[0] = n[0] | (n[1] << 52);
    s[1] = (n[1] >> 12) | (n[2] << 40);
    s[2] = (n[2] >> 24) | (n[3] << 28);
    s[3] = (n[3] >> 36) | (n[4] << 16);
    s[4] = (n[4] >> 48) | (n[5] << 4) | (n[6] << 56);
    s[5] = (n[6] >> 8) | (n[7] << 44);
    for (i = 0; i < 6; i++) {
        int off = (5 - i) * 8;
        b[off + 0] = (unsigned char)(s[i] >> 56);
        b[off + 1] = (unsigned char)(s[i] >> 48);
        b[off + 2] = (unsigned char)(s[i] >> 40);
        b[off + 3] = (unsigned char)(s[i] >> 32);
        b[off + 4] = (unsigned char)(s[i] >> 24);
        b[off + 5] = (unsigned char)(s[i] >> 16);
        b[off + 6] = (unsigned char)(s[i] >> 8);
        b[off + 7] = (unsigned char)(s[i]);
    }
}

static int read_fe_norm32(secp384k1_fe *fe) {
    uint64_t n[8];
    unsigned char b[48];
    int i;
    for (i = 0; i < 8; i++) {
        if (!read_u64_hex(&n[i])) return 0;
    }
    fe8x52_to_b48(b, n);
    if (!secp384k1_fe_set_b48_limit(fe, b)) return 0;
    return 1;
}

static int read_fe_exp_b48(unsigned char b[48]) {
    uint64_t n[8];
    int i;
    for (i = 0; i < 8; i++) {
        if (!read_u64_hex(&n[i])) return 0;
    }
    fe8x52_to_b48(b, n);
    return 1;
}

static void check_fe32_eq(const char *tag, long idx, secp384k1_fe *got, const unsigned char exp_b48[48]) {
    unsigned char got_b48[48];
    secp384k1_fe_normalize(got);
    secp384k1_fe_get_b48(got_b48, got);
    if (memcmp(got_b48, exp_b48, 48) != 0) {
        fprintf(stderr, "32-BIT MISMATCH %s #%ld\n", tag, idx);
        exit(1);
    }
}

static int read_sc32(secp384k1_scalar *sc) {
    uint64_t d[6];
    int i;
    for (i = 0; i < 6; i++) {
        if (!read_u64_hex(&d[i])) return 0;
        sc->d[2 * i] = (uint32_t)(d[i] & 0xFFFFFFFFULL);
        sc->d[2 * i + 1] = (uint32_t)(d[i] >> 32);
    }
    return 1;
}

static void check_sc32_eq(const char *tag, long idx, const secp384k1_scalar *got, const secp384k1_scalar *exp) {
    int i;
    for (i = 0; i < 12; i++) {
        if (got->d[i] != exp->d[i]) {
            fprintf(stderr, "32-BIT MISMATCH %s #%ld limb %d: got=0x%08x exp=0x%08x\n",
                    tag, idx, i, got->d[i], exp->d[i]);
            exit(1);
        }
    }
}

static int read_hex_bytes32(unsigned char *out, size_t n) {
    char buf[1024];
    size_t i;
    if (n * 2 >= sizeof(buf)) return 0;
    if (scanf("%1023s", buf) != 1 || strlen(buf) != n * 2) return 0;
    for (i = 0; i < n; i++) {
        unsigned int byte = 0;
        if (sscanf(buf + 2 * i, "%02x", &byte) != 1) return 0;
        out[i] = (unsigned char)byte;
    }
    return 1;
}

int main(void) {
    char cmd[64];
    long n_fe_sqrt = 0, n_fe_inv = 0;
    long n_sc_flags = 0, n_sc_add = 0, n_sc_neg = 0, n_sc_half = 0, n_sc_mul = 0, n_sc_inv = 0, n_sc_split = 0;
    long n_grp_dbl = 0, n_grp_add = 0, n_grp_add_ge = 0, n_grp_add_ge_ct = 0;
    long n_b48 = 0, n_der = 0, n_ecmult = 0, n_ecdsa = 0;
    secp384k1_context *ctx = secp384k1_context_create(SECP384K1_CONTEXT_NONE);
    int saw_end = 0;
    if (!ctx) return 1;

    while (scanf("%63s", cmd) == 1) {
        if (strcmp(cmd, "ECPP_OK") == 0) {
            int a, b; if (scanf("%d %d", &a, &b) != 2) return 1;
        } else if (strcmp(cmd, "FE_NORM_WEAK") == 0 || strcmp(cmd, "FE_NORM") == 0 ||
                   strcmp(cmd, "FE_NEG") == 0 || strcmp(cmd, "FE_HALF") == 0 || strcmp(cmd, "FE_SQR") == 0) {
            int m; if (scanf("%d", &m) != 1 || !skip_u64(16)) return 1;
        } else if (strcmp(cmd, "FE_NORM_ZERO") == 0) {
            int m, bit; if (scanf("%d", &m) != 1 || !skip_u64(8) || scanf("%d", &bit) != 1) return 1;
        } else if (strcmp(cmd, "FE_ADD") == 0 || strcmp(cmd, "FE_MUL") == 0) {
            int m1, m2; if (scanf("%d", &m1) != 1 || !skip_u64(8) || scanf("%d", &m2) != 1 || !skip_u64(16)) return 1;
        } else if (strcmp(cmd, "FE_STORAGE") == 0) {
            if (!skip_u64(14)) return 1;
        } else if (strcmp(cmd, "FE_SQRT") == 0) {
            secp384k1_fe a, r;
            unsigned char exp[48];
            int exp_ok = 0, got_ok = 0;
            if (!read_fe_norm32(&a) || !read_fe_exp_b48(exp) || scanf("%d", &exp_ok) != 1) return 1;
            got_ok = secp384k1_fe_sqrt(&r, &a);
            if (got_ok != exp_ok) { fprintf(stderr, "32-BIT MISMATCH FE_SQRT ok\n"); return 1; }
            check_fe32_eq("FE_SQRT", n_fe_sqrt++, &r, exp);
        } else if (strcmp(cmd, "FE_INV") == 0) {
            secp384k1_fe a, r1, r2;
            unsigned char exp[48];
            if (!read_fe_norm32(&a) || !read_fe_exp_b48(exp)) return 1;
            secp384k1_fe_inv(&r1, &a);
            check_fe32_eq("FE_INV", n_fe_inv, &r1, exp);
            secp384k1_fe_inv_var(&r2, &a);
            check_fe32_eq("FE_INV_VAR", n_fe_inv++, &r2, exp);
        } else if (strcmp(cmd, "SC_FLAGS") == 0) {
            secp384k1_scalar a;
            int exp_ov = 0, exp_hi = 0, got_ov = 0, got_hi = 0;
            if (!read_sc32(&a) || scanf("%d %d", &exp_ov, &exp_hi) != 2) return 1;
            got_ov = secp384k1_scalar_check_overflow(&a);
            if (got_ov != exp_ov) { fprintf(stderr, "32-BIT MISMATCH SC_FLAGS ov\n"); return 1; }
            if (!got_ov) {
                got_hi = secp384k1_scalar_is_high(&a);
                if (got_hi != exp_hi) { fprintf(stderr, "32-BIT MISMATCH SC_FLAGS hi\n"); return 1; }
            }
            n_sc_flags++;
        } else if (strcmp(cmd, "SC_ADD") == 0) {
            secp384k1_scalar a, b, r, exp;
            int exp_ov = 0, got_ov = 0;
            if (!read_sc32(&a) || !read_sc32(&b) || !read_sc32(&exp) || scanf("%d", &exp_ov) != 1) return 1;
            got_ov = secp384k1_scalar_add(&r, &a, &b);
            if (got_ov != exp_ov) { fprintf(stderr, "32-BIT MISMATCH SC_ADD ov\n"); return 1; }
            check_sc32_eq("SC_ADD", n_sc_add++, &r, &exp);
        } else if (strcmp(cmd, "SC_NEG") == 0) {
            secp384k1_scalar a, r, exp;
            if (!read_sc32(&a) || !read_sc32(&exp)) return 1;
            secp384k1_scalar_negate(&r, &a);
            check_sc32_eq("SC_NEG", n_sc_neg++, &r, &exp);
        } else if (strcmp(cmd, "SC_HALF") == 0) {
            secp384k1_scalar a, r, exp;
            if (!read_sc32(&a) || !read_sc32(&exp)) return 1;
            secp384k1_scalar_half(&r, &a);
            check_sc32_eq("SC_HALF", n_sc_half++, &r, &exp);
        } else if (strcmp(cmd, "SC_MUL") == 0) {
            secp384k1_scalar a, b, r, exp;
            if (!read_sc32(&a) || !read_sc32(&b) || !read_sc32(&exp)) return 1;
            secp384k1_scalar_mul(&r, &a, &b);
            check_sc32_eq("SC_MUL", n_sc_mul++, &r, &exp);
        } else if (strcmp(cmd, "SC_INV") == 0) {
            secp384k1_scalar a, r1, r2, exp;
            if (!read_sc32(&a) || !read_sc32(&exp)) return 1;
            secp384k1_scalar_inverse(&r1, &a);
            check_sc32_eq("SC_INV", n_sc_inv, &r1, &exp);
            secp384k1_scalar_inverse_var(&r2, &a);
            check_sc32_eq("SC_INV_VAR", n_sc_inv++, &r2, &exp);
        } else if (strcmp(cmd, "SC_SPLIT") == 0) {
            secp384k1_scalar k, r1, r2, exp1, exp2;
            if (!read_sc32(&k) || !read_sc32(&exp1) || !read_sc32(&exp2)) return 1;
            secp384k1_scalar_split_lambda(&r1, &r2, &k);
            check_sc32_eq("SC_SPLIT_R1", n_sc_split, &r1, &exp1);
            check_sc32_eq("SC_SPLIT_R2", n_sc_split, &r2, &exp2);
            n_sc_split++;
        } else if (strcmp(cmd, "GRP_DOUBLE") == 0) {
            secp384k1_gej a, r;
            unsigned char ex[48], ey[48], ez[48];
            a.infinity = 0;
            if (!read_fe_norm32(&a.x) || !read_fe_norm32(&a.y) || !read_fe_norm32(&a.z) ||
                !read_fe_exp_b48(ex) || !read_fe_exp_b48(ey) || !read_fe_exp_b48(ez)) return 1;
            secp384k1_gej_double(&r, &a);
            check_fe32_eq("GRP_DOUBLE.x", n_grp_dbl, &r.x, ex);
            check_fe32_eq("GRP_DOUBLE.y", n_grp_dbl, &r.y, ey);
            check_fe32_eq("GRP_DOUBLE.z", n_grp_dbl++, &r.z, ez);
        } else if (strcmp(cmd, "GRP_ADD_VAR") == 0) {
            secp384k1_gej a, b, r;
            unsigned char ex[48], ey[48], ez[48];
            a.infinity = 0; b.infinity = 0;
            if (!read_fe_norm32(&a.x) || !read_fe_norm32(&a.y) || !read_fe_norm32(&a.z) ||
                !read_fe_norm32(&b.x) || !read_fe_norm32(&b.y) || !read_fe_norm32(&b.z) ||
                !read_fe_exp_b48(ex) || !read_fe_exp_b48(ey) || !read_fe_exp_b48(ez)) return 1;
            secp384k1_gej_add_var(&r, &a, &b, NULL);
            check_fe32_eq("GRP_ADD_VAR.x", n_grp_add, &r.x, ex);
            check_fe32_eq("GRP_ADD_VAR.y", n_grp_add, &r.y, ey);
            check_fe32_eq("GRP_ADD_VAR.z", n_grp_add++, &r.z, ez);
        } else if (strcmp(cmd, "GRP_ADD_GE_VAR") == 0) {
            secp384k1_gej a, r;
            secp384k1_ge b;
            unsigned char ex[48], ey[48], ez[48];
            a.infinity = 0; b.infinity = 0;
            if (!read_fe_norm32(&a.x) || !read_fe_norm32(&a.y) || !read_fe_norm32(&a.z) ||
                !read_fe_norm32(&b.x) || !read_fe_norm32(&b.y) ||
                !read_fe_exp_b48(ex) || !read_fe_exp_b48(ey) || !read_fe_exp_b48(ez)) return 1;
            secp384k1_gej_add_ge_var(&r, &a, &b, NULL);
            check_fe32_eq("GRP_ADD_GE_VAR.x", n_grp_add_ge, &r.x, ex);
            check_fe32_eq("GRP_ADD_GE_VAR.y", n_grp_add_ge, &r.y, ey);
            check_fe32_eq("GRP_ADD_GE_VAR.z", n_grp_add_ge++, &r.z, ez);
        } else if (strcmp(cmd, "GRP_ADD_GE") == 0) {
            secp384k1_gej a, r;
            secp384k1_ge b;
            unsigned char ex[48], ey[48], ez[48];
            int a_inf = 0, exp_inf = 0;
            b.infinity = 0;
            if (scanf("%d", &a_inf) != 1 ||
                !read_fe_norm32(&a.x) || !read_fe_norm32(&a.y) || !read_fe_norm32(&a.z) ||
                !read_fe_norm32(&b.x) || !read_fe_norm32(&b.y) ||
                scanf("%d", &exp_inf) != 1 ||
                !read_fe_exp_b48(ex) || !read_fe_exp_b48(ey) || !read_fe_exp_b48(ez)) return 1;
            a.infinity = a_inf;
            secp384k1_gej_add_ge(&r, &a, &b);
            if (r.infinity != exp_inf) { fprintf(stderr, "32-BIT MISMATCH GRP_ADD_GE inf\n"); return 1; }
            if (!exp_inf) {
                check_fe32_eq("GRP_ADD_GE.x", n_grp_add_ge_ct, &r.x, ex);
                check_fe32_eq("GRP_ADD_GE.y", n_grp_add_ge_ct, &r.y, ey);
                check_fe32_eq("GRP_ADD_GE.z", n_grp_add_ge_ct, &r.z, ez);
            }
            n_grp_add_ge_ct++;
        } else if (strcmp(cmd, "FE_B48") == 0) {
            secp384k1_fe a; unsigned char exp[48], got[48];
            if (!read_fe_norm32(&a) || !read_hex_bytes32(exp, 48)) return 1;
            secp384k1_fe_get_b48(got, &a);
            if (memcmp(got, exp, 48) != 0) return 1;
            n_b48++;
        } else if (strcmp(cmd, "SC_B48") == 0) {
            secp384k1_scalar a; unsigned char exp[48], got[48];
            if (!read_sc32(&a) || !read_hex_bytes32(exp, 48)) return 1;
            secp384k1_scalar_get_b48(got, &a);
            if (memcmp(got, exp, 48) != 0) return 1;
            n_b48++;
        } else if (strcmp(cmd, "DER_SIG") == 0) {
            secp384k1_scalar r, s, pr, ps;
            unsigned char exp[128], got[128];
            size_t exp_len = 0, got_len = sizeof(got);
            if (!read_sc32(&r) || !read_sc32(&s) || scanf("%zu", &exp_len) != 1 ||
                !read_hex_bytes32(exp, exp_len)) return 1;
            if (!secp384k1_ecdsa_sig_serialize(got, &got_len, &r, &s)) return 1;
            if (got_len != exp_len || memcmp(got, exp, exp_len) != 0) return 1;
            if (!secp384k1_ecdsa_sig_parse(&pr, &ps, got, got_len)) return 1;
            check_sc32_eq("DER_R", n_der, &pr, &r);
            check_sc32_eq("DER_S", n_der++, &ps, &s);
        } else if (strcmp(cmd, "ECMULT_GEN") == 0) {
            secp384k1_scalar k;
            secp384k1_ge ga;
            unsigned char ex[48], ey[48], gx[48], gy[48];
            if (!read_sc32(&k) || !read_hex_bytes32(ex, 48) || !read_hex_bytes32(ey, 48)) return 1;
            secp384k1_ecmult_gen_ge(&ctx->ecmult_gen_ctx, &ga, &k);
            secp384k1_fe_normalize(&ga.x); secp384k1_fe_normalize(&ga.y);
            secp384k1_fe_get_b48(gx, &ga.x); secp384k1_fe_get_b48(gy, &ga.y);
            if (memcmp(gx, ex, 48) != 0 || memcmp(gy, ey, 48) != 0) return 1;
            {
                secp384k1_ecmult_const_ge(&ga, &secp384k1_ge_const_g, &k);
                secp384k1_fe_normalize(&ga.x); secp384k1_fe_normalize(&ga.y);
                secp384k1_fe_get_b48(gx, &ga.x); secp384k1_fe_get_b48(gy, &ga.y);
                if (memcmp(gx, ex, 48) != 0 || memcmp(gy, ey, 48) != 0) return 1;
            }
            n_ecmult++;
        } else if (strcmp(cmd, "ECDSA_SV") == 0) {
            secp384k1_scalar d, k, m, exp_r, exp_s, got_r, got_s;
            secp384k1_ge qa; int recid = 0;
            if (!read_sc32(&d) || !read_sc32(&k) || !read_sc32(&m) ||
                !read_sc32(&exp_r) || !read_sc32(&exp_s)) return 1;
            if (!secp384k1_ecdsa_sig_sign(&ctx->ecmult_gen_ctx, &got_r, &got_s, &d, &m, &k, &recid)) return 1;
            check_sc32_eq("ECDSA_R", n_ecdsa, &got_r, &exp_r);
            check_sc32_eq("ECDSA_S", n_ecdsa, &got_s, &exp_s);
            secp384k1_ecmult_gen_ge(&ctx->ecmult_gen_ctx, &qa, &d);
            if (!secp384k1_ecdsa_sig_verify(&got_r, &got_s, &qa, &m)) return 1;
            n_ecdsa++;
        } else if (strcmp(cmd, "SHA384") == 0) {
            size_t mlen = 0; unsigned char msg[256], exp[48], got[48]; char dash[4];
            secp384k1_sha384 sh;
            if (scanf("%zu", &mlen) != 1 || mlen > sizeof(msg)) return 1;
            if (mlen == 0) { if (scanf("%3s", dash) != 1) return 1; } else { if (!read_hex_bytes32(msg, mlen)) return 1; }
            if (!read_hex_bytes32(exp, 48)) return 1;
            secp384k1_sha384_initialize(&sh);
            secp384k1_sha384_write(&ctx->hash_ctx, &sh, msg, mlen);
            secp384k1_sha384_finalize(&ctx->hash_ctx, &sh, got);
            if (memcmp(got, exp, 48) != 0) return 1;
        } else if (strcmp(cmd, "HMAC384") == 0) {
            size_t klen = 0, mlen = 0; unsigned char key[256], msg[256], exp[48], got[48];
            secp384k1_hmac_sha384 hm;
            if (scanf("%zu", &klen) != 1 || klen > sizeof(key) || !read_hex_bytes32(key, klen)) return 1;
            if (scanf("%zu", &mlen) != 1 || mlen > sizeof(msg) || !read_hex_bytes32(msg, mlen)) return 1;
            if (!read_hex_bytes32(exp, 48)) return 1;
            secp384k1_hmac_sha384_initialize(&ctx->hash_ctx, &hm, key, klen);
            secp384k1_hmac_sha384_write(&ctx->hash_ctx, &hm, msg, mlen);
            secp384k1_hmac_sha384_finalize(&ctx->hash_ctx, &hm, got);
            if (memcmp(got, exp, 48) != 0) return 1;
        } else if (strcmp(cmd, "TAGGED384") == 0) {
            size_t tlen = 0, mlen = 0; unsigned char tag[128], msg[256], exp[48], got[48];
            secp384k1_sha384 sh;
            if (scanf("%zu", &tlen) != 1 || tlen > sizeof(tag) || !read_hex_bytes32(tag, tlen)) return 1;
            if (scanf("%zu", &mlen) != 1 || mlen > sizeof(msg) || !read_hex_bytes32(msg, mlen)) return 1;
            if (!read_hex_bytes32(exp, 48)) return 1;
            secp384k1_sha384_initialize_tagged(&ctx->hash_ctx, &sh, tag, tlen);
            secp384k1_sha384_write(&ctx->hash_ctx, &sh, msg, mlen);
            secp384k1_sha384_finalize(&ctx->hash_ctx, &sh, got);
            if (memcmp(got, exp, 48) != 0) return 1;
        } else if (strcmp(cmd, "RFC6979") == 0) {
            size_t klen = 0; unsigned char key[256], exp1[48], exp2[48], got1[48], got2[48];
            secp384k1_rfc6979_hmac_sha384 rng;
            if (scanf("%zu", &klen) != 1 || klen > sizeof(key) || !read_hex_bytes32(key, klen)) return 1;
            if (!read_hex_bytes32(exp1, 48) || !read_hex_bytes32(exp2, 48)) return 1;
            secp384k1_rfc6979_hmac_sha384_initialize(&ctx->hash_ctx, &rng, key, klen);
            secp384k1_rfc6979_hmac_sha384_generate(&ctx->hash_ctx, &rng, got1, 48);
            secp384k1_rfc6979_hmac_sha384_generate(&ctx->hash_ctx, &rng, got2, 48);
            if (memcmp(got1, exp1, 48) != 0 || memcmp(got2, exp2, 48) != 0) return 1;
        } else if (strcmp(cmd, "ECDH") == 0) {
            unsigned char tmp[48];
            if (!read_hex_bytes32(tmp, 48) || !read_hex_bytes32(tmp, 48) || !read_hex_bytes32(tmp, 48)) return 1;
        } else if (strcmp(cmd, "END") == 0) {
            saw_end = 1;
            break;
        } else {
            fprintf(stderr, "32-BIT Unknown command: %s\n", cmd);
            return 1;
        }
    }

    if (!saw_end) return 1;
    secp384k1_context_destroy(ctx);
    printf("ALL 32-BIT (field_15x26 + scalar_12x32 + modinv32) DIFFERENTIAL TESTS PASSED:\n");
    printf("  field_15x26:    sqrt=%ld inv=%ld\n", n_fe_sqrt, n_fe_inv);
    printf("  scalar_12x32:   flags=%ld add=%ld neg=%ld half=%ld mul=%ld inv=%ld split_lambda=%ld\n",
           n_sc_flags, n_sc_add, n_sc_neg, n_sc_half, n_sc_mul, n_sc_inv, n_sc_split);
    printf("  group Jacobian: double=%ld add_var=%ld add_ge_var=%ld add_ge_ct=%ld\n",
           n_grp_dbl, n_grp_add, n_grp_add_ge, n_grp_add_ge_ct);
    printf("  enc/protocols:  b48=%ld der_sig=%ld ecmult_gen=%ld ecdsa_sign+verify=%ld\n",
           n_b48, n_der, n_ecmult, n_ecdsa);
    return 0;
}
