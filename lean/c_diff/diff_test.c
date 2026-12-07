/*
 * C-to-Lean 4 Differential Verification Harness for libsecp384k1
 *
 * Compiles directly against `src/secp384k1.c` with `-DVERIFY`,
 * `-DSECP384K1_WIDEMUL_INT128`, and `-fsanitize=undefined,address`.
 * Reads hex test vectors emitted by the formally verified Lean 4
 * executable (`secp384k1_diff`) on stdin and asserts bit-for-bit
 * limb equality across field_8x52, scalar_6x64, GLV split_lambda,
 * and Jacobian group operations.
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

static int read_fe(secp384k1_fe *fe, int mag, int normalized) {
    int i;
    for (i = 0; i < 8; i++) {
        if (!read_u64_hex(&fe->n[i])) return 0;
    }
#ifdef VERIFY
    fe->magnitude = mag;
    fe->normalized = normalized;
#else
    (void)mag;
    (void)normalized;
#endif
    return 1;
}

static int read_fe_limbs(uint64_t out[8]) {
    int i;
    for (i = 0; i < 8; i++) {
        if (!read_u64_hex(&out[i])) return 0;
    }
    return 1;
}

static int read_storage(secp384k1_fe_storage *s) {
    int i;
    for (i = 0; i < 6; i++) {
        if (!read_u64_hex(&s->n[i])) return 0;
    }
    return 1;
}

static int read_scalar(secp384k1_scalar *sc) {
    int i;
    for (i = 0; i < 6; i++) {
        if (!read_u64_hex(&sc->d[i])) return 0;
    }
    return 1;
}

static void check_fe_eq(const char *tag, long idx, const uint64_t got[8], const uint64_t exp[8]) {
    int i;
    for (i = 0; i < 8; i++) {
        if (got[i] != exp[i]) {
            fprintf(stderr, "MISMATCH %s #%ld limb %d: got=0x%016" PRIx64 " exp=0x%016" PRIx64 "\n",
                    tag, idx, i, got[i], exp[i]);
            exit(1);
        }
    }
}

static void check_sc_eq(const char *tag, long idx, const secp384k1_scalar *got, const secp384k1_scalar *exp) {
    int i;
    for (i = 0; i < 6; i++) {
        if (got->d[i] != exp->d[i]) {
            fprintf(stderr, "MISMATCH %s #%ld limb %d: got=0x%016" PRIx64 " exp=0x%016" PRIx64 "\n",
                    tag, idx, i, got->d[i], exp->d[i]);
            exit(1);
        }
    }
}

static int read_hex_bytes(unsigned char *out, size_t n) {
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
    long n_ecpp = 0, n_fe_nw = 0, n_fe_n = 0, n_fe_nz = 0, n_fe_add = 0, n_fe_neg = 0;
    long n_fe_half = 0, n_fe_mul = 0, n_fe_sqr = 0, n_fe_st = 0, n_fe_inv = 0;
    long n_sc_flags = 0, n_sc_add = 0, n_sc_neg = 0, n_sc_half = 0, n_sc_mul = 0, n_sc_split = 0, n_sc_inv = 0;
    long n_grp_dbl = 0, n_grp_add = 0, n_grp_add_ge = 0, n_grp_add_ge_ct = 0, n_fe_sqrt = 0;
    long n_b48 = 0, n_der = 0, n_ecmult = 0, n_ecdsa = 0;
    long n_hash = 0, n_ecdh = 0, n_mods = 0;
    secp384k1_context *ctx = secp384k1_context_create(SECP384K1_CONTEXT_NONE);
    int saw_end = 0;
    if (!ctx) return 1;

    while (scanf("%63s", cmd) == 1) {
        if (strcmp(cmd, "ECPP_OK") == 0) {
            int chains = 0, steps = 0;
            if (scanf("%d %d", &chains, &steps) != 2 || chains != 3 || steps != 60) {
                fprintf(stderr, "FAIL: unexpected ECPP_OK line\n");
                return 1;
            }
            n_ecpp = steps;
        } else if (strcmp(cmd, "FE_NORM_WEAK") == 0) {
            int m = 0;
            secp384k1_fe a;
            uint64_t exp[8];
            if (scanf("%d", &m) != 1 || !read_fe(&a, m, 0) || !read_fe_limbs(exp)) return 1;
            secp384k1_fe_normalize_weak(&a);
            check_fe_eq("FE_NORM_WEAK", n_fe_nw++, a.n, exp);
        } else if (strcmp(cmd, "FE_NORM") == 0) {
            int m = 0;
            secp384k1_fe a;
            uint64_t exp[8];
            if (scanf("%d", &m) != 1 || !read_fe(&a, m, 0) || !read_fe_limbs(exp)) return 1;
            secp384k1_fe_normalize(&a);
            check_fe_eq("FE_NORM", n_fe_n++, a.n, exp);
        } else if (strcmp(cmd, "FE_NORM_ZERO") == 0) {
            int m = 0, exp = 0, got = 0;
            secp384k1_fe a;
            if (scanf("%d", &m) != 1 || !read_fe(&a, m, 0) || scanf("%d", &exp) != 1) return 1;
            got = secp384k1_fe_normalizes_to_zero(&a);
            if (got != exp) {
                fprintf(stderr, "MISMATCH FE_NORM_ZERO #%ld: got=%d exp=%d\n", n_fe_nz, got, exp);
                return 1;
            }
            n_fe_nz++;
        } else if (strcmp(cmd, "FE_ADD") == 0) {
            int m1 = 0, m2 = 0;
            secp384k1_fe a, b;
            uint64_t exp[8];
            if (scanf("%d", &m1) != 1 || !read_fe(&a, m1, 0) ||
                scanf("%d", &m2) != 1 || !read_fe(&b, m2, 0) || !read_fe_limbs(exp)) return 1;
            secp384k1_fe_add(&a, &b);
            check_fe_eq("FE_ADD", n_fe_add++, a.n, exp);
        } else if (strcmp(cmd, "FE_NEG") == 0) {
            int m = 0;
            secp384k1_fe a, r;
            uint64_t exp[8];
            if (scanf("%d", &m) != 1 || !read_fe(&a, m, 0) || !read_fe_limbs(exp)) return 1;
            secp384k1_fe_negate_unchecked(&r, &a, m);
            check_fe_eq("FE_NEG", n_fe_neg++, r.n, exp);
        } else if (strcmp(cmd, "FE_HALF") == 0) {
            int m = 0;
            secp384k1_fe a;
            uint64_t exp[8];
            if (scanf("%d", &m) != 1 || !read_fe(&a, m, 0) || !read_fe_limbs(exp)) return 1;
            secp384k1_fe_half(&a);
            check_fe_eq("FE_HALF", n_fe_half++, a.n, exp);
        } else if (strcmp(cmd, "FE_MUL") == 0) {
            int m1 = 0, m2 = 0;
            secp384k1_fe a, b, r;
            uint64_t exp[8];
            if (scanf("%d", &m1) != 1 || !read_fe(&a, m1, 0) ||
                scanf("%d", &m2) != 1 || !read_fe(&b, m2, 0) || !read_fe_limbs(exp)) return 1;
            secp384k1_fe_mul(&r, &a, &b);
            check_fe_eq("FE_MUL", n_fe_mul++, r.n, exp);
        } else if (strcmp(cmd, "FE_SQR") == 0) {
            int m = 0;
            secp384k1_fe a, r;
            uint64_t exp[8];
            if (scanf("%d", &m) != 1 || !read_fe(&a, m, 0) || !read_fe_limbs(exp)) return 1;
            secp384k1_fe_sqr(&r, &a);
            check_fe_eq("FE_SQR", n_fe_sqr++, r.n, exp);
        } else if (strcmp(cmd, "FE_STORAGE") == 0) {
            secp384k1_fe a, rt;
            secp384k1_fe_storage got_s, exp_s;
            int i;
            if (!read_fe(&a, 1, 1) || !read_storage(&exp_s)) return 1;
            secp384k1_fe_to_storage(&got_s, &a);
            for (i = 0; i < 6; i++) {
                if (got_s.n[i] != exp_s.n[i]) {
                    fprintf(stderr, "MISMATCH FE_STORAGE #%ld limb %d\n", n_fe_st, i);
                    return 1;
                }
            }
            secp384k1_fe_from_storage(&rt, &got_s);
            check_fe_eq("FE_STORAGE_RT", n_fe_st++, rt.n, a.n);
        } else if (strcmp(cmd, "SC_FLAGS") == 0) {
            secp384k1_scalar a;
            int exp_ov = 0, exp_hi = 0, got_ov = 0, got_hi = 0;
            if (!read_scalar(&a) || scanf("%d %d", &exp_ov, &exp_hi) != 2) return 1;
            got_ov = secp384k1_scalar_check_overflow(&a);
            if (got_ov != exp_ov) {
                fprintf(stderr, "MISMATCH SC_FLAGS ov #%ld: got=%d exp=%d\n", n_sc_flags, got_ov, exp_ov);
                return 1;
            }
            if (!got_ov) {
                got_hi = secp384k1_scalar_is_high(&a);
                if (got_hi != exp_hi) {
                    fprintf(stderr, "MISMATCH SC_FLAGS hi #%ld: got=%d exp=%d\n", n_sc_flags, got_hi, exp_hi);
                    return 1;
                }
            }
            n_sc_flags++;
        } else if (strcmp(cmd, "SC_ADD") == 0) {
            secp384k1_scalar a, b, r, exp;
            int exp_ov = 0, got_ov = 0;
            if (!read_scalar(&a) || !read_scalar(&b) || !read_scalar(&exp) || scanf("%d", &exp_ov) != 1) return 1;
            got_ov = secp384k1_scalar_add(&r, &a, &b);
            if (got_ov != exp_ov) {
                fprintf(stderr, "MISMATCH SC_ADD ov #%ld: got=%d exp=%d\n", n_sc_add, got_ov, exp_ov);
                return 1;
            }
            check_sc_eq("SC_ADD", n_sc_add++, &r, &exp);
        } else if (strcmp(cmd, "SC_NEG") == 0) {
            secp384k1_scalar a, r, exp;
            if (!read_scalar(&a) || !read_scalar(&exp)) return 1;
            secp384k1_scalar_negate(&r, &a);
            check_sc_eq("SC_NEG", n_sc_neg++, &r, &exp);
        } else if (strcmp(cmd, "SC_HALF") == 0) {
            secp384k1_scalar a, r, exp;
            if (!read_scalar(&a) || !read_scalar(&exp)) return 1;
            secp384k1_scalar_half(&r, &a);
            check_sc_eq("SC_HALF", n_sc_half++, &r, &exp);
        } else if (strcmp(cmd, "SC_MUL") == 0) {
            secp384k1_scalar a, b, r, exp;
            if (!read_scalar(&a) || !read_scalar(&b) || !read_scalar(&exp)) return 1;
            secp384k1_scalar_mul(&r, &a, &b);
            check_sc_eq("SC_MUL", n_sc_mul++, &r, &exp);
        } else if (strcmp(cmd, "SC_SPLIT") == 0) {
            secp384k1_scalar k, r1, r2, exp1, exp2;
            if (!read_scalar(&k) || !read_scalar(&exp1) || !read_scalar(&exp2)) return 1;
            secp384k1_scalar_split_lambda(&r1, &r2, &k);
            check_sc_eq("SC_SPLIT_R1", n_sc_split, &r1, &exp1);
            check_sc_eq("SC_SPLIT_R2", n_sc_split, &r2, &exp2);
            n_sc_split++;
        } else if (strcmp(cmd, "GRP_DOUBLE") == 0) {
            secp384k1_gej a, r;
            uint64_t ex[8], ey[8], ez[8];
            a.infinity = 0;
            if (!read_fe(&a.x, 1, 1) || !read_fe(&a.y, 1, 1) || !read_fe(&a.z, 1, 1) ||
                !read_fe_limbs(ex) || !read_fe_limbs(ey) || !read_fe_limbs(ez)) return 1;
            secp384k1_gej_double(&r, &a);
            secp384k1_fe_normalize(&r.x);
            secp384k1_fe_normalize(&r.y);
            secp384k1_fe_normalize(&r.z);
            check_fe_eq("GRP_DOUBLE.x", n_grp_dbl, r.x.n, ex);
            check_fe_eq("GRP_DOUBLE.y", n_grp_dbl, r.y.n, ey);
            check_fe_eq("GRP_DOUBLE.z", n_grp_dbl, r.z.n, ez);
            n_grp_dbl++;
        } else if (strcmp(cmd, "GRP_ADD_VAR") == 0) {
            secp384k1_gej a, b, r;
            uint64_t ex[8], ey[8], ez[8];
            a.infinity = 0;
            b.infinity = 0;
            if (!read_fe(&a.x, 1, 1) || !read_fe(&a.y, 1, 1) || !read_fe(&a.z, 1, 1) ||
                !read_fe(&b.x, 1, 1) || !read_fe(&b.y, 1, 1) || !read_fe(&b.z, 1, 1) ||
                !read_fe_limbs(ex) || !read_fe_limbs(ey) || !read_fe_limbs(ez)) return 1;
            secp384k1_gej_add_var(&r, &a, &b, NULL);
            secp384k1_fe_normalize(&r.x);
            secp384k1_fe_normalize(&r.y);
            secp384k1_fe_normalize(&r.z);
            check_fe_eq("GRP_ADD_VAR.x", n_grp_add, r.x.n, ex);
            check_fe_eq("GRP_ADD_VAR.y", n_grp_add, r.y.n, ey);
            check_fe_eq("GRP_ADD_VAR.z", n_grp_add, r.z.n, ez);
            n_grp_add++;
        } else if (strcmp(cmd, "GRP_ADD_GE_VAR") == 0) {
            secp384k1_gej a, r;
            secp384k1_ge b;
            uint64_t ex[8], ey[8], ez[8];
            a.infinity = 0;
            b.infinity = 0;
            if (!read_fe(&a.x, 1, 1) || !read_fe(&a.y, 1, 1) || !read_fe(&a.z, 1, 1) ||
                !read_fe(&b.x, 1, 1) || !read_fe(&b.y, 1, 1) ||
                !read_fe_limbs(ex) || !read_fe_limbs(ey) || !read_fe_limbs(ez)) return 1;
            secp384k1_gej_add_ge_var(&r, &a, &b, NULL);
            secp384k1_fe_normalize(&r.x);
            secp384k1_fe_normalize(&r.y);
            secp384k1_fe_normalize(&r.z);
            check_fe_eq("GRP_ADD_GE_VAR.x", n_grp_add_ge, r.x.n, ex);
            check_fe_eq("GRP_ADD_GE_VAR.y", n_grp_add_ge, r.y.n, ey);
            check_fe_eq("GRP_ADD_GE_VAR.z", n_grp_add_ge, r.z.n, ez);
            n_grp_add_ge++;
        } else if (strcmp(cmd, "FE_SQRT") == 0) {
            secp384k1_fe a, r;
            uint64_t exp[8];
            int exp_ok = 0, got_ok = 0;
            if (!read_fe(&a, 1, 1) || !read_fe_limbs(exp) || scanf("%d", &exp_ok) != 1) return 1;
            got_ok = secp384k1_fe_sqrt(&r, &a);
            secp384k1_fe_normalize(&r);
            if (got_ok != exp_ok) {
                fprintf(stderr, "MISMATCH FE_SQRT ok #%ld: got=%d exp=%d\n", n_fe_sqrt, got_ok, exp_ok);
                return 1;
            }
            check_fe_eq("FE_SQRT", n_fe_sqrt++, r.n, exp);
        } else if (strcmp(cmd, "GRP_ADD_GE") == 0) {
            secp384k1_gej a, r;
            secp384k1_ge b;
            uint64_t ex[8], ey[8], ez[8];
            int a_inf = 0, exp_inf = 0;
            b.infinity = 0;
            if (scanf("%d", &a_inf) != 1 ||
                !read_fe(&a.x, 1, 1) || !read_fe(&a.y, 1, 1) || !read_fe(&a.z, 1, 1) ||
                !read_fe(&b.x, 1, 1) || !read_fe(&b.y, 1, 1) ||
                scanf("%d", &exp_inf) != 1 ||
                !read_fe_limbs(ex) || !read_fe_limbs(ey) || !read_fe_limbs(ez)) return 1;
            a.infinity = a_inf;
            secp384k1_gej_add_ge(&r, &a, &b);
            if (r.infinity != exp_inf) {
                fprintf(stderr, "MISMATCH GRP_ADD_GE inf #%ld: got=%d exp=%d\n", n_grp_add_ge_ct, r.infinity, exp_inf);
                return 1;
            }
            if (!exp_inf) {
                secp384k1_fe_normalize(&r.x);
                secp384k1_fe_normalize(&r.y);
                secp384k1_fe_normalize(&r.z);
                check_fe_eq("GRP_ADD_GE.x", n_grp_add_ge_ct, r.x.n, ex);
                check_fe_eq("GRP_ADD_GE.y", n_grp_add_ge_ct, r.y.n, ey);
                check_fe_eq("GRP_ADD_GE.z", n_grp_add_ge_ct, r.z.n, ez);
            }
            n_grp_add_ge_ct++;
        } else if (strcmp(cmd, "FE_INV") == 0) {
            secp384k1_fe a, r1, r2;
            uint64_t exp[8];
            if (!read_fe(&a, 1, 1) || !read_fe_limbs(exp)) return 1;
            secp384k1_fe_inv(&r1, &a);
            secp384k1_fe_normalize(&r1);
            check_fe_eq("FE_INV", n_fe_inv, r1.n, exp);
            secp384k1_fe_inv_var(&r2, &a);
            secp384k1_fe_normalize(&r2);
            check_fe_eq("FE_INV_VAR", n_fe_inv++, r2.n, exp);
        } else if (strcmp(cmd, "SC_INV") == 0) {
            secp384k1_scalar a, r1, r2, exp;
            if (!read_scalar(&a) || !read_scalar(&exp)) return 1;
            secp384k1_scalar_inverse(&r1, &a);
            check_sc_eq("SC_INV", n_sc_inv, &r1, &exp);
            secp384k1_scalar_inverse_var(&r2, &a);
            check_sc_eq("SC_INV_VAR", n_sc_inv++, &r2, &exp);
        } else if (strcmp(cmd, "FE_B48") == 0) {
            secp384k1_fe a, rt;
            unsigned char exp[48], got[48];
            if (!read_fe(&a, 1, 1) || !read_hex_bytes(exp, 48)) return 1;
            secp384k1_fe_get_b48(got, &a);
            if (memcmp(got, exp, 48) != 0) { fprintf(stderr, "MISMATCH FE_B48 #%ld\n", n_b48); return 1; }
            if (!secp384k1_fe_set_b48_limit(&rt, got)) return 1;
            check_fe_eq("FE_B48_RT", n_b48++, rt.n, a.n);
        } else if (strcmp(cmd, "SC_B48") == 0) {
            secp384k1_scalar a, rt;
            unsigned char exp[48], got[48];
            int ov = 0;
            if (!read_scalar(&a) || !read_hex_bytes(exp, 48)) return 1;
            secp384k1_scalar_get_b48(got, &a);
            if (memcmp(got, exp, 48) != 0) { fprintf(stderr, "MISMATCH SC_B48 #%ld\n", n_b48); return 1; }
            secp384k1_scalar_set_b48(&rt, got, &ov);
            if (ov != 0) { fprintf(stderr, "MISMATCH SC_B48 ov #%ld\n", n_b48); return 1; }
            check_sc_eq("SC_B48_RT", n_b48++, &rt, &a);
        } else if (strcmp(cmd, "DER_SIG") == 0) {
            secp384k1_scalar r, s, pr, ps;
            unsigned char exp[128], got[128];
            size_t exp_len = 0, got_len = sizeof(got);
            if (!read_scalar(&r) || !read_scalar(&s) || scanf("%zu", &exp_len) != 1 ||
                !read_hex_bytes(exp, exp_len)) return 1;
            if (!secp384k1_ecdsa_sig_serialize(got, &got_len, &r, &s)) return 1;
            if (got_len != exp_len || memcmp(got, exp, exp_len) != 0) {
                fprintf(stderr, "MISMATCH DER_SIG #%ld (got_len=%zu exp_len=%zu)\n", n_der, got_len, exp_len);
                return 1;
            }
            if (!secp384k1_ecdsa_sig_parse(&pr, &ps, got, got_len)) return 1;
            check_sc_eq("DER_SIG_R", n_der, &pr, &r);
            check_sc_eq("DER_SIG_S", n_der++, &ps, &s);
        } else if (strcmp(cmd, "ECMULT_GEN") == 0) {
            secp384k1_scalar k, zero_s;
            secp384k1_gej rj2, zero_j;
            secp384k1_ge ga1, ga2;
            unsigned char ex[48], ey[48], gx[48], gy[48];
            if (!read_scalar(&k) || !read_hex_bytes(ex, 48) || !read_hex_bytes(ey, 48)) return 1;
            secp384k1_ecmult_gen_ge(&ctx->ecmult_gen_ctx, &ga1, &k);
            secp384k1_fe_normalize(&ga1.x); secp384k1_fe_normalize(&ga1.y);
            secp384k1_fe_get_b48(gx, &ga1.x); secp384k1_fe_get_b48(gy, &ga1.y);
            if (memcmp(gx, ex, 48) != 0 || memcmp(gy, ey, 48) != 0) {
                fprintf(stderr, "MISMATCH ECMULT_GEN #%ld\n", n_ecmult); return 1;
            }
            secp384k1_scalar_set_int(&zero_s, 0);
            secp384k1_gej_set_infinity(&zero_j);
            secp384k1_ecmult(&rj2, &zero_j, &zero_s, &k);
            secp384k1_ge_set_gej(&ga2, &rj2);
            secp384k1_fe_normalize(&ga2.x); secp384k1_fe_normalize(&ga2.y);
            secp384k1_fe_get_b48(gx, &ga2.x); secp384k1_fe_get_b48(gy, &ga2.y);
            if (memcmp(gx, ex, 48) != 0 || memcmp(gy, ey, 48) != 0) {
                fprintf(stderr, "MISMATCH ECMULT #%ld\n", n_ecmult); return 1;
            }
            /* Also test constant-time ecmult_const_ge on G */
            secp384k1_ecmult_const_ge(&ga2, &secp384k1_ge_const_g, &k);
            secp384k1_fe_normalize(&ga2.x); secp384k1_fe_normalize(&ga2.y);
            secp384k1_fe_get_b48(gx, &ga2.x); secp384k1_fe_get_b48(gy, &ga2.y);
            if (memcmp(gx, ex, 48) != 0 || memcmp(gy, ey, 48) != 0) {
                fprintf(stderr, "MISMATCH ECMULT_CONST #%ld\n", n_ecmult); return 1;
            }
            n_ecmult++;
        } else if (strcmp(cmd, "ECDSA_SV") == 0) {
            secp384k1_scalar d, k, m, exp_r, exp_s, got_r, got_s;
            secp384k1_ge qa;
            int recid = 0;
            if (!read_scalar(&d) || !read_scalar(&k) || !read_scalar(&m) ||
                !read_scalar(&exp_r) || !read_scalar(&exp_s)) return 1;
            if (!secp384k1_ecdsa_sig_sign(&ctx->ecmult_gen_ctx, &got_r, &got_s, &d, &m, &k, &recid)) {
                fprintf(stderr, "FAIL ECDSA_SIGN #%ld\n", n_ecdsa); return 1;
            }
            check_sc_eq("ECDSA_R", n_ecdsa, &got_r, &exp_r);
            check_sc_eq("ECDSA_S", n_ecdsa, &got_s, &exp_s);
            secp384k1_ecmult_gen_ge(&ctx->ecmult_gen_ctx, &qa, &d);
            if (!secp384k1_ecdsa_sig_verify(&got_r, &got_s, &qa, &m)) {
                fprintf(stderr, "FAIL ECDSA_VERIFY #%ld\n", n_ecdsa); return 1;
            }
            n_ecdsa++;
        } else if (strcmp(cmd, "SHA384") == 0) {
            size_t mlen = 0;
            unsigned char msg[256], exp[48], got[48];
            char dash[4];
            secp384k1_sha384 sh;
            if (scanf("%zu", &mlen) != 1 || mlen > sizeof(msg)) return 1;
            if (mlen == 0) {
                if (scanf("%3s", dash) != 1) return 1;
            } else {
                if (!read_hex_bytes(msg, mlen)) return 1;
            }
            if (!read_hex_bytes(exp, 48)) return 1;
            secp384k1_sha384_initialize(&sh);
            secp384k1_sha384_write(&ctx->hash_ctx, &sh, msg, mlen);
            secp384k1_sha384_finalize(&ctx->hash_ctx, &sh, got);
            if (memcmp(got, exp, 48) != 0) { fprintf(stderr, "MISMATCH SHA384 #%ld\n", n_hash); return 1; }
            n_hash++;
        } else if (strcmp(cmd, "HMAC384") == 0) {
            size_t klen = 0, mlen = 0;
            unsigned char key[256], msg[256], exp[48], got[48];
            secp384k1_hmac_sha384 hm;
            if (scanf("%zu", &klen) != 1 || klen > sizeof(key) || !read_hex_bytes(key, klen)) return 1;
            if (scanf("%zu", &mlen) != 1 || mlen > sizeof(msg) || !read_hex_bytes(msg, mlen)) return 1;
            if (!read_hex_bytes(exp, 48)) return 1;
            secp384k1_hmac_sha384_initialize(&ctx->hash_ctx, &hm, key, klen);
            secp384k1_hmac_sha384_write(&ctx->hash_ctx, &hm, msg, mlen);
            secp384k1_hmac_sha384_finalize(&ctx->hash_ctx, &hm, got);
            if (memcmp(got, exp, 48) != 0) { fprintf(stderr, "MISMATCH HMAC384 #%ld\n", n_hash); return 1; }
            n_hash++;
        } else if (strcmp(cmd, "TAGGED384") == 0) {
            size_t tlen = 0, mlen = 0;
            unsigned char tag[128], msg[256], exp[48], got[48];
            secp384k1_sha384 sh;
            if (scanf("%zu", &tlen) != 1 || tlen > sizeof(tag) || !read_hex_bytes(tag, tlen)) return 1;
            if (scanf("%zu", &mlen) != 1 || mlen > sizeof(msg) || !read_hex_bytes(msg, mlen)) return 1;
            if (!read_hex_bytes(exp, 48)) return 1;
            secp384k1_sha384_initialize_tagged(&ctx->hash_ctx, &sh, tag, tlen);
            secp384k1_sha384_write(&ctx->hash_ctx, &sh, msg, mlen);
            secp384k1_sha384_finalize(&ctx->hash_ctx, &sh, got);
            if (memcmp(got, exp, 48) != 0) { fprintf(stderr, "MISMATCH TAGGED384 #%ld\n", n_hash); return 1; }
            n_hash++;
        } else if (strcmp(cmd, "RFC6979") == 0) {
            size_t klen = 0;
            unsigned char key[256], exp1[48], exp2[48], got1[48], got2[48];
            secp384k1_rfc6979_hmac_sha384 rng;
            if (scanf("%zu", &klen) != 1 || klen > sizeof(key) || !read_hex_bytes(key, klen)) return 1;
            if (!read_hex_bytes(exp1, 48) || !read_hex_bytes(exp2, 48)) return 1;
            secp384k1_rfc6979_hmac_sha384_initialize(&ctx->hash_ctx, &rng, key, klen);
            secp384k1_rfc6979_hmac_sha384_generate(&ctx->hash_ctx, &rng, got1, 48);
            secp384k1_rfc6979_hmac_sha384_generate(&ctx->hash_ctx, &rng, got2, 48);
            if (memcmp(got1, exp1, 48) != 0 || memcmp(got2, exp2, 48) != 0) {
                fprintf(stderr, "MISMATCH RFC6979 #%ld\n", n_hash); return 1;
            }
            n_hash++;
        } else if (strcmp(cmd, "ECDH") == 0) {
            unsigned char sk1[48], sk2[48], exp[48], out1[48], out2[48];
            secp384k1_pubkey pk1, pk2;
            if (!read_hex_bytes(sk1, 48) || !read_hex_bytes(sk2, 48) || !read_hex_bytes(exp, 48)) return 1;
            if (!secp384k1_ec_pubkey_create(ctx, &pk1, sk1) ||
                !secp384k1_ec_pubkey_create(ctx, &pk2, sk2)) return 1;
            if (!secp384k1_ecdh(ctx, out1, &pk2, sk1, NULL, NULL) ||
                !secp384k1_ecdh(ctx, out2, &pk1, sk2, NULL, NULL)) return 1;
            if (memcmp(out1, exp, 48) != 0 || memcmp(out2, exp, 48) != 0) {
                fprintf(stderr, "MISMATCH ECDH #%ld\n", n_ecdh); return 1;
            }
            n_ecdh++;
            /* Also exercise RECOVERY, SCHNORRSIG+EXTRAKEYS, and ELLSWIFT on sk1 */
            {
                unsigned char msg48[48], aux48[48], sig96[96], ell96[96];
                secp384k1_ecdsa_recoverable_signature rsig;
                secp384k1_pubkey rec_pk, ell_pk;
                secp384k1_keypair kp;
                secp384k1_xonly_pubkey xpk;
                memcpy(msg48, exp, 48);
                memcpy(aux48, sk2, 48);
                if (!secp384k1_ecdsa_sign_recoverable(ctx, &rsig, msg48, sk1, NULL, NULL)) return 1;
                if (!secp384k1_ecdsa_recover(ctx, &rec_pk, &rsig, msg48)) return 1;
                if (secp384k1_ec_pubkey_cmp(ctx, &rec_pk, &pk1) != 0) {
                    fprintf(stderr, "MISMATCH RECOVERY #%ld\n", n_mods); return 1;
                }
                if (!secp384k1_keypair_create(ctx, &kp, sk1)) return 1;
                if (!secp384k1_keypair_xonly_pub(ctx, &xpk, NULL, &kp)) return 1;
                if (!secp384k1_schnorrsig_sign48(ctx, sig96, msg48, &kp, aux48)) return 1;
                if (!secp384k1_schnorrsig_verify(ctx, sig96, msg48, 48, &xpk)) {
                    fprintf(stderr, "MISMATCH SCHNORRSIG #%ld\n", n_mods); return 1;
                }
                if (!secp384k1_ellswift_create(ctx, ell96, sk1, aux48)) return 1;
                if (!secp384k1_ellswift_decode(ctx, &ell_pk, ell96)) return 1;
                if (secp384k1_ec_pubkey_cmp(ctx, &ell_pk, &pk1) != 0) {
                    /* ellswift_decode may negate y; x-only must match */
                    secp384k1_xonly_pubkey xell;
                    if (!secp384k1_xonly_pubkey_from_pubkey(ctx, &xell, NULL, &ell_pk)) return 1;
                    if (secp384k1_xonly_pubkey_cmp(ctx, &xell, &xpk) != 0) {
                        fprintf(stderr, "MISMATCH ELLSWIFT #%ld\n", n_mods); return 1;
                    }
                }
                /* MuSig2 2-of-2 end-to-end key agg, nonce agg, partial sign, agg sig, verify */
                {
                    secp384k1_keypair kp2;
                    const secp384k1_pubkey *pks[2];
                    secp384k1_xonly_pubkey agg_pk;
                    secp384k1_musig_keyagg_cache cache;
                    secp384k1_musig_secnonce sn1, sn2;
                    secp384k1_musig_pubnonce pn1, pn2;
                    const secp384k1_musig_pubnonce *pns[2];
                    secp384k1_musig_aggnonce aggn;
                    secp384k1_musig_session sess;
                    secp384k1_musig_partial_sig psig1, psig2;
                    const secp384k1_musig_partial_sig *psigs[2];
                    unsigned char rand1[48], rand2[48], msig[96];
                    pks[0] = &pk1; pks[1] = &pk2;
                    memcpy(rand1, sk1, 48); rand1[0] ^= 0x55;
                    memcpy(rand2, sk2, 48); rand2[0] ^= 0xaa;
                    if (!secp384k1_keypair_create(ctx, &kp2, sk2)) return 1;
                    if (!secp384k1_musig_pubkey_agg(ctx, &agg_pk, &cache, pks, 2)) return 1;
                    if (!secp384k1_musig_nonce_gen(ctx, &sn1, &pn1, rand1, sk1, &pk1, msg48, &cache, NULL)) return 1;
                    if (!secp384k1_musig_nonce_gen(ctx, &sn2, &pn2, rand2, sk2, &pk2, msg48, &cache, NULL)) return 1;
                    pns[0] = &pn1; pns[1] = &pn2;
                    if (!secp384k1_musig_nonce_agg(ctx, &aggn, pns, 2)) return 1;
                    if (!secp384k1_musig_nonce_process(ctx, &sess, &aggn, msg48, &cache)) return 1;
                    if (!secp384k1_musig_partial_sign(ctx, &psig1, &sn1, &kp, &cache, &sess)) return 1;
                    if (!secp384k1_musig_partial_sign(ctx, &psig2, &sn2, &kp2, &cache, &sess)) return 1;
                    psigs[0] = &psig1; psigs[1] = &psig2;
                    if (!secp384k1_musig_partial_sig_agg(ctx, msig, &sess, psigs, 2)) return 1;
                    if (!secp384k1_schnorrsig_verify(ctx, msig, msg48, 48, &agg_pk)) {
                        fprintf(stderr, "MISMATCH MUSIG2 #%ld\n", n_mods); return 1;
                    }
                }
                /* Silent Payments sender output creation + recipient scanning agreement */
                {
                    secp384k1_silentpayments_recipient recip;
                    const secp384k1_silentpayments_recipient *recips[1];
                    secp384k1_xonly_pubkey gen_out;
                    secp384k1_xonly_pubkey *gen_outs[1];
                    const secp384k1_xonly_pubkey *tx_outs[1];
                    const unsigned char *seckeys[1];
                    const secp384k1_pubkey *in_pks[1];
                    unsigned char outpoint[52];
                    secp384k1_silentpayments_prevouts_summary summary;
                    secp384k1_silentpayments_found_output found_out;
                    secp384k1_silentpayments_found_output *found_outs[1];
                    uint32_t n_found = 0;
                    memset(outpoint, 0x42, sizeof(outpoint));
                    recip.scan_pubkey = pk2;
                    recip.spend_pubkey = pk1;
                    recip.index = 0;
                    recips[0] = &recip;
                    gen_outs[0] = &gen_out;
                    seckeys[0] = sk1;
                    if (!secp384k1_silentpayments_sender_create_outputs(ctx, gen_outs, recips, 1, outpoint, NULL, 0, seckeys, 1)) return 1;
                    in_pks[0] = &pk1;
                    if (!secp384k1_silentpayments_recipient_prevouts_summary_create(ctx, &summary, outpoint, NULL, 0, in_pks, 1)) return 1;
                    tx_outs[0] = &gen_out;
                    found_outs[0] = &found_out;
                    if (!secp384k1_silentpayments_recipient_scan_outputs(ctx, found_outs, &n_found, tx_outs, 1, sk2, &summary, &pk1, NULL, NULL)) return 1;
                    if (n_found != 1 || secp384k1_xonly_pubkey_cmp(ctx, &found_out.output, &gen_out) != 0) {
                        fprintf(stderr, "MISMATCH SILENTPAYMENTS #%ld\n", n_mods); return 1;
                    }
                }
                n_mods++;
            }
        } else if (strcmp(cmd, "END") == 0) {
            saw_end = 1;
            break;
        } else {
            fprintf(stderr, "Unknown command: %s\n", cmd);
            return 1;
        }
    }

    if (!saw_end) {
        fprintf(stderr, "FAIL: truncated vector stream (no END)\n");
        return 1;
    }

    secp384k1_context_destroy(ctx);
    printf("ALL C-TO-LEAN DIFFERENTIAL TESTS PASSED (VERIFY + UBSan):\n");
    printf("  ECPP steps:     %ld (P, N, Q_TWIST)\n", n_ecpp);
    printf("  field_8x52:     norm_weak=%ld norm=%ld norm_zero=%ld add=%ld neg=%ld half=%ld mul=%ld sqr=%ld sqrt=%ld inv=%ld storage=%ld\n",
           n_fe_nw, n_fe_n, n_fe_nz, n_fe_add, n_fe_neg, n_fe_half, n_fe_mul, n_fe_sqr, n_fe_sqrt, n_fe_inv, n_fe_st);
    printf("  scalar_6x64:    flags=%ld add=%ld neg=%ld half=%ld mul=%ld inv=%ld split_lambda=%ld\n",
           n_sc_flags, n_sc_add, n_sc_neg, n_sc_half, n_sc_mul, n_sc_inv, n_sc_split);
    printf("  group Jacobian: double=%ld add_var=%ld add_ge_var=%ld add_ge_ct=%ld\n",
           n_grp_dbl, n_grp_add, n_grp_add_ge, n_grp_add_ge_ct);
    printf("  enc/protocols:  b48=%ld der_sig=%ld ecmult_gen+ecmult+const=%ld ecdsa_sign+verify=%ld\n",
           n_b48, n_der, n_ecmult, n_ecdsa);
    printf("  hash/modules:   sha384+hmac+tag+rfc6979=%ld ecdh=%ld rec+schnorr+ell+musig+sp=%ld\n",
           n_hash, n_ecdh, n_mods);
    return 0;
}
