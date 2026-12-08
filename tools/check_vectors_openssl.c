/* Independent check of the checked-in secp384k1 ECDH and ECDSA vectors.
 * From the repository root, with OpenSSL 3 and pkg-config:
 *   cc tools/check_vectors_openssl.c $(pkg-config --cflags --libs libcrypto) -o /tmp/check_vectors_openssl
 *   /tmp/check_vectors_openssl
 * Only this optional tool links against libcrypto. The low-level EC API
 * lets us supply the explicit project curve instead of a named NIST curve.
 */
#define OPENSSL_API_COMPAT 0x10101000L
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <openssl/bn.h>
#include <openssl/ec.h>
#include <openssl/ecdsa.h>
#include <openssl/err.h>
#include <openssl/sha.h>

#define testvectors ecdh_vectors
#include "../src/wycheproof/ecdh_secp384k1_test.h"
#undef testvectors
#define testvectors ecdsa_vectors
#include "../src/wycheproof/ecdsa_secp384k1_sha384_bitcoin_test.h"
#undef testvectors

#define COUNT(a) (sizeof(a) / sizeof((a)[0]))

static void require(int ok, const char *operation) {
    if (!ok) {
        fprintf(stderr, "%s failed\n", operation);
        ERR_print_errors_fp(stderr);
        exit(EXIT_FAILURE);
    }
}

/* The generated headers store offsets into concatenated byte arrays. */
static const unsigned char *slice(const unsigned char *data, size_t size, size_t offset, size_t len) {
    require(offset <= size && len <= size - offset, "fixture bounds check");
    return data + offset;
}

static EC_GROUP *make_group(BN_CTX *ctx) {
    EC_GROUP *group;
    EC_POINT *g;
    BIGNUM *p = BN_new(), *b = BN_new(), *zero = BN_new(), *gx = NULL, *order = NULL;
    require(p && b && zero, "allocate curve parameters");
    require(BN_set_bit(p, 384) && BN_sub_word(p, 25454517) && BN_set_word(b, 10), "set curve parameters");
    group = EC_GROUP_new_curve_GFp(p, zero, b, ctx);
    require(group != NULL, "create curve");
    g = EC_POINT_new(group);
    require(BN_hex2bn(&gx, "A7B1E206F9D3D7F8A4F19DE3DE57A6692A6877201701C7AF742DE371BCBBA9C4E77634F3FF4AD0C4A2BA9C395C21B3B7") &&
            BN_hex2bn(&order, "FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFE86E734718D057D608E6711619496B4993B7DDDC71B3D1467"), "read generator and order");
    require(g && EC_POINT_set_compressed_coordinates(group, g, gx, 0, ctx) &&
            EC_GROUP_set_generator(group, g, order, BN_value_one()) && EC_GROUP_check(group, ctx), "check curve");
    EC_POINT_free(g);
    BN_free(p);
    BN_free(b);
    BN_free(zero);
    BN_free(gx);
    BN_free(order);
    return group;
}

static int check_ecdh(const EC_GROUP *group, BN_CTX *ctx) {
    EC_POINT *point = EC_POINT_new(group);
    BIGNUM *scalar = BN_new(), *x = BN_new();
    size_t i;
    int failures = 0;
    require(point && scalar && x, "allocate ECDH state");
    for (i = 0; i < COUNT(ecdh_vectors); ++i) {
        const wycheproof_ecdh_testvector *v = &ecdh_vectors[i];
        const unsigned char *pk = slice(wycheproof_ecdh_public_keys, sizeof(wycheproof_ecdh_public_keys), v->pk_offset, v->pk_len);
        const unsigned char *sk = slice(wycheproof_ecdh_private_keys, sizeof(wycheproof_ecdh_private_keys), v->sk_offset, v->sk_len);
        const unsigned char *expected = slice(wycheproof_ecdh_shared_secrets, sizeof(wycheproof_ecdh_shared_secrets), v->shared_offset, v->shared_len);
        unsigned char shared[48];
        int valid, match;
        require(v->sk_len == sizeof(shared) && BN_bin2bn(sk, sizeof(shared), scalar), "read ECDH scalar");
        valid = !BN_is_zero(scalar) && BN_cmp(scalar, EC_GROUP_get0_order(group)) < 0 &&
                EC_POINT_oct2point(group, point, pk, v->pk_len, ctx) && !EC_POINT_is_at_infinity(group, point);
        match = valid == v->expected_result;
        if (valid) {
            require(EC_POINT_mul(group, point, NULL, point, scalar, ctx) &&
                    EC_POINT_get_affine_coordinates(group, point, x, NULL, ctx) &&
                    BN_bn2binpad(x, shared, sizeof(shared)) == sizeof(shared), "derive ECDH coordinate");
            match = match && v->shared_len == sizeof(shared) && memcmp(shared, expected, sizeof(shared)) == 0;
        }
        if (!match) {
            fprintf(stderr, "ECDH tcId %d mismatch\n", v->wycheproof_tcid);
            ++failures;
        }
        ERR_clear_error();
    }
    EC_POINT_free(point);
    BN_free(scalar);
    BN_free(x);
    return failures;
}

static int check_ecdsa(const EC_GROUP *group, BN_CTX *ctx) {
    EC_KEY *key = EC_KEY_new();
    EC_POINT *point = EC_POINT_new(group);
    BIGNUM *half_order = BN_new();
    size_t i;
    int failures = 0;
    require(key && point && half_order && EC_KEY_set_group(key, group) &&
            BN_rshift1(half_order, EC_GROUP_get0_order(group)), "prepare ECDSA verifier");
    for (i = 0; i < COUNT(ecdsa_vectors); ++i) {
        const wycheproof_ecdsa_testvector *v = &ecdsa_vectors[i];
        const unsigned char *pk = slice(wycheproof_ecdsa_public_keys, sizeof(wycheproof_ecdsa_public_keys), v->pk_offset, 97);
        const unsigned char *msg = slice(wycheproof_ecdsa_messages, sizeof(wycheproof_ecdsa_messages), v->msg_offset, v->msg_len);
        const unsigned char *der = slice(wycheproof_ecdsa_signatures, sizeof(wycheproof_ecdsa_signatures), v->sig_offset, v->sig_len);
        const unsigned char *cursor = der;
        unsigned char digest[SHA384_DIGEST_LENGTH], *canonical = NULL;
        ECDSA_SIG *sig;
        int valid = 0;
        require(EC_POINT_oct2point(group, point, pk, 97, ctx) && EC_KEY_set_public_key(key, point), "read ECDSA fixture key");
        require(SHA384(msg, v->msg_len, digest) != NULL, "hash fixture message");
        sig = d2i_ECDSA_SIG(NULL, &cursor, (long)v->sig_len);
        if (sig && cursor == der + v->sig_len) {
            int len = i2d_ECDSA_SIG(sig, &canonical);
            require(len > 0, "encode ECDSA signature");
            if ((size_t)len == v->sig_len && memcmp(der, canonical, v->sig_len) == 0) {
                valid = ECDSA_do_verify(digest, sizeof(digest), sig, key);
                require(valid >= 0, "verify ECDSA signature");
                if (valid && BN_cmp(ECDSA_SIG_get0_s(sig), half_order) > 0) {
                    printf("ECDSA tcId %lu: valid signature, rejected by low-S policy\n", (unsigned long)i + 1);
                    valid = 0;
                }
            }
        }
        if (valid != v->expected_verify) {
            fprintf(stderr, "ECDSA tcId %lu mismatch\n", (unsigned long)i + 1);
            ++failures;
        }
        OPENSSL_free(canonical);
        ECDSA_SIG_free(sig);
        ERR_clear_error();
    }
    EC_POINT_free(point);
    EC_KEY_free(key);
    BN_free(half_order);
    return failures;
}

int main(void) {
    BN_CTX *ctx = BN_CTX_new();
    EC_GROUP *group;
    int failures;
    require(ctx != NULL, "allocate BN context");
    group = make_group(ctx);
    failures = check_ecdh(group, ctx);
    failures += check_ecdsa(group, ctx);
    printf("%s: %lu ECDH, %lu ECDSA, %d mismatches\n", OpenSSL_version(OPENSSL_VERSION),
           (unsigned long)COUNT(ecdh_vectors), (unsigned long)COUNT(ecdsa_vectors), failures);
    EC_GROUP_free(group);
    BN_CTX_free(ctx);
    return failures ? EXIT_FAILURE : EXIT_SUCCESS;
}
