/*
 * Public C-API end-to-end verification test (`include/secp384k1*.h` only).
 * Compiled and linked against `src/secp384k1.c` (with all 7 optional modules)
 * on both 64-bit (`SECP384K1_WIDEMUL_INT128`) and 32-bit (`USE_FORCE_WIDEMUL_INT64`)
 * backends under `-DVERIFY` and UBSan/ASan.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "secp384k1.h"
#include "secp384k1_ecdh.h"
#include "secp384k1_extrakeys.h"
#include "secp384k1_recovery.h"
#include "secp384k1_schnorrsig.h"

#define CHECK(cond) do { \
    if (!(cond)) { \
        fprintf(stderr, "API_TEST FAIL at %s:%d: %s\n", __FILE__, __LINE__, #cond); \
        return 1; \
    } \
} while (0)

int main(void) {
    secp384k1_context *ctx;
    unsigned char seed[48];
    unsigned char sk1[48], sk2[48], sk_sum[48], sk_zero[48];
    unsigned char msg[48], msg_bad[48], aux[48], tweak[48];
    secp384k1_pubkey pk1, pk2, pk_sum, pk_comb, pk_tweak, pk_parsed, pk_rec;
    const secp384k1_pubkey *pks[2];
    unsigned char comp[49], uncomp[97];
    size_t len;
    secp384k1_ecdsa_signature sig, sig_der, sig_cmp, sig_norm;
    unsigned char der[112], compact[96];
    secp384k1_ecdsa_recoverable_signature rsig, rsig2;
    int recid = -1, recid2 = -1;
    unsigned char ecdh1[48], ecdh2[48];
    secp384k1_keypair kp;
    secp384k1_xonly_pubkey xpk, xpk_parsed, xpk_tw;
    secp384k1_pubkey pk_tw_out;
    int parity = -1, tw_parity = -1;
    unsigned char xser[48], xser2[48], schnorr_sig[96];
    unsigned char tag_out1[48], tag_out2[48];
    const unsigned char tag[] = "BIP0340/challenge";
    int i;

    ctx = secp384k1_context_create(SECP384K1_CONTEXT_NONE);
    CHECK(ctx != NULL);

    memset(seed, 0x42, sizeof(seed));
    CHECK(secp384k1_context_randomize(ctx, seed) == 1);

    /* 1. Secret key validation */
    memset(sk_zero, 0, sizeof(sk_zero));
    CHECK(secp384k1_ec_seckey_verify(ctx, sk_zero) == 0);

    for (i = 0; i < 48; i++) {
        sk1[i] = (unsigned char)(0x11 + i);
        sk2[i] = (unsigned char)(0x55 + i);
        msg[i] = (unsigned char)(0xa0 + i);
        aux[i] = (unsigned char)(0x33 + i);
        tweak[i] = (unsigned char)(0x07 + i);
    }
    memcpy(msg_bad, msg, 48);
    msg_bad[0] ^= 0x01;

    CHECK(secp384k1_ec_seckey_verify(ctx, sk1) == 1);
    CHECK(secp384k1_ec_seckey_verify(ctx, sk2) == 1);

    /* 2. Pubkey creation, serialization (49B compressed & 97B uncompressed), parsing */
    CHECK(secp384k1_ec_pubkey_create(ctx, &pk1, sk1) == 1);
    CHECK(secp384k1_ec_pubkey_create(ctx, &pk2, sk2) == 1);

    len = sizeof(comp);
    CHECK(secp384k1_ec_pubkey_serialize(ctx, comp, &len, &pk1, SECP384K1_EC_COMPRESSED) == 1);
    CHECK(len == 49);
    CHECK(comp[0] == 0x02 || comp[0] == 0x03);
    CHECK(secp384k1_ec_pubkey_parse(ctx, &pk_parsed, comp, len) == 1);
    CHECK(secp384k1_ec_pubkey_cmp(ctx, &pk1, &pk_parsed) == 0);

    len = sizeof(uncomp);
    CHECK(secp384k1_ec_pubkey_serialize(ctx, uncomp, &len, &pk1, SECP384K1_EC_UNCOMPRESSED) == 1);
    CHECK(len == 97);
    CHECK(uncomp[0] == 0x04);
    CHECK(secp384k1_ec_pubkey_parse(ctx, &pk_parsed, uncomp, len) == 1);
    CHECK(secp384k1_ec_pubkey_cmp(ctx, &pk1, &pk_parsed) == 0);

    /* 3. Homomorphic key tweaking & pubkey combination: pub(sk1 + sk2) == pub(sk1) + pub(sk2) */
    memcpy(sk_sum, sk1, 48);
    CHECK(secp384k1_ec_seckey_tweak_add(ctx, sk_sum, sk2) == 1);
    CHECK(secp384k1_ec_pubkey_create(ctx, &pk_sum, sk_sum) == 1);

    pk_tweak = pk1;
    CHECK(secp384k1_ec_pubkey_tweak_add(ctx, &pk_tweak, sk2) == 1);
    CHECK(secp384k1_ec_pubkey_cmp(ctx, &pk_sum, &pk_tweak) == 0);

    pks[0] = &pk1;
    pks[1] = &pk2;
    CHECK(secp384k1_ec_pubkey_combine(ctx, &pk_comb, pks, 2) == 1);
    CHECK(secp384k1_ec_pubkey_cmp(ctx, &pk_sum, &pk_comb) == 0);

    /* 4. ECDSA sign, verify, DER & compact roundtrips, tamper rejection */
    CHECK(secp384k1_ecdsa_sign(ctx, &sig, msg, sk1, NULL, NULL) == 1);
    CHECK(secp384k1_ecdsa_verify(ctx, &sig, msg, &pk1) == 1);
    CHECK(secp384k1_ecdsa_verify(ctx, &sig, msg_bad, &pk1) == 0);
    CHECK(secp384k1_ecdsa_verify(ctx, &sig, msg, &pk2) == 0);
    CHECK(secp384k1_ecdsa_signature_normalize(ctx, &sig_norm, &sig) == 0);

    len = sizeof(der);
    CHECK(secp384k1_ecdsa_signature_serialize_der(ctx, der, &len, &sig) == 1);
    CHECK(secp384k1_ecdsa_signature_parse_der(ctx, &sig_der, der, len) == 1);
    CHECK(secp384k1_ecdsa_verify(ctx, &sig_der, msg, &pk1) == 1);

    CHECK(secp384k1_ecdsa_signature_serialize_compact(ctx, compact, &sig) == 1);
    CHECK(secp384k1_ecdsa_signature_parse_compact(ctx, &sig_cmp, compact) == 1);
    CHECK(secp384k1_ecdsa_verify(ctx, &sig_cmp, msg, &pk1) == 1);

    /* 5. ECDSA Recovery */
    CHECK(secp384k1_ecdsa_sign_recoverable(ctx, &rsig, msg, sk1, NULL, NULL) == 1);
    CHECK(secp384k1_ecdsa_recover(ctx, &pk_rec, &rsig, msg) == 1);
    CHECK(secp384k1_ec_pubkey_cmp(ctx, &pk1, &pk_rec) == 0);
    CHECK(secp384k1_ecdsa_recoverable_signature_serialize_compact(ctx, compact, &recid, &rsig) == 1);
    CHECK(secp384k1_ecdsa_recoverable_signature_parse_compact(ctx, &rsig2, compact, recid) == 1);
    CHECK(secp384k1_ecdsa_recoverable_signature_convert(ctx, &sig_cmp, &rsig2) == 1);
    CHECK(secp384k1_ecdsa_verify(ctx, &sig_cmp, msg, &pk1) == 1);
    (void)recid2;

    /* 6. ECDH symmetry */
    CHECK(secp384k1_ecdh(ctx, ecdh1, &pk2, sk1, NULL, NULL) == 1);
    CHECK(secp384k1_ecdh(ctx, ecdh2, &pk1, sk2, NULL, NULL) == 1);
    CHECK(memcmp(ecdh1, ecdh2, 48) == 0);

    /* 7. Extrakeys & x-only pubkey tweaking */
    CHECK(secp384k1_keypair_create(ctx, &kp, sk1) == 1);
    CHECK(secp384k1_keypair_xonly_pub(ctx, &xpk, &parity, &kp) == 1);
    CHECK(secp384k1_xonly_pubkey_serialize(ctx, xser, &xpk) == 1);
    CHECK(secp384k1_xonly_pubkey_parse(ctx, &xpk_parsed, xser) == 1);
    CHECK(secp384k1_xonly_pubkey_cmp(ctx, &xpk, &xpk_parsed) == 0);
    CHECK(secp384k1_xonly_pubkey_tweak_add(ctx, &pk_tw_out, &xpk, tweak) == 1);
    CHECK(secp384k1_xonly_pubkey_from_pubkey(ctx, &xpk_tw, &tw_parity, &pk_tw_out) == 1);
    CHECK(secp384k1_xonly_pubkey_serialize(ctx, xser2, &xpk_tw) == 1);
    CHECK(secp384k1_xonly_pubkey_tweak_add_check(ctx, xser2, tw_parity, &xpk, tweak) == 1);

    /* 8. BIP-340 Schnorr (48-byte message, 96-byte signature) */
    CHECK(secp384k1_schnorrsig_sign48(ctx, schnorr_sig, msg, &kp, aux) == 1);
    CHECK(secp384k1_schnorrsig_verify(ctx, schnorr_sig, msg, 48, &xpk) == 1);
    CHECK(secp384k1_schnorrsig_verify(ctx, schnorr_sig, msg_bad, 48, &xpk) == 0);
    schnorr_sig[0] ^= 0x01;
    CHECK(secp384k1_schnorrsig_verify(ctx, schnorr_sig, msg, 48, &xpk) == 0);

    /* 9. Tagged SHA-384 determinism */
    CHECK(secp384k1_tagged_sha384(ctx, tag_out1, tag, sizeof(tag) - 1, msg, 48) == 1);
    CHECK(secp384k1_tagged_sha384(ctx, tag_out2, tag, sizeof(tag) - 1, msg, 48) == 1);
    CHECK(memcmp(tag_out1, tag_out2, 48) == 0);

    secp384k1_context_destroy(ctx);
    printf("ALL PUBLIC C-API END-TO-END TESTS PASSED (context, pubkey, tweak, ecdsa, der, recovery, ecdh, extrakeys, schnorrsig, tagged_sha384).\n");
    return 0;
}
