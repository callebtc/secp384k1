#!/usr/bin/env bash
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
LEAN_DIR="$(cd "${SCRIPT_DIR}/.." && pwd)"
REPO_DIR="$(cd "${LEAN_DIR}/.." && pwd)"
LEAN_BIN="${LEAN_DIR}/.lake/build/bin/secp384k1_diff"
C_BIN="${SCRIPT_DIR}/diff_test"

if [[ ! -x "${LEAN_BIN}" ]]; then
  echo "Lean executable not found at ${LEAN_BIN}; run 'lake build' in ${LEAN_DIR} first." >&2
  exit 1
fi

SANITIZERS="${SANITIZERS:-undefined}"

echo "Compiling C90 differential harness with -DVERIFY -DSECP384K1_WIDEMUL_INT128 -fsanitize=${SANITIZERS} ..."
clang -O2 -Wall -Wextra -Wno-unused-function \
  -DVERIFY -DSECP384K1_WIDEMUL_INT128 \
  -DENABLE_MODULE_ECDH -DENABLE_MODULE_RECOVERY \
  -DENABLE_MODULE_EXTRAKEYS -DENABLE_MODULE_SCHNORRSIG \
  -DENABLE_MODULE_MUSIG -DENABLE_MODULE_ELLSWIFT \
  -DENABLE_MODULE_SILENTPAYMENTS \
  -DECMULT_WINDOW_SIZE=15 -DECMULT_GEN_PREC_BITS=4 \
  -fsanitize="${SANITIZERS}" \
  -I"${REPO_DIR}/src" -I"${REPO_DIR}/include" \
  "${SCRIPT_DIR}/diff_test.c" \
  "${REPO_DIR}/src/precomputed_ecmult.c" \
  "${REPO_DIR}/src/precomputed_ecmult_gen.c" \
  -o "${C_BIN}"

echo "Running Lean 4 verified reference -> C90 (64-bit) differential test..."
"${LEAN_BIN}" | "${C_BIN}"
rm -f "${C_BIN}"

C_BIN_32="${SCRIPT_DIR}/diff_test_32"
echo "Compiling C90 32-bit differential harness with -DVERIFY -DUSE_FORCE_WIDEMUL_INT64 -fsanitize=${SANITIZERS} ..."
clang -O2 -Wall -Wextra -Wno-unused-function \
  -DVERIFY -DUSE_FORCE_WIDEMUL_INT64 \
  -DECMULT_WINDOW_SIZE=15 -DECMULT_GEN_PREC_BITS=4 \
  -fsanitize="${SANITIZERS}" \
  -I"${REPO_DIR}/src" -I"${REPO_DIR}/include" \
  "${SCRIPT_DIR}/diff_test_32.c" \
  "${REPO_DIR}/src/precomputed_ecmult.c" \
  "${REPO_DIR}/src/precomputed_ecmult_gen.c" \
  -o "${C_BIN_32}"

echo "Running Lean 4 verified reference -> C90 (32-bit) differential test..."
"${LEAN_BIN}" | "${C_BIN_32}"
rm -f "${C_BIN_32}"

API_BIN_64="${SCRIPT_DIR}/api_test_64"
echo "Compiling public C-API end-to-end test (64-bit) with -DVERIFY -fsanitize=${SANITIZERS} ..."
clang -O2 -Wall -Wextra -Wno-unused-function \
  -DVERIFY -DSECP384K1_WIDEMUL_INT128 \
  -DENABLE_MODULE_ECDH -DENABLE_MODULE_RECOVERY \
  -DENABLE_MODULE_EXTRAKEYS -DENABLE_MODULE_SCHNORRSIG \
  -DECMULT_WINDOW_SIZE=15 -DECMULT_GEN_PREC_BITS=4 \
  -fsanitize="${SANITIZERS}" \
  -I"${REPO_DIR}/src" -I"${REPO_DIR}/include" \
  "${SCRIPT_DIR}/api_test.c" \
  "${REPO_DIR}/src/secp384k1.c" \
  "${REPO_DIR}/src/precomputed_ecmult.c" \
  "${REPO_DIR}/src/precomputed_ecmult_gen.c" \
  -o "${API_BIN_64}"
"${API_BIN_64}"
rm -f "${API_BIN_64}"

API_BIN_32="${SCRIPT_DIR}/api_test_32"
echo "Compiling public C-API end-to-end test (32-bit) with -DVERIFY -DUSE_FORCE_WIDEMUL_INT64 -fsanitize=${SANITIZERS} ..."
clang -O2 -Wall -Wextra -Wno-unused-function \
  -DVERIFY -DUSE_FORCE_WIDEMUL_INT64 \
  -DENABLE_MODULE_ECDH -DENABLE_MODULE_RECOVERY \
  -DENABLE_MODULE_EXTRAKEYS -DENABLE_MODULE_SCHNORRSIG \
  -DECMULT_WINDOW_SIZE=15 -DECMULT_GEN_PREC_BITS=4 \
  -fsanitize="${SANITIZERS}" \
  -I"${REPO_DIR}/src" -I"${REPO_DIR}/include" \
  "${SCRIPT_DIR}/api_test.c" \
  "${REPO_DIR}/src/secp384k1.c" \
  "${REPO_DIR}/src/precomputed_ecmult.c" \
  "${REPO_DIR}/src/precomputed_ecmult_gen.c" \
  -o "${API_BIN_32}"
"${API_BIN_32}"
rm -f "${API_BIN_32}"
