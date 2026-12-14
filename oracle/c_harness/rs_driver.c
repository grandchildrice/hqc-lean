/* Differential oracle driver for Reed-Solomon (intent 10796).
 * READ-ONLY w.r.t. the official C reference (pqc-hqc hqc @ 06567cc..., v5.1.0):
 * this file only #includes and calls it. Zero-error roundtrip + FNV-1a hashes.
 * Build: gcc -O2 -I ref -I ref/hqc-1 rs_driver.c ref/reed_solomon.c ref/gf.c -o rs_driver_1
 */
#include <stdio.h>
#include <stdint.h>
#include <string.h>
#include "reed_solomon.h"
#include "parameters.h"

static uint64_t lcg_next(uint64_t *s) {
    *s = *s * 6364136223846793005ULL + 1442695040888963407ULL;
    return *s;
}
static uint64_t fnv(const uint8_t *b, size_t n) {
    uint64_t h = 0xcbf29ce484222325ULL;
    for (size_t i = 0; i < n; i++) { h ^= b[i]; h *= 0x100000001b3ULL; }
    return h;
}

int main(void) {
    static const size_t N_RANDOM = 2000;
    uint64_t total_ok = 0, total_fail = 0;
    /* structured: all-0, all-ff, i*7, 0x5a/0xa5, single 0xff at i, then LCG randoms */
    size_t n_struct = 4 + PARAM_K;
    size_t n_cases = n_struct + N_RANDOM;
    uint64_t seed = 0x1122334455667788ULL ^ (N_RANDOM * 0ULL);
    seed = 0x1122334455667788ULL; /* same base seed as Rust side */
    /* NOTE: Rust LCG is advanced only in the random phase; structured cases fixed. */
    for (size_t c = 0; c < n_cases; c++) {
        uint8_t msg_bytes[PARAM_K];
        size_t rs_k_words = (PARAM_K + 7) / 8;
        if (c == 0) memset(msg_bytes, 0, PARAM_K);
        else if (c == 1) memset(msg_bytes, 0xff, PARAM_K);
        else if (c == 2) for (size_t i = 0; i < PARAM_K; i++) msg_bytes[i] = (uint8_t)(i * 7);
        else if (c == 3) for (size_t i = 0; i < PARAM_K; i++) msg_bytes[i] = (i % 2 == 0) ? 0x5a : 0xa5;
        else if (c < n_struct) {
            memset(msg_bytes, 0, PARAM_K);
            msg_bytes[c - 4] = 0xff;
        } else {
            /* Rust advances LCG once per byte: (lcg.next() >> 24) as u8 */
            for (size_t i = 0; i < PARAM_K; i++) {
                uint64_t v = lcg_next(&seed);
                msg_bytes[i] = (uint8_t)(v >> 24);
            }
        }
        size_t RS_K_WORDS = (PARAM_K + 7) / 8;
        uint64_t msg_in[(PARAM_K + 7) / 8 + 1];
        memset(msg_in, 0, sizeof msg_in);
        memcpy(msg_in, msg_bytes, PARAM_K);
        memset(((uint8_t*)msg_in) + PARAM_K, 0, (rs_k_words * 8) - PARAM_K);

        uint64_t cdw[VEC_N1_SIZE_64];
        memset(cdw, 0, sizeof cdw);
        reed_solomon_encode(cdw, msg_in);
        uint8_t cdw_pre[VEC_N1_SIZE_64 * 8];
        memcpy(cdw_pre, cdw, VEC_N1_SIZE_64 * 8);
        uint64_t msg_out[RS_K_WORDS];
        memset(msg_out, 0, sizeof msg_out);
        reed_solomon_decode(msg_out, cdw);

        int ok = (memcmp(msg_out, msg_in, PARAM_K) == 0) &&
                 (memcmp(cdw, cdw_pre, VEC_N1_SIZE_64 * 8) == 0);
        printf("PARAM_SET,%zu,%s,%016llx,%016llx\n", c, ok ? "ok" : "FAIL",
               (unsigned long long)fnv(cdw_pre, VEC_N1_SIZE_64 * 8),
               (unsigned long long)fnv(msg_out, PARAM_K));
        ok ? total_ok++ : total_fail++;
    }
    printf("TOTAL,%zu,%zu\n", total_ok, total_fail);
    return 0;
}
