# oracle/c_harness — C-side differential driver against the official C reference

`rs_driver.c` is a read-only driver over the official C reference
(pqc-hqc/hqc @ 06567ccbad10580d78dd7863b15d23f41076d57f, tag v5.1.0); it
only `#include`s and calls it — the reference is never modified. It re-runs the
same 2020/2028/2036 structured+seeded-LCG zero-error roundtrip cases as the
Rust harness in ../rs_rust/ (same seed 0x1122334455667788, same case order,
same FNV-1a-64 hashing) and prints per-case hashes plus a TOTAL line.

Build & run (from the repository root, with HQC_REF pointing at a read-only
clone of the reference at the pinned commit):

    make c-oracle HQC_REF=/path/to/hqc-clone

Expected output:

    == hqc-1
    TOTAL,2020,0
    == hqc-3
    TOTAL,2028,0
    == hqc-5
    TOTAL,2036,0

(6084 ok / 0 fail total; every case checks decoded-message identity AND that
the codeword was not modified by decoding, with `memcmp` pre/post.)

Equivalent manual build per parameter set N in {1,3,5}:

    gcc -O2 -I $HQC_REF/src/ref -I $HQC_REF/src/ref/hqc-$N \
        -I $HQC_REF/src/common -I $HQC_REF/src/common/hqc-$N \
        rs_driver.c $HQC_REF/src/ref/reed_solomon.c $HQC_REF/src/ref/gf.c \
        $HQC_REF/src/common/crypto_memset.c -o rs_d$N

Codeword-hash note: the C reference stores the codeword in 64-bit-word-padded
buffers, so the C driver's codeword hash covers the word-padded buffer, while
the Rust harness hashes exactly PARAM_N1 bytes; the per-case **message hashes**
(PARAM_K bytes on both sides) are directly comparable across the two runs —
`compare_rust_c.py` does that comparison:

    cd ../rs_rust && cargo test --lib rs_zero_error -- --nocapture --test-threads=1 > /tmp/rust.out
    (cd .. && make c-oracle HQC_REF=/path/to/hqc-clone) > /tmp/c.out
    python3 compare_rust_c.py --rust /tmp/rust.out --c1 <(./rs_d1) --c3 <(./rs_d3) --c5 <(./rs_d5)

(note: the Rust CASE lines and the C PARAM_SET lines carry the same
msg-identity FNV-1a-64 hashes in the same case order).
