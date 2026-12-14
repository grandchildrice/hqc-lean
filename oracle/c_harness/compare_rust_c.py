#!/usr/bin/env python3
"""Compare the Rust-side and C-side per-case FNV-1a-64 message hashes.

Inputs:
  --rust FILE  output of  `cargo test --lib rs_zero_error -- --nocapture --test-threads=1`
               (oracle/rs_rust): CASE,<HQC-128|192|256>,<idx>: <cdw-hash>,<msg-hash>
  --cN FILE    output of oracle/c_harness/rs_dN (N = 1|3|5):
               PARAM_SET,<idx>,<ok|FAIL>,<cdw-hash-padded>,<msg-hash>

Both sides encode the same structured+seeded-LCG messages in the same order with
the same seed, so case (param-set, idx) must carry the same msg-identity hash.
The C reference pads codewords into 64-bit words, so only the message hashes are
byte-comparable across the two runs; codeword-unchanged is asserted separately
inside both drivers (memcmp pre/post on the C side, vector equality on the Rust
side).
"""
import argparse
import re
import sys

RUST_RE = re.compile(r"^CASE,(HQC-(128|192|256)),(\d+):\s*(0x[0-9a-f]+),([0-9a-f]{16})\s*$")
C_RE = re.compile(r"^PARAM_SET,(\d+),(ok|FAIL),([0-9a-f]{16}),([0-9a-f]{16})\s*$")
NAME_TO_N = {"HQC-128": "1", "HQC-192": "3", "HQC-256": "5"}


def parse_rust(path):
    out = {}
    for line in open(path, errors="replace"):
        m = RUST_RE.match(line.strip())
        if m:
            out[(NAME_TO_N[m.group(1)], int(m.group(3)))] = m.group(5)
    return out


def parse_c(path, n):
    out = {}
    fails = 0
    for line in open(path, errors="replace"):
        m = C_RE.match(line.strip())
        if m:
            if m.group(2) != "ok":
                fails += 1
            out[(n, int(m.group(1)))] = m.group(4)
    return out, fails


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--rust", required=True)
    ap.add_argument("--c1", required=True)
    ap.add_argument("--c3", required=True)
    ap.add_argument("--c5", required=True)
    a = ap.parse_args()

    rust = parse_rust(a.rust)
    c = {}
    c_fails = 0
    for n, path in (("1", a.c1), ("3", a.c3), ("5", a.c5)):
        part, fails = parse_c(path, n)
        c.update(part)
        c_fails += fails

    common = sorted(set(rust) & set(c))
    mismatch = [k for k in common if rust[k] != c[k]]
    only_rust = sorted(set(rust) - set(c))
    only_c = sorted(set(c) - set(rust))

    print(f"rust cases parsed:  {len(rust)}")
    print(f"c cases parsed:     {len(c)}  (non-ok C lines: {c_fails})")
    print(f"compared:          {len(common)}")
    print(f"hash mismatches:   {len(mismatch)}")
    if only_rust:
        print(f"rust-only cases:   {len(only_rust)} (first: {only_rust[:3]})")
    if only_c:
        print(f"c-only cases:      {len(only_c)} (first: {only_c[:3]})")
    if mismatch:
        for k in mismatch[:5]:
            print(f"  MISMATCH {k}: rust={rust[k]} c={c[k]}")
        sys.exit(1)
    print("VERDICT: message-identity FNV-1a-64 hashes agree on every compared case" if
          (common and not mismatch) else "VERDICT: nothing compared")


if __name__ == "__main__":
    main()
