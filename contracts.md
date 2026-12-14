# HQC RM/RS decoder — Contracts (written BEFORE any Charon/Aeneas extraction)

Environment pinning (verified live 2026-12-13):
- RustCrypto/KEMs cloned at pinned commit `9bcd024f0d18641e967ce1e05e86acad31b4ddaf` (checkout verified: `git rev-parse HEAD` == pin). Crate: `hqc-kem` v0.1.0-rc.2, edition 2024, rust-version 1.89, "Pure Rust implementation of HQC-KEM as described in FIPS 207" — a from-scratch Rust implementation (`src/` contains reed_muller.rs, reed_solomon.rs, gf256.rs, fft.rs, code.rs; no C FFI).
- Official C reference: gitlab.com/pqc-hqc/hqc at pinned commit `06567ccbad10580d78dd7863b15d23f41076d57f` = tag **v5.1.0** (verified live, read-only oracle).
- Spec PDF sha256 verified: `174186cb5fdc0108aad914391360c222f52ea533bfb406146fac124b3a25406d` == operator-stated value, file at task uploads/hqc_specifications_2025_08_22.pdf. §3.4 skimmed (pp. 17–22): external RS dim 32 over F256; internal RM(1,7) = [128,8,64], duplicated 3× (HQC-128) or 5× (HQC-3/5); ML decoding via fast Hadamard transform (Green machine); RM dmin = 2^(m−r).

---

## Contract 1 (stated verbatim BEFORE extraction)

> **∀ m : byte, reed_muller_decode(reed_muller_encode(m)) = m — zero-error case.**

Formally for Lean extraction, per actual Rust signatures:

> For every `message : u8` (all 256 values), let `cword := encode_single message : [u64;2]`
> (zero-error case: no bits flipped). Extending the 128-bit codeword to `mult` identical
> copies (mult = 3 or 5), `reed_muller_decode` over the concatenated codeword returns `message`.
> Equivalent finite statement: the decoded byte equals the input byte for all 256 inputs.

The Lean statement must be typed against the ACTUAL compiled signatures:

- `fn encode_single(message: u8) -> [u64; 2]` (private, reed_muller.rs:20)
- `fn hadamard_transform(expanded: &mut [i16; 128], transform: &mut [i16; 128])` (reed_muller.rs:46)
- `fn expand_and_sum(dest: &mut [i16; 128], src: &[u64], mult: usize)`
- `fn find_peaks(transform: &[i16; 128], _mult: usize) -> u8`
- `pub(crate) fn reed_muller_encode(cdw: &mut [u64], msg: &[u8], p: &HqcParameters)` (reed_muller.rs:119)
- `pub(crate) fn reed_muller_decode(msg: &mut [u8], cdw: &[u64], p: &HqcParameters)` (reed_muller.rs:141)
- `pub(crate) fn reed_solomon_encode(cdw: &mut [u8], msg: &[u8], p: &HqcParameters)` (reed_solomon.rs:13)
- `pub(crate) fn reed_solomon_decode(msg: &mut [u8], cdw: &mut [u8], p: &HqcParameters)` (reed_solomon.rs:215)
- `pub(crate) fn gf_mul(a: u16, b: u16) -> u16`, `gf_square`, `gf_inverse(a: u16) -> u16` (gf256.rs, irreducible poly 0x11D, α=2)
- `code.rs`: `pub(crate) fn code_encode(em: &mut [u64], m: &[u8], p: &HqcParameters)` = RS-encode then RM-encode; `pub(crate) fn code_decode(m: &mut [u8], em: &[u64], p: &HqcParameters)` = RM-decode then RS-decode.

Note: `encode_single` is **private** (no pub), and `reed_muller_{encode,decode}` take `&HqcParameters`.
Extraction must expose `HqcParameters` (params.rs) with `n1, n2, k, delta, fft` fields
(HQC-128: n1=46,n2=384,k=16,delta=15,fft=4; HQC-192: 56,640,24,16,5; HQC-256: 90,640,32,29,5).
`reed_muller.rs` also depends on `ctutils::Choice` (constant-time select helpers, `from_u16_lsb`, `from_u16_lt`, `u16_mask`, `neg`, `to_u8`) — an external-crate dependency that extraction must handle.
`reed_solomon.rs` additionally depends on `crate::fft` (fft.rs) for root-finding.

## Contract 2 (stretch; stated verbatim BEFORE extraction)

> **∀ m and error patterns e with Hamming weight < X (per 128-bit RM symbol block),
> reed_muller_decode(reed_muller_encode(m) XOR e) = m.**

Value of X and justification: the spec (§3.4.3, p.21) states RM(1,7) = [128, 8, 64], and
§3.4.3 gives the general RM(r,m) minimum distance dmin = 2^(m−r); for m=7, r=1 this is 2^6 = 64.
The standard hard worst-case nearest-neighbour guarantee of a binary code with minimum
distance d is t = ⌊(d−1)/2⌋.

**⚠ Discrepancy flagged for the planner (honesty discipline):** goal #10773's text asserts
X = 32 "guaranteed by minimum distance 64". The standard hard guarantee valid for ALL
weight-w patterns is t = ⌊64/2⌋ − 1 = **31** for RM(1,7) (a weight-32 error can produce an exact
tie between two codewords at distance 32 each — uniqueness is not guaranteed). The contracts
below therefore state the **guaranteed** value X = 31 per 128-bit RM symbol block; X = 32 is
the d/2 boundary where ties begin and is claimed only if differential testing shows the
actual `find_peaks` tie-break ("first coefficient on ties", reed_muller.rs:103) still decodes —
that would be an implementation-specific stronger property, provable by exhaustively
checking 256×(128 choose ·) ≤ 2^128_CASES... infeasible beyond sampling; hence the provable
contract is X = 31, with X = 32 reportable only as sampled corroboration, not proven.

(Forms of Contract 2 as typed against the code: `expand_and_sum` sums mult copies, so the
error is effectively the per-block majority of bit errors; the property is asserted on the
zero-error-expanded accumulated array with ≤31 flipped accumulated bits.)

---

## Scope boundary (stated verbatim as required)

The FULL probabilistic Decoding Failure Rate analysis (spec §6.1, binary-symmetric-channel
approximation of the whole scheme's error vector e′ = x·r2 − r1·y + e, ~2^−128 target) is
OUT OF SCOPE. Only the deterministic, decoder-local Contracts 1 and 2 above are formalized.

## Environment note

`cargo`/`rustc` are NOT installed in this worker's environment (only git + Lean toolchains
~/.elan/v4.34–4.36). Rust/cargo-test work (intent 10777) and Charon/Aeneas installs (intent
10778) must provision Rust themselves; this intent's deliverables are the contracts + pinned
checkouts above.

---

## Contract 3 (Reed-Solomon; stated verbatim BEFORE extraction/proof, intent #10796, 2026-12-13)

> **For every message msg of length p.k = 32 bytes (HQC's RS dimension, all three parameter
> sets), in the zero-error case, reed_solomon_decode(reed_solomon_encode(msg)) = msg — the
> systematically-encoded codeword is passed through unchanged.**

Typed against the ACTUAL signatures (hqc-kem/src/reed_solomon.rs @ KEMs 9bcd024f...):
- `reed_solomon_encode(cdw: &mut [u8], msg: &[u8], p: &HqcParameters)` (reed_solomon.rs:13)
- `reed_solomon_decode(msg: &mut [u8], cdw: &mut [u8], p: &HqcParameters)` (reed_solomon.rs:215)

### Source-confirmed structure (read before extraction, intent #10796)

1. **Systematic encoding confirmed**: `reed_solomon_encode` is a standard LFSR parity
   generator over parity positions cdw[0..n1-k], then the LAST statement
   `cdw[p.n1 - p.k..p.n1].copy_from_slice(&msg[..p.k]);` (reed_solomon.rs:30) copies msg
   verbatim into the high positions [n1-k .. n1-1]. So the encoder's message copy is literal.
2. **NO zero-syndrome early exit**: `reed_solomon_decode` (reed_solomon.rs:215-246) unconditionally
   runs compute_syndromes (:228), compute_elp (:232), fft::fft + fft_retrieve_error_poly
   (:235-236), compute_z_poly (:239), compute_error_values (:242), XORs error_values
   into cdw (:244) and reads the message back with
   `msg[..p.k].copy_from_slice(&cdw[p.parity_len..parity_len+p.k])` (:247 equivalent:
   `msg[..p.k].copy_from_slice(&cdw[parity_len..parity_len + p.k])` where parity_len = 2*p.delta).
   The read-back positions [2δ .. 2δ+k) coincide with the systematic positions [n1-k .. n1)
   because k = n1 - 2*delta for all three HQC parameter sets (delta = (n1-k)/2).
3. **Therefore Contract 3 reduces to**: (a) a full-domain read-back identity (trivial array
   copy/read-back once cdw is unchanged), PLUS (b) a zero-syndrome lemma: for a systematically
   encoded codeword all 2δ syndromes are zero, AND the identity σ ≡ 1 propagates through the
   constant-time pipeline so error_values ≡ 0:
   - compute_elp with d = 0 throughout: dd = gf_mul(0, gf_inverse(d_p)) = 0, and the update
     mask mask12 = lsb(d_nonzero & deg_grows) = 0 (d_nonzero = 0 since d = 0), so sigma is
     never updated; sigma ≡ 1, deg_sigma ≡ 0 by induction over mu (reed_solomon.rs:97-157).
   - compute_z_poly with degree = 0: all masks from_u16_le(i, 0) for i ≥ 1 are 0 ⇒
     z[0] = 1, z[i] = 0 for i ≥ 1 (reed_solomon.rs:124-141).
   - compute_error_values with error ≡ 0: found_mask = 0 ⇒ beta_j ≡ 0, delta_real_value = 0,
     e_j[i] masked by mask1 = 0 (i < 0 false), and the placement loop XORs found_mask-masked
     terms ⇒ error_values ≡ 0 (reed_solomon.rs:144-212). Note gf_inverse(0) = 0 by the
     addition chain (gf256.rs:57-82), so no division-by-zero hazard corrupts the argument.
   - The remaining non-trivial piece: the FFT-based root-finding (fft.rs) applied to σ ≡ 1
     must yield error ≡ 0 (fft_retrieve_error_poly); this is where genuine GF(256)/FFT
     algebra is needed and where the C reference (src/common/code.c FFT-REE path) is the oracle.
4. **No brute-force over 256^32**: the claim is over the full 256^32 message domain via the
   reduction above; no enumeration.

### Scope boundary (unchanged, restated)
Full probabilistic DFR analysis (spec §6.1) remains OUT OF SCOPE. Contract 3 is a
deterministic, decoder-local property. Outcome labels: verified / counterexample / unknown,
honestly per the theorem-proving skill; a sampling-only fallback (goal step 3(a)(b)) must be
explicitly labeled as sampling, not proof.

### Correction to Contract 3's parameter note (still BEFORE any proof work, intent #10796)
The RS dimension k differs per parameter set (params.rs + C reference parameters.h):
HQC-128 (n1=46, k=16, δ=15), HQC-192 (n1=56, k=24, δ=16), HQC-256 (n1=90, k=32, δ=29).
The goal text's "32 bytes" is the HQC-256 case; the contract is stated ∀ msg of length p.k
for each of the three parameter sets (the reduction in the section above is parameter-generic).
