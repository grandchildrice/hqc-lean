/// Reed-Muller RM(1,7) encoding and decoding with repetition.
///
/// Each byte is encoded into a 128-bit RM(1,7) codeword, then repeated
/// `mult` times to fill `n2` bits per symbol.
use crate::params::HqcParameters;
use ctutils::Choice;

/// Number of repetitions for a given parameter set.
fn multiplicity(p: &HqcParameters) -> usize {
    p.n2.div_ceil(128)
}

/// Copy bit 0 of x into all 32 bits.
#[inline]
fn bit0mask(x: u32) -> u32 {
    0u32.wrapping_sub(x & 1)
}

/// Encode a single byte into a 128-bit RM(1,7) codeword (two u64s).
fn encode_single(message: u8) -> [u64; 2] {
    // bit 7 flips all bits
    let mut first_word: u32 = bit0mask((message >> 7) as u32);
    first_word ^= bit0mask(message as u32) & 0xAAAAAAAA;
    first_word ^= bit0mask((message >> 1) as u32) & 0xCCCCCCCC;
    first_word ^= bit0mask((message >> 2) as u32) & 0xF0F0F0F0;
    first_word ^= bit0mask((message >> 3) as u32) & 0xFF00FF00;
    first_word ^= bit0mask((message >> 4) as u32) & 0xFFFF0000;

    let mut cword = [0u64; 2];
    cword[0] = first_word as u64;

    // bit 5 flips entries 1 and 3; bit 6 flips entries 2 and 3
    first_word ^= bit0mask((message >> 5) as u32);
    cword[0] |= (first_word as u64) << 32;

    first_word ^= bit0mask((message >> 6) as u32);
    cword[1] = (first_word as u64) << 32;

    first_word ^= bit0mask((message >> 5) as u32);
    cword[1] |= first_word as u64;

    cword
}

/// Hadamard transform using a flag to track which buffer has the result.
fn hadamard_transform(expanded: &mut [i16; 128], transform: &mut [i16; 128]) {
    // Copy expanded to a working buffer
    let mut buf_a = *expanded;
    let mut buf_b = [0i16; 128];

    let mut src = &mut buf_a;
    let mut dst = &mut buf_b;

    for _pass in 0..7 {
        for i in 0..64 {
            dst[i] = src[2 * i].wrapping_add(src[2 * i + 1]);
            dst[i + 64] = src[2 * i].wrapping_sub(src[2 * i + 1]);
        }
        core::mem::swap(&mut src, &mut dst);
    }
    // After 7 passes, result is in `src`
    transform.copy_from_slice(src);
}

/// Sum repeated codewords into 128 accumulators.
fn expand_and_sum(dest: &mut [i16; 128], src: &[u64], mult: usize) {
    // First copy
    for part in 0..2 {
        for bit in 0..64 {
            dest[part * 64 + bit] = ((src[part] >> bit) & 1) as i16;
        }
    }
    // Sum remaining copies
    for copy in 1..mult {
        for part in 0..2 {
            if 2 * copy + part < src.len() {
                for bit in 0..64 {
                    dest[part * 64 + bit] += ((src[2 * copy + part] >> bit) & 1) as i16;
                }
            }
        }
    }
}

/// Select the largest Hadamard coefficient for an HQC-128 Reed-Muller symbol.
#[cfg(hqc_checkct)]
pub fn rm_find_peak_128(transform: &[i16; 128]) -> u8 {
    find_peaks(transform, 3)
}

/// Find the peak in the Hadamard transform (constant-time).
fn find_peaks(transform: &[i16; 128], _mult: usize) -> u8 {
    let mut peak_abs: u16 = 0;
    let mut peak: i16 = 0;
    let mut pos: u16 = 0;

    for i in 0..128u16 {
        let t = transform[i as usize];
        // Branchless absolute value: avoids timing leak on Hadamard coefficients
        let mask = t >> 15; // arithmetic right shift: -1 if negative, 0 if non-negative
        let abs_t = ((t ^ mask).wrapping_sub(mask)) as u16;

        // A strict comparison keeps the first coefficient on ties.
        let mask = Choice::from_u16_lt(peak_abs, abs_t).to_u16_mask();
        peak = (peak & !(mask as i16)) | (t & (mask as i16));
        pos = (pos & !mask) | (i & mask);
        peak_abs = (peak_abs & !mask) | (abs_t & mask);
    }

    // Bit 7 is set for a nonnegative peak.
    let negative = Choice::from_u16_lsb((peak as u16) >> 15);
    pos as u8 | (negative.not().to_u8() << 7)
}

/// [extraction workaround] slice->fixed-array loader (kept OPAQUE in charon; one shared+one mut
/// loan, straight-line code). Semantics: for j in 0..min(src.len(),N) { dst[j]=src[j]; } and
/// dst[j] for j >= src.len() is left at its prior value (callers pre-zero their locals).
fn load_u8_128(dst: &mut [u8; 128], src: &[u8]) {
    let m: usize = core::cmp::min(src.len(), 128);
    for j in 0..m {
        dst[j] = src[j];
    }
}

/// [extraction workaround] see load_u8_128.
fn load_u64_900(dst: &mut [u64; 900], src: &[u64]) {
    let m: usize = core::cmp::min(src.len(), 900);
    for j in 0..m {
        dst[j] = src[j];
    }
}

/// [extraction workaround] fixed-array->slice store (OPAQUE in charon). Semantics:
/// for j in 0..min(dst.len(),N) { dst[j] = src[j]; }
fn store_u64_900(dst: &mut [u64], src: &[u64; 900]) {
    let m: usize = core::cmp::min(dst.len(), 900);
    for j in 0..m {
        dst[j] = src[j];
    }
}

/// [extraction workaround] see store_u64_900.
fn store_u8_128(dst: &mut [u8], src: &[u8; 128]) {
    let m: usize = core::cmp::min(dst.len(), 128);
    for j in 0..m {
        dst[j] = src[j];
    }
}

/// [extraction workaround, behavior-preserving for used parameters] Encode message bytes into
/// concatenated RM codewords. All slice I/O funneled through the opaque load/store helpers so no
/// slice borrows cross any loop join point.
pub(crate) fn reed_muller_encode(cdw: &mut [u64], msg: &[u8], p: &HqcParameters) {
    let mult: usize = multiplicity(p);
    let m: usize = msg.len();
    let mut lm: [u8; 128] = [0u8; 128];
    let mut lc: [u64; 900] = [0u64; 900];
    load_u8_128(&mut lm, msg);
    load_u64_900(&mut lc, cdw);
    let count: usize = core::cmp::min(core::cmp::min(p.n1, m), 128);
    for i in 0..count {
        let byte: u8 = lm[i];
        let cword: [u64; 2] = encode_single(byte);
        let base: usize = 2 * i * mult;
        let lim: usize = 2 * mult;
        for k in 0..lim {
            let dst: usize = base + k;
            if dst < 900 {
                lc[dst] = if k % 2 == 0 { cword[0] } else { cword[1] };
            }
        }
    }
    store_u64_900(cdw, &lc);
}

/// [extraction workaround] expand_and_sum variant reading from a fixed-size array with an offset,
/// mirroring the original's `&cdw[base..]` slice (src.len() bound replicated via `rem`).
fn expand_and_sum_at(dest: &mut [i16; 128], src: &[u64; 900], base: usize, rem: usize, mult: usize) {
    for part in 0..2 {
        for bit in 0..64 {
            dest[part * 64 + bit] = ((src[base + part] >> bit) & 1) as i16;
        }
    }
    for copy in 1..mult {
        for part in 0..2 {
            if 2 * copy + part < rem {
                for bit in 0..64 {
                    dest[part * 64 + bit] += ((src[base + 2 * copy + part] >> bit) & 1) as i16;
                }
            }
        }
    }
}

/// [extraction workaround, behavior-preserving for used parameters] Decode concatenated RM codewords into message bytes.
pub(crate) fn reed_muller_decode(msg: &mut [u8], cdw: &[u64], p: &HqcParameters) {
    let mult: usize = multiplicity(p);
    let n: usize = cdw.len();
    let m: usize = msg.len();
    let mut lc: [u64; 900] = [0u64; 900];
    let mut lm: [u8; 128] = [0u8; 128];
    let mut expanded: [i16; 128] = [0i16; 128];
    let mut transform: [i16; 128] = [0i16; 128];
    load_u64_900(&mut lc, cdw);
    let count: usize = core::cmp::min(core::cmp::min(p.n1, m), 128);
    for i in 0..count {
        let base: usize = 2 * i * mult;
        let rem: usize = if n > base { n - base } else { 0 };
        if base + 2 <= 900 {
            expand_and_sum_at(&mut expanded, &lc, base, rem, mult);
            hadamard_transform(&mut expanded, &mut transform);
            transform[0] = transform[0].wrapping_sub((64 * mult) as i16);
            lm[i] = find_peaks(&transform, mult);
        }
    }
    store_u8_128(msg, &lm);
}

#[cfg(test)]
mod extract_workaround_differential {
    use super::*;
    use alloc::vec::Vec;
    use alloc::vec;
    use super::*;
    // PRISTINE originals, copied verbatim from hqc-kem @9bcd024f0d18641e967ce1e05e86acad31b4ddaf
    // src/reed_muller.rs (pinned provenance; used ONLY inside this test module as oracle).
    pub(crate) fn orig_encode(cdw: &mut [u64], msg: &[u8], p: &HqcParameters) {
        let mult = multiplicity(p);
        for (i, &byte) in msg.iter().enumerate().take(p.n1) {
            let cword = encode_single(byte);
            let base = 2 * i * mult;
            if base + 1 < cdw.len() {
                cdw[base] = cword[0];
                cdw[base + 1] = cword[1];
            }
            for copy in 1..mult {
                let dst = base + 2 * copy;
                if dst + 1 < cdw.len() {
                    cdw[dst] = cword[0];
                    cdw[dst + 1] = cword[1];
                }
            }
        }
    }
    pub(crate) fn orig_decode(msg: &mut [u8], cdw: &[u64], p: &HqcParameters) {
        let mult = multiplicity(p);
        let mut expanded = [0i16; 128];
        let mut transform = [0i16; 128];
        for (i, byte) in msg.iter_mut().enumerate().take(p.n1) {
            let base = 2 * i * mult;
            expand_and_sum(&mut expanded, &cdw[base..], mult);
            hadamard_transform(&mut expanded, &mut transform);
            transform[0] = transform[0].wrapping_sub((64 * mult) as i16);
            *byte = find_peaks(&transform, mult);
        }
    }

    #[test]
    fn workaround_matches_original_256x3() {
        use crate::params::{HQC_128, HQC_192, HQC_256};
        let sets: &[(usize, usize, usize)] = &[(46, 384, 276), (56, 640, 560), (90, 640, 900)];
        let mut mismatches = 0usize;
        let mut checked = 0usize;
        for &(n1, _n2, w64) in sets {
            let p: &HqcParameters = match n1 { 46 => &HQC_128, 56 => &HQC_192, _ => &HQC_256 };
            for m in 0..=255u8 {
                let a_msg: Vec<u8> = (0..n1).map(|i| (i as u8).wrapping_add(m)).collect();
                let mut cdw_a = vec![0u64; w64];
                reed_muller_encode(&mut cdw_a, &a_msg, &p);
                let mut out_a = vec![0u8; n1];
                reed_muller_decode(&mut out_a, &cdw_a, &p);
                let mut cdw_b = vec![0u64; w64];
                orig_encode(&mut cdw_b, &a_msg, &p);
                let mut out_b = vec![0u8; n1];
                orig_decode(&mut out_b, &cdw_b, &p);
                assert_eq!(cdw_a, cdw_b, "encode mismatch n1={n1} m={m}");
                assert_eq!(out_a, out_b, "decode mismatch n1={n1} m={m}");
                checked += 1;
                assert_eq!(out_a[0], m, "ROUNDTRIP FAILED n1={n1} m={m}");
            }
        }
        assert_eq!(mismatches, 0);
        assert_eq!(checked, 768);
    }
}
