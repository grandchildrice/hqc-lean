//! TEST/EXTRACTION-ONLY workaround module (intent i10804, Contract 3 deepened attempt).
//!
//! Byte-for-byte behavioral clones of `reed_solomon.rs`'s five extraction-blocked
//! functions, refactored into Aeneas-digestible shapes (Charon 0.1.313 /
//! Aeneas nightly-2026.11.07-c5eb4a2, same pinned pipeline as Contracts 1/2):
//!   1. No `&HqcParameters` parameter: that struct contains a nested reference
//!      ({rs_poly}: &'static [u8]), and a shared loan of it joined at a loop
//!      back-edge triggers Aeneas's "Joining region abstractions containing
//!      shared loans whose shared value contains borrows is not supported yet"
//!      (observed on compute_syndromes/compute_error_values/reed_solomon_decode
//!      and reed_muller_encode/decode). Instead the needed fields
//!      (n1, k, delta, rs_poly, fft) are passed individually; plain `&[u8]` /
//!      `&[u16]` slice parameters are known to pass the join
//!      (compute_z_poly precedent).
//!   2. `for k_idx in (1..m).rev()` (reed_solomon_encode shift register,
//!      `for i in (1..=max_delta).rev()` in compute_elp) -> "Unimplemented:
//!      rev loop"; rewritten as a forward loop with a one-value carry that
//!      reproduces the reverse-loop dataflow exactly (reads of old values).
//!   3. `for i in 1..=(mu + 1).min(max_delta)` (compute_elp) -> the `.min()`
//!      call in range-end position is not extractable; replaced by a
//!      precomputed `lim` bound.
//!   4. Slice copies (`fill`, `copy_from_slice`) -> explicit index loops.
//!
//! FIDELITY: `mod wa_fidelity` (appended to reed_solomon.rs, test-only)
//! differential-checks these clones against the pristine originals
//! byte-for-byte on structured + seeded-LCG inputs over all three HQC
//! parameter sets. The pinned hqc-kem source tree (commit
//! 9bcd024f0d18641e967ce1e05e86acad31b4ddaf) is not modified; this whole
//! directory is a local working copy.
use crate::fft;
use crate::gf256::{gf_mul, gf_inverse};
use crate::params::{MAX_DELTA, MAX_N1};

/// Clone of `reed_solomon::reed_solomon_encode` (Aeneas-digestible shape).
pub fn reed_solomon_encode_wa(
    cdw: &mut [u8],
    msg: &[u8],
    n1: usize,
    k: usize,
    rs_poly: &[u8],
) {
    // Clear output
    for i in 0..n1 {
        cdw[i] = 0;
    }

    for i in 0..k {
        // Snapshot the current state into a local fixed array first
        // (read-only loop: shared loans only), then write (mut-only loop).
        // Original inner loop was `for k_idx in (1..n1-k).rev()`, reading
        // the OLD cdw[k_idx-1] at each step; the snapshot preserves exactly
        // those old values for the forward write loop.
        let m = n1 - k;
        let mut tmp = [0u8; MAX_N1];
        for i in 0..m {
            tmp[i] = cdw[i];
        }
        let gate_value = msg[k - 1 - i] ^ tmp[m - 1];

        // Shift register: shift right by 1 and XOR with gate_value * g[k]
        // (write-only loop over cdw: mut loans only).
        for k_idx in 1..m {
            cdw[k_idx] = tmp[k_idx - 1] ^ gf_mul(gate_value as u16, rs_poly[k_idx] as u16) as u8;
        }
        cdw[0] = gf_mul(gate_value as u16, rs_poly[0] as u16) as u8;
    }

    // Copy message to high positions (systematic part)
    for i in 0..k {
        cdw[n1 - k + i] = msg[i];
    }
}

/// Clone of `reed_solomon::compute_syndromes` (no `&HqcParameters`).
pub fn compute_syndromes_wa(
    syndromes: &mut [u16],
    cdw: &[u8],
    n1: usize,
    delta: usize,
) {
    for i in 0..(2 * delta) {
        syndromes[i] = 0;
        for j in 1..n1 {
            // alpha^((i+1)*j)
            let pow = ((i + 1) * j) % 255;
            syndromes[i] ^= gf_mul(cdw[j] as u16, crate::gf256::GF_EXP[pow]);
        }
        syndromes[i] ^= cdw[0] as u16;
    }
}

/// Carried Berlekamp-Massey state for `compute_elp_wa` (one struct so the
/// per-iteration helper takes a single &mut loan instead of many).
#[derive(Clone, Copy)]
pub struct ElpStateWa {
    pub deg_sigma: u16,
    pub deg_sigma_p: u16,
    pub sigma_copy: [u16; MAX_DELTA + 1],
    pub x_sigma_p: [u16; MAX_DELTA + 1],
    pub pp: u16,
    pub d_p: u16,
    pub d: u16,
}

/// One iteration of the Berlekamp-Massey mu-loop (compute_elp_wa's body).
///
/// Aeneas cannot join the loan-state composition of the full mu-loop
/// (VSharedLoan vs VMutLoan, InterpMatchCtxs.ml:420); splitting each
/// iteration into its own function with a single &mut state loan restores a
/// joinable driver loop. Semantics are identical to the original loop body
/// (the last-iteration tail-skip is folded into an index clamp: the tail
/// state is dead after the loop, so executing it on the final iteration
/// changes no observable output).
fn elp_iter_wa(
    st: &mut ElpStateWa,
    sigma: &mut [u16],
    syndromes: &[u16],
    mu: usize,
    max_delta: usize,
) {
    // Save sigma (pre-update snapshot)
    let deg_sigma_copy_val = st.deg_sigma;
    for i in 0..max_delta {
        st.sigma_copy[i] = sigma[i];
    }

    let dd = gf_mul(st.d, gf_inverse(st.d_p));

    // Original: `for i in 1..=(mu + 1).min(max_delta)`
    let lim = if mu + 1 < max_delta { mu + 1 } else { max_delta };
    for i in 1..=lim {
        sigma[i] ^= gf_mul(dd, st.x_sigma_p[i]);
    }

    let deg_x = (mu as u16).wrapping_sub(st.pp);
    let deg_x_sigma_p = deg_x.wrapping_add(st.deg_sigma_p);

    // 1 if d != 0
    let d_nonzero = 0u16.wrapping_sub(st.d) >> 15;
    // 1 if deg_x_sigma_p > deg_sigma
    let deg_grows = st.deg_sigma.wrapping_sub(deg_x_sigma_p) >> 15;
    let mask12 = ctutils::Choice::from_u16_lsb(d_nonzero & deg_grows).to_u16_mask();

    st.deg_sigma ^= mask12 & (deg_x_sigma_p ^ st.deg_sigma);

    // Original: `break` here (skip tail on last iteration); the tail state
    // is dead after the loop so an unconditional tail with index clamping is
    // observably identical.
    st.pp ^= mask12 & ((mu as u16) ^ st.pp);
    st.d_p ^= mask12 & (st.d ^ st.d_p);

    // Original: `for i in (1..=max_delta).rev()` reading OLD x_sigma_p[i-1].
    // A loop-carried local (`prev`) triggers Aeneas's shared-vs-mut loan
    // join failure (m26 micro-probe); cloning the array first (m27
    // micro-probe) is dataflow-equivalent and extracts.
    let xp_old = st.x_sigma_p;
    for i in 1..=max_delta {
        st.x_sigma_p[i] = (mask12 & st.sigma_copy[i - 1]) ^ (!mask12 & xp_old[i - 1]);
    }
    st.x_sigma_p[0] = 0;

    st.deg_sigma_p ^= mask12 & (deg_sigma_copy_val ^ st.deg_sigma_p);

    // d recompute: read index clamped to stay in bounds on the final
    // iteration (where the original breaks out before this code).
    let nxt = if mu + 1 < 2 * max_delta { mu + 1 } else { lim };
    st.d = syndromes[nxt];
    for i in 1..=lim {
        st.d ^= gf_mul(sigma[i], syndromes[nxt - i]);
    }
}

/// Clone of `reed_solomon::compute_elp` (Berlekamp, constant-time), split as
/// driver loop + per-iteration helper for Aeneas digestibility. Returns
/// degree of sigma.
pub fn compute_elp_wa(
    sigma: &mut [u16],
    syndromes: &[u16],
    delta: usize,
) -> u16 {
    let max_delta = delta;
    let mut st = ElpStateWa {
        deg_sigma: 0,
        deg_sigma_p: 0,
        sigma_copy: [0u16; MAX_DELTA + 1],
        x_sigma_p: [0u16; MAX_DELTA + 1],
        pp: 0,
        d_p: 1,
        d: syndromes[0],
    };
    st.x_sigma_p[1] = 1;
    st.pp = 0u16.wrapping_sub(1); // -1 in u16

    // Original: bare `sigma[0] = 1;` (Aeneas: m10 wrapping)
    for idx in 0..1 {
        sigma[idx] = 1;
    }

    for mu in 0..(2 * max_delta) {
        elp_iter_wa(&mut st, sigma, syndromes, mu, max_delta);
    }

    st.deg_sigma
}

/// Clone of `reed_solomon::compute_error_values` (Forney, constant-time),
/// no `&HqcParameters`.
pub fn compute_error_values_wa(
    error_values: &mut [u16],
    z: &[u16],
    error: &[u8; 256],
    n1: usize,
    delta: usize,
) {
    let mut beta_j = [0u16; MAX_DELTA];
    let mut e_j = [0u16; MAX_DELTA];

    // Compute beta values (error locator field elements)
    let mut delta_counter: u16 = 0;
    for i in 0..n1 {
        let found_mask =
            0u16.wrapping_sub(((0i32.wrapping_sub(error[i] as i32)) as u32 >> 31) as u16);
        let mut local_found: u16 = 0;

        for j in 0..delta {
            // Proper constant-time eq: both are u16
            let diff = (j as u16) ^ delta_counter;
            let diff_u32 = diff as u32;
            let zero_mask = 0u16.wrapping_sub(((diff_u32 | diff_u32.wrapping_neg()) >> 31) as u16);
            let eq_mask2 = !zero_mask; // 0xFFFF if j == delta_counter

            beta_j[j] ^= found_mask & eq_mask2 & crate::gf256::GF_EXP[i];
            local_found = local_found.wrapping_add(found_mask & eq_mask2 & 1);
        }
        delta_counter = delta_counter.wrapping_add(local_found);
    }
    let delta_real_value = delta_counter;

    // Compute error values
    for i in 0..delta {
        let mut tmp1: u16 = 1;
        let mut tmp2: u16 = 1;
        let inverse = gf_inverse(beta_j[i]);
        let mut inverse_power_j: u16 = 1;

        for j in 1..=delta {
            inverse_power_j = gf_mul(inverse_power_j, inverse);
            tmp1 ^= gf_mul(inverse_power_j, z[j]);
        }

        for k in 1..delta {
            let idx = (i + k) % delta;
            tmp2 = gf_mul(tmp2, 1 ^ gf_mul(inverse, beta_j[idx]));
        }

        // mask1 = 0xFFFF if i < delta_real_value
        let mask1 = 0u16.wrapping_sub(((i as u16).wrapping_sub(delta_real_value)) >> 15);
        e_j[i] = mask1 & gf_mul(tmp1, gf_inverse(tmp2));
    }

    // Place error values at correct positions
    delta_counter = 0;
    for i in 0..n1 {
        error_values[i] = 0;
        let found_mask =
            0u16.wrapping_sub(((0i32.wrapping_sub(error[i] as i32)) as u32 >> 31) as u16);
        let mut local_found: u16 = 0;

        for j in 0..delta {
            let diff = (j as u16) ^ delta_counter;
            let diff_u32 = diff as u32;
            let zero_mask = 0u16.wrapping_sub(((diff_u32 | diff_u32.wrapping_neg()) >> 31) as u16);
            let eq_mask = !zero_mask;

            error_values[i] ^= found_mask & eq_mask & e_j[j];
            local_found = local_found.wrapping_add(found_mask & eq_mask & 1);
        }
        delta_counter = delta_counter.wrapping_add(local_found);
    }
}

/// Clone of `reed_solomon::reed_solomon_decode`, calling the `_wa` clones;
/// final msg extraction as an index loop instead of copy_from_slice.
pub fn reed_solomon_decode_wa(
    msg: &mut [u8],
    cdw: &mut [u8],
    n1: usize,
    k: usize,
    delta: usize,
    fft_param: usize,
) {
    let mut syndromes = [0u16; 2 * MAX_DELTA];
    let mut sigma = [0u16; 1 << 5]; // 2^MAX_FFT
    let mut error = [0u8; 256]; // 2^PARAM_M
    let mut z = [0u16; MAX_N1];
    let mut error_values = [0u16; MAX_N1];

    // Compute syndromes
    compute_syndromes_wa(&mut syndromes, cdw, n1, delta);

    // Compute error locator polynomial
    let deg = compute_elp_wa(&mut sigma, &syndromes, delta);

    // Find roots via FFT
    let mut w = [0u16; 256];
    fft::fft(&mut w, &sigma, delta + 1, fft_param);
    fft::fft_retrieve_error_poly(&mut error, &w);

    // Compute z polynomial
    crate::reed_solomon::compute_z_poly(&mut z, &sigma, deg, &syndromes, delta);

    // Compute error values
    compute_error_values_wa(&mut error_values, &z, &error, n1, delta);

    // Correct errors
    for i in 0..n1 {
        cdw[i] ^= error_values[i] as u8;
    }

    // Extract message (positions after parity bytes)
    let parity_len = 2 * delta;
    for i in 0..k {
        msg[i] = cdw[parity_len + i];
    }
}
