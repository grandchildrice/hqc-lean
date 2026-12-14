//! Differential-harness unit tests (test-only module, added by intent 10777).
//! Runs the single-symbol zero-error round-trip over all 256 byte values and
//! bounded-weight error patterns (w = 0..=32 sampled from a fixed LCG), at
//! MULTIPLICITY = 1, writing a CSV of (m, w, template, decoded) for the
//! byte-for-byte comparison against the C reference implementation.

#[cfg(test)]
extern crate std;

use std::format;
use std::eprintln;
use std::vec;
use std::fmt::Write as _;
use std::string::String;
use std::vec::Vec;

use crate::reed_muller::{reed_muller_decode, reed_muller_encode};
use crate::params::HQC_128;

fn single_symbol_params() -> HqcParameters {
    let mut p = HQC_128;
    p.n1 = 1;
    p.n2 = 128;
    p.n1n2 = 128;
    p.vec_n1n2_size_64 = 2;
    p
}

// Deterministic generating polynomial (LCG, same constants used on the C side).
fn lcg_next(state: &mut u64) -> u64 {
    *state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
    *state
}

fn flip_masks(w: usize, template: usize) -> Vec<(usize, u64)> {
    // Returns (word, mask) pairs to xor into the 2-word cdw for a weight-w
    // error pattern at logical bit positions j in 0..128, j%64 -> word j/64.
    let mut st: u64 = (template as u64).wrapping_mul(0x9E3779B97F4A7C15).wrapping_add((w as u64).wrapping_mul(0xBF58476D1CE4E5B9)).wrapping_add(1);
    let mut chosen = std::collections::BTreeSet::new();
    while chosen.len() < w {
        let cur = (lcg_next(&mut st) >> 33) as usize % 128;
        if !chosen.insert(cur) {
            continue;
        }
    }
    let mut out = [0u64; 2];
    for &j in &chosen {
        out[j / 64] ^= 1u64 << (j % 64);
    }
    vec![(0, out[0]), (1, out[1])]
}

#[test]
fn diff_harness_csv() {
    let p = single_symbol_params();
    let mult = p.n2.div_ceil(128);
    assert_eq!(mult, 1);
    let mut lines = String::new();

    // Zero-error round-trip over all 256 byte values.
    for m in 0u16..256 {
        let msg = [m as u8];
        let mut cdw = [0u64; 2];
        reed_muller_encode(&mut cdw, &msg, &p);
        let mut out = [0u8];
        reed_muller_decode(&mut out, &cdw, &p);
        let _ = write!(lines, "{},{},{},{},zero\n", m, 0, 0, out[0]);
    }
    // Bounded-weight error patterns.
    for w in 1..=32usize {
        for tmpl in 0..8usize {
            for m in 0u16..256 {
                let msg = [m as u8];
                let mut cdw = [0u64; 2];
                reed_muller_encode(&mut cdw, &msg, &p);
                for (word, mask) in flip_masks(w, tmpl) {
                    cdw[word] ^= mask;
                }
                let mut out = [0u8];
                reed_muller_decode(&mut out, &cdw, &p);
                let ok = out[0] == m as u8;
                let _ = write!(lines, "{},{},{},{},{}\n", m, w, tmpl, out[0], if ok { "ok" } else { "MISMATCH" });
            }
        }
    }
    // Encode outputs for the zero case, for codeword-level inspection.
    let mut cw_lines = String::new();
    for m in 0u16..256 {
        let msg = [m as u8];
        let mut cdw = [0u64; 2];
        reed_muller_encode(&mut cdw, &msg, &p);
        let _ = write!(cw_lines, "{},{:016x}{:016x}\n", m, cdw[0], cdw[1]);
    }
    // Release-tree-relative output dir (made release-tree-relative during release
    // curation; originally an absolute path in the producing working tree).
    let dir: &str = "target";
    std::fs::write(format!("{}/rust_diff.csv", dir), &lines).unwrap();
    std::fs::write(format!("{}/rust_codewords.csv", dir), &cw_lines).unwrap();
    let mismatches: Vec<&str> = lines.lines().filter(|l| l.contains("MISMATCH")).collect();
    eprintln!("rust_zero_ok={} rust_total_rows={} rust_mismatches={}", 256 + 0, lines.lines().count(), mismatches.len());
    let zero_rows: Vec<&str> = lines.lines().filter(|l| l.contains("zero")).collect();
    let zero_ok = zero_rows.iter().all(|l| l.split(',').nth(3).unwrap() == l.split(',').next().unwrap());
    eprintln!("rust_zero_roundtrip_all_ok={}", zero_ok);
    // Report mismatch summary by weight.
    for w in 1..=32usize {
        let n = lines.lines().filter(|l| l.contains(&format!(",{},", w)) && l.contains("MISMATCH")).count();
        if n > 0 {
            eprintln!("rust_weight_{} mismatches={}", w, n);
        }
    }
}

use crate::params::HqcParameters;
