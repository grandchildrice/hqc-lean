//! LOCAL extraction-only working copy (intent i10809, Contract 3 Lean side).
//! Same provenance as i10804/KEMs_wa: RustCrypto/KEMs @ 9bcd024f0d18641e967ce1e05e86acad31b4ddaf
//! working tree, lib.rs pruned for Charon (reed_muller/error/code removed so the
//! generated Lean file contains only the RS closure: fft, gf256, params,
//! reed_solomon::compute_z_poly, reed_solomon_wa::*). No source-file logic changed.

#![no_std]

#[cfg(feature = "alloc")]
#[allow(unused_extern_crates)]
extern crate alloc;
#[cfg(feature = "std")]
extern crate std;

mod fft;
mod gf256;
mod params;
mod reed_solomon;
mod reed_solomon_wa;
