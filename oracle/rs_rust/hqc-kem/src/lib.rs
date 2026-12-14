//! Pure Rust implementation of HQC-KEM (NIST FIPS 207).
//!
//! HQC is a code-based Key Encapsulation Mechanism using quasi-cyclic codes
//! over the ring Z_2\[X\]/(X^n-1). Uses concatenated Reed-Solomon + Reed-Muller
//! error correction with Fujisaki-Okamoto transform for IND-CCA2 security.
//!
//! # Usage
//!
//! ```rust
//! # #[cfg(all(feature = "kgen", feature = "ecap", feature = "dcap"))]
//! # {
//! use hqc_kem::{Hqc128, HqcKem};
//!
//! let mut rng = rand::rng();
//! let (ek, dk) = Hqc128::generate_key(&mut rng);
//! let (ct, ss1) = ek.encapsulate(&mut rng);
//! let ss2 = dk.decapsulate(&ct);
//! assert_eq!(ss1, ss2);
//! # }
//! ```
//!
//! # Security Levels
//!
//! - [`Hqc128`] / [`hqc128`]: NIST Level 1 (128-bit security)
//! - [`Hqc192`] / [`hqc192`]: NIST Level 3 (192-bit security)
//! - [`Hqc256`] / [`hqc256`]: NIST Level 5 (256-bit security)
//!
//! # Features
//!
//! - `kgen`: Key generation (default)
//! - `ecap`: Encapsulation (default)
//! - `dcap`: Decapsulation (default)
//! - `kem`: RustCrypto [`kem`](https://crates.io/crates/kem) 0.3 trait implementations
//! - `pkcs8`: PKCS#8 key encoding/decoding (requires `alloc`)
//! - `pem`: PEM encoding (enables `pkcs8/pem`)
//! - `alloc`: `Vec`/`Box` conversions and PKCS#8 encoding
//! - `serde`: Serde serialization support
//! - `std`: Standard library (default; enables runtime CPU feature detection)
//!
//! The core KEM (`kgen`/`ecap`/`dcap`) is `no_std` and performs no heap
//! allocation.

#![no_std]

#[cfg(feature = "alloc")]
#[allow(unused_extern_crates)]
extern crate alloc;
#[cfg(feature = "std")]
extern crate std;

#[cfg(all(hqc_checkct, feature = "ecap"))]
#[doc(hidden)]
pub mod code;
mod error;
mod fft;
mod gf256;
mod params;
mod reed_muller;
mod reed_solomon;

pub use error::Error;
#[path = "rs_roundtrip_test.rs"]
mod rs_roundtrip_test;
