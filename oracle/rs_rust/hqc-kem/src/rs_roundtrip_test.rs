// TEST-ONLY additive module (intent 10796): zero-error RS roundtrip differential sampling.
// Production files (reed_solomon.rs, gf256.rs, fft.rs, params.rs, code.rs) are byte-identical
// to the pinned RustCrypto/KEMs commit 9bcd024f0d18641e967ce1e05e86acad31b4ddaf.
#[cfg(test)]
pub mod rs_roundtrip {
    extern crate std;
    use std::{println, vec, vec::Vec};

    use crate::params::{HqcParameters, HQC_128, HQC_192, HQC_256};
    use crate::reed_solomon::{reed_solomon_decode, reed_solomon_encode};

    struct Lcg(u64);
    impl Lcg {
        fn next(&mut self) -> u64 {
            self.0 = self
                .0
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            self.0
        }
    }

    fn fnv(b: &[u8]) -> u64 {
        let mut h: u64 = 0xcbf29ce484222325;
        for &x in b {
            h ^= x as u64;
            h = h.wrapping_mul(0x100000001b3);
        }
        h
    }

    fn run_params(name: &str, p: &HqcParameters, n_random: usize) {
        let mut structured: Vec<Vec<u8>> = Vec::new();
        structured.push(vec![0u8; p.k]);
        structured.push(vec![0xff; p.k]);
        structured.push((0..p.k).map(|i| (i as u8).wrapping_mul(7)).collect());
        structured.push((0..p.k).map(|i| if i % 2 == 0 { 0x5a } else { 0xa5 }).collect());
        for i in 0..p.k {
            let mut m = vec![0u8; p.k];
            m[i] = 0xff;
            structured.push(m);
        }
        let mut lcg = Lcg(0x1122334455667788);
        for _ in 0..n_random {
            structured.push((0..p.k).map(|_| (lcg.next() >> 24) as u8).collect());
        }
        let mut ok = 0usize;
        let mut fail = 0usize;
        for (idx, msg) in structured.iter().enumerate() {
            let mut cdw = vec![0u8; p.n1];
            reed_solomon_encode(&mut cdw, msg, p);
            let pre = cdw.clone();
            let mut out = vec![0u8; p.k];
            reed_solomon_decode(&mut out, &mut cdw, p);
            let good = out == *msg && cdw == pre;
            if good { ok += 1 } else { fail += 1 }
            println!(
                "CASE,{},{}: {:#016x},{:016x}",
                name, idx,
                fnv(&pre),
                fnv(&out[..])
            );
        }
        println!("SUM,{},ok={},fail={}", name, ok, fail);
    }

    #[test]
    fn rs_zero_error_roundtrip_all_params() {
        let n = 2000;
        let mut args = std::env::args();
        let _ = args.next();
        let _ = args.next();
        let _ = args.next(); // test binary name occupies 3 tokens in cargo test args
        run_params("HQC-128", &HQC_128, n);
        run_params("HQC-192", &HQC_192, n);
        run_params("HQC-256", &HQC_256, n);
    }
}
