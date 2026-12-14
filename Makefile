# hqc-lean top-level Makefile — thin driver over oracle/ harnesses and build.sh.
# Lean requirements (HQC_LEAN_PKGS, `lean` 4.35.0) are documented in build.sh and
# README.md; cargo is required for the three Rust oracle harnesses; gcc for the C one.

# Path to a read-only clone of the official C reference at the pinned commit:
#   git clone https://gitlab.com/pqc-hqc/hqc.git
#   git -C hqc checkout 06567ccbad10580d78dd7863b15d23f41076d57f   (tag v5.1.0)
HQC_REF ?= $(HOME)/hqc
CGO     ?= oracle/c_harness

.PHONY: all c-oracle rs-rust rm-fidelity wa-fidelity lean clean-lean clean-c-oracle help

all: rs-rust c-oracle rm-fidelity wa-fidelity

## c-oracle — build & run the C-side differential driver against the pinned C reference
C_SOURCES_HQC = $(HQC_REF)/src/ref/reed_solomon.c $(HQC_REF)/src/ref/gf.c $(HQC_REF)/src/common/crypto_memset.c

c-oracle:
	@test -d "$(HQC_REF)" || { echo "HQC_REF=$(HQC_REF) is not a directory." >&2; \
	  echo "Set HQC_REF to a read-only clone of gitlab.com/pqc-hqc/hqc at 06567ccbad10580d78dd7863b15d23f41076d57f (v5.1.0)." >&2; exit 2; }
	@set -e; for N in 1 3 5; do \
	  gcc -O2 -I $(HQC_REF)/src/ref -I $(HQC_REF)/src/ref/hqc-$$N -I $(HQC_REF)/src/common -I $(HQC_REF)/src/common/hqc-$$N \
	    $(CGO)/rs_driver.c $(C_SOURCES_HQC) -o $(CGO)/rs_d$$N; \
	  echo "== hqc-$$N"; ./$(CGO)/rs_d$$N | tail -1; \
	done

## rs-rust — Rust-side zero-error RS roundtrip differential sampler (6084 cases)
rs-rust:
	cd oracle/rs_rust && cargo test --lib rs_zero_error -- --nocapture --test-threads=1

## rm-fidelity — Reed-Muller driver-loop fallback fidelity vs pristine originals (768/768)
rm-fidelity:
	cd oracle/rm_fidelity && cargo test --lib --offline workaround_matches

## wa-fidelity — reed_solomon_wa working-copy fidelity vs pristine originals (1881+900 cases, 9 FFT lengths)
wa-fidelity:
	cd oracle/wa_working_copy && cargo test --lib

## lean — compile every Lean file in the tree (needs HQC_LEAN_PKGS; see build.sh)
lean:
	HQC_LOG_DIR=$$(mktemp -d) ./build.sh all

clean-lean:
	find HqcKem HqcLean -name '*.olean*' -o -name '*_err.log' | xargs -r rm -f

clean-c-oracle:
	rm -f $(CGO)/rs_d1 $(CGO)/rs_d3 $(CGO)/rs_d5

help:
	@echo "Targets: all rs-rust c-oracle rm-fidelity wa-fidelity lean clean-lean clean-c-oracle"

# The default goal
.DEFAULT_GOAL := help
