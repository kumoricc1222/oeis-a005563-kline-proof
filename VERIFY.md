# Reproduce verification

Install Git, elan, and a working C toolchain if required by your platform. From a clean checkout run:

```sh
git clone https://github.com/kumoricc1222/oeis-a005563-kline-proof.git
cd oeis-a005563-kline-proof
git checkout bb5a43d
lake exe cache get
lake build
lake env lean Audit.lean
```

The first cache download and dependency checkout require network access and several gigabytes of disk. The pinned Lean toolchain and Mathlib commit are recorded in lean-toolchain and lake-manifest.json. Successful compilation exits 0. Audit.lean prints dependencies for prime_gap, sieve_equiv and sieve_conjecture. The expected dependencies are propext, Classical.choice and Quot.sound. The proof contains no sorry, admit or added axiom.

The retained Left to Solve checker receipt in receipts/ records a prior check of a local test target representing this sieve statement. It is historical evidence and uses a locally constructed target. This repository's independently reproducible Lean build is the verification for this package.
