# Adler-32 from Rust MIR to Lean

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25813923.svg)](https://doi.org/10.5281/zenodo.25813923)

The input is [oyvindln/adler2 2.0.1](https://github.com/oyvindln/adler2/tree/89a031a0f42eeff31c70dc598b398cbf31f1680f)
at commit `89a031a0f42eeff31c70dc598b398cbf31f1680f`, built without default features.
This configuration uses `no_std`, forbids unsafe code and needs no external dependency.

## Reproduce the checks

From the repository root, run `python3 -I -B deliverable/differential_check.py`
with Python 3.9+ and a Rust compiler supporting edition 2021. No Cargo download is
needed for this test. The script compiles the original crate in both profiles,
tests 1,024 vectors per profile and checks four single-line mutants.

For the proof, use the toolchain and dependency revisions in `lean_project`.
On a Lean build host with Lean v4.38.0-rc2, run

```sh
cd lean_project
lake exe cache get
lake build
```

To regenerate the extraction independently, start in a disposable checkout
of the upstream commit. Use Charon nightly-2026.12.30 and Aeneas
`f06cd91e15348b9f52dd41a932ba96f5c3cfbb95` with the matching Rust toolchain.
Keep the generated files separate from the proof tree.

```sh
charon cargo --preset=aeneas -- --no-default-features
mkdir -p generated
aeneas -backend lean -split-files -dest generated adler2.llbc
shasum -a 256 generated/Adler2/{Types,Funs}.lean
```

The supplied `Types.lean` has SHA-256 `73dc30c4672b3e8bee6aa052e382e8faed54489a748838abfc3de2a20238ac03`.
For `Funs.lean` it is `b56341b1140888f7b0375a6acfca4abb61baa4ee997a255b0d4e2d6937ce91f3`.
The verification run starts from these sealed files.

## The five exports

Import `Solution` and open `VcAdler2Aeneas`. Each declaration has the corresponding
`Stmt` type in `Spec.lean`.

| Theorem | Guarantee |
| --- | --- |
| `vc05_compute_total_and_rfc1950_equiv` | Success and exact normalized RFC state for arbitrary 16-bit components and slices |
| `vc05_adler32_slice_eq_rfc1950` | Packed checksum equals the bytewise reference |
| `vc05_streaming_and_resume_homomorphism` | Split, write, save, restore and write agrees with a single write |
| `vc05_nmax_5552_sharp_overflow_threshold` | The worst-case lane polynomial fits a u32 exactly through 5,552 rounds |
| `vc05_bug_injection_and_wiki_cert` | Wikipedia gives `0x11e60398` and the four specified mutant conditions hold |

## Why one extra round matters

For a lane starting at the maximal reduced components, the upper bound after
`n` rounds is `65520 + 65520*n + 255*n*(n+1)/2`. At 5,552 rounds
(22,208 bytes) it is 4,294,690,200. The available margin is **277,095**.
The lemma `margin` checks this value and corrects the numerical comment in
the sealed specification. At 5,553 rounds the bound reaches 4,296,171,735.

M1 changes only the block length. In the first 22,212 bytes, lane zero receives
256 bytes of value 255, then 240, then zeros. Its sum reaches 65,520.
The next 22,212 bytes are all 255. Debug Rust reports addition overflow.
Optimized Rust returns `0xf8ed7246` instead of `0xfc717246`.
This failure belongs to the injected mutant. The original passes the same input.

M2 changes a lane weight, M3 drops the remainder block's initial-state term,
and M4 changes the modulus. See [TRUST.md](TRUST.md) for the distinction
between formal refutations and native Rust tests.

## Companion AArch64 Binary Proof

While this repository verifies `oyvindln/adler2` v2.0.1 at the Rust MIR level via Charon and Aeneas, the companion repository [`adler2-asm-verify-aarch64-lean4`](https://github.com/RoaminS/adler2-asm-verify-aarch64-lean4) verifies the compiled AArch64 ELF machine code (`rustc 1.98.1 / LLVM 22.1.8`) of the exact same crate using Google DeepMind's `asm-verify` v0.6.0 engine, removing `rustc` and LLVM from the TCB.
