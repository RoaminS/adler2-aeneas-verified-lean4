# What the certificate covers

The Lean v4.38.0-rc2 kernel checks the five propositions in
`VcAdler2Aeneas/Spec.lean` against the extracted functions in `Adler2/Funs.lean`.
The allowed logical axioms are `propext`, `Classical.choice` and `Quot.sound`.
The executable reference is the bytewise Adler-32 recurrence modulo 65521.
Interpreting that definition as RFC 1950 is a human specification judgment.

## From source to terms

The source-level claim trusts rustc's MIR for the no-default-features build,
Charon nightly-2026.12.30 (MIR to LLBC), Aeneas f06cd91e15348b9f52dd41a932ba96f5c3cfbb95
(LLBC to Lean), the Aeneas.Std models and the Lean kernel.
There is zero manual Rust-to-Lean AST translation.
Seals identify the supplied source and generated terms. A hash comparison
alone cannot verify an extractor or establish compiler correctness.

## Scope of the proofs

For every modeled input slice and every pair of 16-bit state components,
`compute` returns successfully with both components reduced and equal to the fold.
The public slice checksum and the split/write/save/restore law use that result.
The lane bound is sharp for the specified worst-case polynomial.
The mutant propositions concern that polynomial and three arithmetic models.
The four modified Rust files are tested separately. They have no extracted
Lean equivalence theorem. The Wikipedia result uses the extracted entry point.

## Outside the kernel

Native rustc/LLVM lowering and machine code are outside Aeneas.
`differential_check.py` compares debug and optimized binaries against a Python
recurrence and zlib on deterministic cases. Finite tests cannot establish
correct compilation on all inputs or platforms. The tests do not invoke Lean.
The standard-library I/O helpers, resource exhaustion, timing and other crate
APIs are outside the five statements. Adler-32 is a checksum.
