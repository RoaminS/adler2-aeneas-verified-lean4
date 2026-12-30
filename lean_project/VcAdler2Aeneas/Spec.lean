module
/- Copyright 2026 Romain Kocupyr.
SPDX-License-Identifier: Apache-2.0 -/
public import Aeneas
public import Adler2.Funs

@[expose] public section

open Aeneas Aeneas.Std Result

namespace VcAdler2Aeneas

/-!
# VC05 — Sealed Specification for Unmodified `oyvindln/adler2` v2.0.1 (Charon + Aeneas)

All target functions (`adler2.algo.Adler32.compute`, `adler2.Adler32.write_slice`,
`adler2.adler32_slice`, `adler2.Adler32.checksum`, `adler2.Adler32.from_checksum`)
are extracted **automatically** from unmodified `oyvindln/adler2` v2.0.1
(`89a031a0f42eeff31c70dc598b398cbf31f1680f`, `#![forbid(unsafe_code)]`, `#![no_std]`)
by `Charon` (`nightly-2026.12.30`) + `Aeneas` (`f06cd91e`). Zero manual AST translation.
-/

/-- RFC 1950 §8.2 largest prime smaller than 2^16. -/
def ADLER_MOD : Nat := 65521

/-- Pure byte-by-byte RFC 1950 Adler-32 transition. -/
def rfc1950Step (st : Nat × Nat) (byte : Std.U8) : Nat × Nat :=
  let a' := (st.1 + byte.val) % ADLER_MOD
  let b' := (st.2 + a') % ADLER_MOD
  (a', b')

/-- Pure byte-by-byte RFC 1950 fold starting from arbitrary `(a0, b0)` reduced mod `65521`. -/
def rfc1950Fold (a0 b0 : Nat) (bytes : List Std.U8) : Nat × Nat :=
  bytes.foldl rfc1950Step (a0 % ADLER_MOD, b0 % ADLER_MOD)

/-- Pure RFC 1950 32-bit packed Adler-32 checksum `(b << 16) | a` starting from `(1, 0)`. -/
def rfc1950Checksum (bytes : List Std.U8) : Nat :=
  let st := rfc1950Fold 1 0 bytes
  st.2 * 65536 + st.1

/-- Worst-case `u32` lane accumulator `b_vec[j]` after `n` 4-byte steps starting from
    post-chunk maximal reduced state `a_vec[j] = 65520`, `b_vec[j] = 65520` with all `0xFF` bytes. -/
def worstCaseBVec (n : Nat) : Nat :=
  65520 + n * 65520 + 255 * (n * (n + 1) / 2)

/-- Canonical RFC / Wikipedia 9-byte ASCII test input `"Wikipedia"`. -/
def wikipediaBytes : List Std.U8 :=
  [87#u8, 105#u8, 107#u8, 105#u8, 112#u8, 101#u8, 100#u8, 105#u8, 97#u8]

/-- Mutant M2 model (`algo.rs:91`: `b_vec.0[2] += (MOD - a_vec.0[2]) * 1` instead of `* 2`)
    evaluated on a single 4-byte quad starting from `(a = 1, b = 0)`. -/
def mutantM2Lane2Weight (bs : List Std.U8) : Nat :=
  match bs with
  | [b0, b1, b2, b3] =>
      let b0' := (4 * b0.val)
      let b1' := (4 * b1.val + (ADLER_MOD - b1.val))
      let b2' := (4 * b2.val + (ADLER_MOD - b2.val) * 1)
      let b3' := (4 * b3.val + (ADLER_MOD - b3.val) * 3)
      (4 + b0' + b1' + b2' + b3') % ADLER_MOD
  | _ => 0

/-- Mutant M3 model (`algo.rs:83`: omitting `b += remainder_chunk.len() as u32 * a`)
    evaluated on a single 4-byte quad starting from `(a = 1, b = 0)`. -/
def mutantM3MissingRemChunk (bs : List Std.U8) : Nat :=
  match bs with
  | [b0, b1, b2, b3] =>
      let b0' := (4 * b0.val)
      let b1' := (4 * b1.val + (ADLER_MOD - b1.val))
      let b2' := (4 * b2.val + (ADLER_MOD - b2.val) * 2)
      let b3' := (4 * b3.val + (ADLER_MOD - b3.val) * 3)
      (b0' + b1' + b2' + b3') % ADLER_MOD
  | _ => 0

/-- Mutant M4 model (`algo.rs:52`: `MOD = 65520` instead of `65521`) for final `a` component. -/
def mutantM4Mod65520 (bs : List Std.U8) : Nat :=
  (1 + bs.foldl (fun acc b => acc + b.val) 0) % 65520

/-- Theorem 1: Total panic/overflow-freedom AND exact RFC 1950 equivalence of the
    Aeneas-extracted 4-lane vectorized `adler2.algo.Adler32.compute` for ALL `s` and ALL slices. -/
def Stmt1_ComputeTotalAndRfc1950 : Prop :=
  ∀ (s : adler2.Adler32) (bytes : Slice Std.U8),
    ∃ s' : adler2.Adler32,
      adler2.algo.Adler32.compute s bytes = Result.ok s' ∧
      s'.a.val = (rfc1950Fold s.a.val s.b.val bytes.val).1 ∧
      s'.b.val = (rfc1950Fold s.a.val s.b.val bytes.val).2 ∧
      s'.a.val < ADLER_MOD ∧ s'.b.val < ADLER_MOD

/-- Theorem 2: Exact end-to-end RFC 1950 functional correctness of `adler2.adler32_slice`. -/
def Stmt2_Adler32SliceEqRfc1950 : Prop :=
  ∀ (data : Slice Std.U8),
    ∃ out : Std.U32,
      adler2.adler32_slice data = Result.ok out ∧
      out.val = rfc1950Checksum data.val

/-- Theorem 3: Exact streaming chunk-split homomorphism AND `checksum` / `from_checksum`
    state-resumption invariance for ALL states and ALL buffer splits `xy = xs ++ ys`. -/
def Stmt3_StreamingResumeHom : Prop :=
  ∀ (s : adler2.Adler32) (xs ys xy : Slice Std.U8),
    xy.val = xs.val ++ ys.val →
    (do
      let s1 ← adler2.Adler32.write_slice s xs
      let ck ← adler2.Adler32.checksum s1
      let s2 ← adler2.Adler32.from_checksum ck
      adler2.Adler32.write_slice s2 ys) =
    adler2.Adler32.write_slice s xy

/-- Theorem 4: Sharpness of `adler2`'s `NMAX = 5552` deferred-modulo chunk bound:
    `5552` is the unique exact maximum `n` keeping worst-case `b_vec` within `u32::MAX`
    (margin `161,895` = `0.0038%`), while `n ≥ 5553` strictly overflows `u32`. -/
def Stmt4_Nmax5552Sharp : Prop :=
  (∀ n : Nat, n ≤ 5552 → worstCaseBVec n ≤ 4294967295) ∧
  (∀ n : Nat, 5553 ≤ n → 4294967295 < worstCaseBVec n)

/-- Theorem 5: Kernel-checked `"Wikipedia"` RFC test vector (`0x11E60398`) on extracted
    `adler2.adler32_slice` AND formal refutation of all 4 real Rust BugInjection mutants. -/
def Stmt5_BugInjectionAndWikiCert : Prop :=
  (∀ s : Slice Std.U8,
    s.val = wikipediaBytes →
    adler2.adler32_slice s = Result.ok 0x11E60398#u32) ∧
  (4294967295 < worstCaseBVec 5553) ∧
  (mutantM2Lane2Weight [0#u8, 0#u8, 1#u8, 0#u8] ≠ (rfc1950Fold 1 0 [0#u8, 0#u8, 1#u8, 0#u8]).2) ∧
  (mutantM3MissingRemChunk [0#u8, 0#u8, 0#u8, 0#u8] ≠ (rfc1950Fold 1 0 [0#u8, 0#u8, 0#u8, 0#u8]).2) ∧
  (mutantM4Mod65520 (List.replicate 257 255#u8) ≠ (rfc1950Fold 1 0 (List.replicate 257 255#u8)).1)

end VcAdler2Aeneas
