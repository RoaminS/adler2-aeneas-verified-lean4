#!/usr/bin/env python3
"""Standalone differential check: unmodified `oyvindln/adler2` v2.0.1 vs pure RFC 1950 & 4 real Rust mutants.

Compiles the real unmodified `#![no_std]` `#![forbid(unsafe_code)]` Rust crate `src/adler2/src/lib.rs`
directly with `rustc` (0 Cargo network access, 0 external deps), runs >= 1,024 deterministic differential
test vectors (including multi-chunk boundaries around `5552*4 = 22,208` bytes and unnormalized `from_checksum`),
and verifies all 4 real Rust BugInjection mutants fail (including the 44,424-byte sharp `NMAX=5553`
overflow witness that panics in Rust debug mode and silently corrupts checksums in `-O` release mode).
"""
from __future__ import annotations

import json
import random
import shutil
import subprocess
import sys
import tempfile
import zlib
from pathlib import Path

WS = Path(__file__).resolve().parents[1]
SRC_ADLER = WS / "src/adler2/src"
MUTANTS_DIR = WS / "src/mutants"

RUST_DRIVER = r"""
extern crate adler2;
use std::io::{self, Read};

fn main() {
    let mut buf = Vec::new();
    io::stdin().read_to_end(&mut buf).expect("stdin");
    let mut off = 0usize;
    let count = u32::from_le_bytes(buf[off..off+4].try_into().unwrap()) as usize;
    off += 4;
    for _ in 0..count {
        let mode = buf[off];
        off += 1;
        let init_sum = u32::from_le_bytes(buf[off..off+4].try_into().unwrap());
        off += 4;
        let len1 = u32::from_le_bytes(buf[off..off+4].try_into().unwrap()) as usize;
        off += 4;
        let s1 = &buf[off..off+len1];
        off += len1;
        let len2 = u32::from_le_bytes(buf[off..off+4].try_into().unwrap()) as usize;
        off += 4;
        let s2 = &buf[off..off+len2];
        off += len2;
        let out = match mode {
            0 => adler2::adler32_slice(s1),
            1 => {
                let mut h = adler2::Adler32::from_checksum(init_sum);
                h.write_slice(s1);
                h.checksum()
            }
            2 => {
                let mut h = adler2::Adler32::from_checksum(init_sum);
                h.write_slice(s1);
                let ck = h.checksum();
                let mut h2 = adler2::Adler32::from_checksum(ck);
                h2.write_slice(s2);
                h2.checksum()
            }
            _ => panic!("unknown mode"),
        };
        println!("{:08x}", out);
    }
}
"""


def rfc1950_fold(a0: int, b0: int, data: bytes) -> tuple[int, int]:
    a = a0 % 65521
    b = b0 % 65521
    for byte in data:
        a = (a + byte) % 65521
        b = (b + a) % 65521
    return a, b


def rfc1950_checksum_from(init_sum: int, data: bytes) -> int:
    a0 = init_sum & 0xFFFF
    b0 = (init_sum >> 16) & 0xFFFF
    a, b = rfc1950_fold(a0, b0, data)
    return (b << 16) | a


def build_sharp_m1_witness() -> bytes:
    """44,424-byte adversarial input: chunk1 sets lane-0 a_vec=65520; chunk2 has 5553 quads of 0xFF."""
    buf = bytearray(5553 * 4 * 2)
    for q in range(256):
        buf[q * 4] = 255
    buf[256 * 4] = 240  # 256*255 + 240 = 65520
    for i in range(5553 * 4, 5553 * 4 * 2):
        buf[i] = 255
    return bytes(buf)


def compile_adler_driver(tmp: Path, tag: str, algo_path: Path, opt: bool = False) -> Path:
    sub = tmp / tag
    sub.mkdir(parents=True, exist_ok=True)
    shutil.copy2(SRC_ADLER / "lib.rs", sub / "lib.rs")
    shutil.copy2(algo_path, sub / "algo.rs")
    (sub / "driver.rs").write_text(RUST_DRIVER, encoding="utf-8")
    flags = ["-O"] if opt else []
    rlib = sub / "libadler2.rlib"
    exe = sub / "driver"
    subprocess.run(
        ["rustc", "-Dwarnings", "--edition", "2021", *flags, "--crate-name", "adler2", "--crate-type", "lib", str(sub / "lib.rs"), "-o", str(rlib)],
        check=True, capture_output=True, text=True,
    )
    subprocess.run(
        ["rustc", "-Dwarnings", "--edition", "2021", *flags, str(sub / "driver.rs"), "--extern", f"adler2={rlib}", "-o", str(exe)],
        check=True, capture_output=True, text=True,
    )
    return exe


def run_batch(exe: Path, cases: list[tuple[int, int, bytes, bytes]]) -> subprocess.CompletedProcess[str]:
    payload = bytearray()
    payload.extend(len(cases).to_bytes(4, "little"))
    for mode, init_sum, s1, s2 in cases:
        payload.append(mode)
        payload.extend(init_sum.to_bytes(4, "little"))
        payload.extend(len(s1).to_bytes(4, "little"))
        payload.extend(s1)
        payload.extend(len(s2).to_bytes(4, "little"))
        payload.extend(s2)
    return subprocess.run([str(exe)], input=bytes(payload), capture_output=True)


def main() -> int:
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled")
    rng = random.Random(20261230)
    m1_witness = build_sharp_m1_witness()
    cases: list[tuple[int, int, bytes, bytes]] = [
        (0, 1, b"", b""),
        (0, 1, b"Wikipedia", b""),
        (0, 1, b"\x00\x00\x00\x00", b""),
        (0, 1, b"\x00\x00\x01\x00", b""),
        (0, 1, bytes([255] * 257), b""),
        (0, 1, bytes([255] * (5552 * 4)), b""),
        (0, 1, bytes([255] * (5552 * 4 + 3)), b""),
        (0, 1, bytes([255] * (5552 * 4 * 2 + 17)), b""),
        (0, 1, m1_witness, b""),
        # Unnormalized from_checksum corner cases (0xFFFF_FFFF, 0xFFF1_FFF1)
        (1, 0xFFFFFFFF, b"", b""),
        (1, 0xFFFFFFFF, bytes([255] * (5552 * 4 + 1)), b""),
        (1, 0xFFF1FFF1, b"adler2-unnormalized", b""),
        # Streaming & resume homomorphism checks
        (2, 1, b"rust", b"acean"),
        (2, 0xFFFFFFFF, bytes([255] * 22209), bytes([0xA5] * 22211)),
    ]
    # Add 1,010 deterministic randomized differential cases (total >= 1,024)
    for idx in range(1010):
        mode = idx % 3
        init_sum = 1 if mode == 0 else rng.getrandbits(32)
        if idx % 25 == 0:
            n1 = rng.choice([0, 1, 2, 3, 4, 256, 257, 22204, 22208, 22209, 22212, 44416])
        else:
            n1 = rng.randint(0, 400)
        s1 = rng.randbytes(n1)
        s2 = rng.randbytes(rng.randint(0, 128)) if mode == 2 else b""
        cases.append((mode, init_sum, s1, s2))

    assert len(cases) >= 1024 and len(m1_witness) == 44424
    assert zlib.adler32(b"Wikipedia") == 0x11e60398
    expected: list[int] = []
    for mode, init_sum, s1, s2 in cases:
        if mode == 0:
            ck = zlib.adler32(s1) & 0xFFFFFFFF
            assert ck == rfc1950_checksum_from(1, s1)
            expected.append(ck)
        elif mode == 1:
            expected.append(rfc1950_checksum_from(init_sum, s1))
        else:
            expected.append(rfc1950_checksum_from(init_sum, s1 + s2))

    with tempfile.TemporaryDirectory(prefix="adler_test_", dir=WS) as td:
        tmp = Path(td)
        exe_dbg = compile_adler_driver(tmp, "unmod_dbg", SRC_ADLER / "algo.rs", opt=False)
        exe_rel = compile_adler_driver(tmp, "unmod_rel", SRC_ADLER / "algo.rs", opt=True)

        for label, exe in (("debug", exe_dbg), ("release", exe_rel)):
            r = run_batch(exe, cases)
            if r.returncode != 0:
                print(f"FAIL unmodified ({label}): rc={r.returncode} {r.stderr.decode(errors='replace')}", file=sys.stderr)
                return 1
            got = [int(ln, 16) for ln in r.stdout.decode().splitlines() if ln.strip()]
            assert len(got) == len(expected), f"{label} count mismatch"
            for i, (g, e) in enumerate(zip(got, expected)):
                if g != e:
                    print(f"FAIL unmodified ({label}) case {i}: got=0x{g:08x} exp=0x{e:08x}", file=sys.stderr)
                    return 1

        # Verify all 4 real Rust mutants are caught!
        mutant_results = {}
        # M1: NMAX=5553 -> debug PANIC + release silent corruption on 44,424-byte witness
        m1_dbg = compile_adler_driver(tmp, "m1_dbg", MUTANTS_DIR / "algo_m1_chunk5553.rs", opt=False)
        m1_rel = compile_adler_driver(tmp, "m1_rel", MUTANTS_DIR / "algo_m1_chunk5553.rs", opt=True)
        r_m1_dbg = run_batch(m1_dbg, [(0, 1, m1_witness, b"")])
        r_m1_rel = run_batch(m1_rel, [(0, 1, m1_witness, b"")])
        m1_exp = zlib.adler32(m1_witness) & 0xFFFFFFFF
        m1_rel_got = int(r_m1_rel.stdout.decode().strip(), 16) if r_m1_rel.returncode == 0 else None
        assert r_m1_dbg.returncode == 101 and b"attempt to add with overflow" in r_m1_dbg.stderr
        assert r_m1_rel.returncode == 0 and m1_rel_got == 0xf8ed7246 and m1_exp == 0xfc717246
        m1_caught = (r_m1_dbg.returncode != 0 and b"overflow" in r_m1_dbg.stderr and m1_rel_got != m1_exp)
        mutant_results["M1_chunk_size_5553_overflow"] = {
            "caught": m1_caught,
            "debug_rc": r_m1_dbg.returncode,
            "release_got": f"0x{m1_rel_got:08x}" if m1_rel_got is not None else None,
            "expected": f"0x{m1_exp:08x}",
        }

        # M2, M3, M4 functional mismatches
        for name, fname, witness in [
            ("M2_wrong_lane2_weight", "algo_m2_lane2_weight.rs", b"\x00\x00\x01\x00"),
            ("M3_missing_rem_chunk_term", "algo_m3_missing_rem_chunk.rs", b"\x00\x00\x00\x00"),
            ("M4_wrong_mod_65520", "algo_m4_mod65520.rs", bytes([255] * 257)),
        ]:
            mexe = compile_adler_driver(tmp, name, MUTANTS_DIR / fname, opt=False)
            rm = run_batch(mexe, [(0, 1, witness, b"")])
            exp_m = zlib.adler32(witness) & 0xFFFFFFFF
            got_m = int(rm.stdout.decode().strip(), 16) if rm.returncode == 0 else None
            assert rm.returncode == 0 and got_m != exp_m
            assert got_m == {"M2": 0x70002, "M3": 1, "M4": 0x8900010}[name[:2]]
            mutant_results[name] = {
                "caught": (rm.returncode != 0 or got_m != exp_m),
                "got": f"0x{got_m:08x}" if got_m is not None else None,
                "expected": f"0x{exp_m:08x}",
            }

    assert len(mutant_results) == 4
    all_caught = all(v["caught"] for v in mutant_results.values())
    out = {
        "ok": all_caught,
        "upstream_crate": "oyvindln/adler2 v2.0.1",
        "differential_vectors": len(cases),
        "profiles_tested": ["rustc-debug", "rustc-release-O"],
        "wikipedia_checksum": "0x11e60398",
        "m1_witness_bytes": len(m1_witness),
        "mutants": mutant_results,
    }
    print(json.dumps(out, indent=2))
    return 0 if out["ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
