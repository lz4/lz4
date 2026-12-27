#!/usr/bin/env bash
# Differential tests comparing the Lean LZ4 Block specification (`Lz4Decoder`)
# against the C reference implementation (`lib/lz4.c` + `lib/lz4hc.c` via `lz4_block_ref`).
#
# Invariant checked on every input (valid, dictionary, and mutated/corrupted):
#   1. If Lean strictestConfig accepts -> C MUST accept with identical bytes.
#   2. If Lean loosestConfig rejects   -> C MUST reject.
#   3. If both C and Lean loosestConfig accept -> bytes MUST be identical.
set -euo pipefail

script_dir="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root_dir="$(cd "$script_dir/.." && pwd)"

DECODER="${DECODER:-$root_dir/spec/.lake/build/bin/Lz4Decoder}"
REF_TOOL="${REF_TOOL:-$root_dir/tools/lz4_block_ref}"
DATAGEN="${DATAGEN:-$root_dir/../../tests/datagen}"

for bin in "$DECODER" "$REF_TOOL" "$DATAGEN"; do
  if [[ ! -x "$bin" ]]; then
    echo "run_differential_tests.sh: missing executable: $bin" >&2
    exit 1
  fi
done

python3 - "$DECODER" "$REF_TOOL" "$DATAGEN" <<'PY'
import os
import pathlib
import random
import subprocess
import sys
import tempfile

DECODER, REF_TOOL, DATAGEN = sys.argv[1], sys.argv[2], sys.argv[3]


def run(cmd):
    return subprocess.run(cmd, capture_output=True)


def check_differential(block_path, max_out, dict_path=None, expect_valid_bytes=None,
                       prefix=False, label=""):
    """Verify strict <= C <= loose and exact byte agreement."""
    base_dir = block_path.parent
    out_c = base_dir / "out_c.bin"
    out_strict = base_dir / "out_strict.bin"
    out_loose = base_dir / "out_loose.bin"
    for p in (out_c, out_strict, out_loose):
        if p.exists():
            p.unlink()

    dict_args = ["--dict", str(dict_path)] if dict_path is not None else []
    c_prefix_args = ["--prefix"] if (dict_path is not None and prefix) else []

    rc_c = run([REF_TOOL, "decompress", str(block_path), str(out_c),
                "--max-out", str(max_out)] + dict_args + c_prefix_args).returncode
    rc_s = run([DECODER, str(block_path), str(out_strict),
                "--max-out", str(max_out)] + dict_args).returncode
    rc_l = run([DECODER, str(block_path), str(out_loose),
                "--max-out", str(max_out), "--loose"] + dict_args).returncode

    if rc_c not in (0, 1) or rc_s not in (0, 1) or rc_l not in (0, 1):
        raise AssertionError(
            f"[{label}] unexpected exit code: C={rc_c} strict={rc_s} loose={rc_l}"
        )

    if expect_valid_bytes is not None:
        if rc_s != 0 or rc_c != 0 or rc_l != 0:
            raise AssertionError(
                f"[{label}] valid block rejected: C={rc_c} strict={rc_s} loose={rc_l}"
            )
        b_c = out_c.read_bytes()
        b_s = out_strict.read_bytes()
        b_l = out_loose.read_bytes()
        if b_s != expect_valid_bytes or b_c != expect_valid_bytes or b_l != expect_valid_bytes:
            raise AssertionError(
                f"[{label}] byte mismatch on valid block: "
                f"expect={len(expect_valid_bytes)} C={len(b_c)} strict={len(b_s)} loose={len(b_l)}"
            )
        return

    # Monotonicity sanity check (already proven, cross-checked dynamically)
    if rc_s == 0 and rc_l != 0:
        raise AssertionError(f"[{label}] strict accepted while loose rejected")

    # Rule 1: strict accepts -> C must accept with identical bytes
    if rc_s == 0:
        if rc_c != 0:
            raise AssertionError(f"[{label}] strict accepted but C rejected")
        if out_c.read_bytes() != out_strict.read_bytes():
            raise AssertionError(f"[{label}] byte mismatch between C and strict")

    # Rule 2: loose rejects -> C must reject
    if rc_l != 0 and rc_c == 0:
        raise AssertionError(f"[{label}] loose rejected but C accepted")

    # Rule 3: both C and loose accept -> bytes must be identical
    if rc_c == 0 and rc_l == 0:
        if out_c.read_bytes() != out_loose.read_bytes():
            raise AssertionError(f"[{label}] byte mismatch between C and loose")


def check_differential_partial(block_path, target_out, max_out, dict_path=None,
                               expect_valid_bytes=None, prefix=False, label=""):
    """Verify strict <= C <= loose for partial decoding (LZ4_decompress_safe_partial)."""
    base_dir = block_path.parent
    out_c = base_dir / "out_c.bin"
    out_strict = base_dir / "out_strict.bin"
    out_loose = base_dir / "out_loose.bin"
    for p in (out_c, out_strict, out_loose):
        if p.exists():
            p.unlink()

    dict_args = ["--dict", str(dict_path)] if dict_path is not None else []
    c_prefix_args = ["--prefix"] if (dict_path is not None and prefix) else []

    rc_c = run([REF_TOOL, "decompress-partial", str(block_path), str(out_c),
                "--target", str(target_out), "--max-out", str(max_out)]
               + dict_args + c_prefix_args).returncode
    rc_s = run([DECODER, str(block_path), str(out_strict),
                "--target", str(target_out), "--max-out", str(max_out)]
               + dict_args).returncode
    rc_l = run([DECODER, str(block_path), str(out_loose),
                "--target", str(target_out), "--max-out", str(max_out),
                "--loose"] + dict_args).returncode

    if rc_c not in (0, 1) or rc_s not in (0, 1) or rc_l not in (0, 1):
        raise AssertionError(
            f"[{label}] unexpected exit code: C={rc_c} strict={rc_s} loose={rc_l}"
        )

    if expect_valid_bytes is not None:
        eff = min(target_out, max_out)
        expected = expect_valid_bytes[:eff]
        if rc_s != 0 or rc_c != 0 or rc_l != 0:
            raise AssertionError(
                f"[{label}] valid block partial rejected: C={rc_c} strict={rc_s} loose={rc_l}"
            )
        b_c = out_c.read_bytes()
        b_s = out_strict.read_bytes()
        b_l = out_loose.read_bytes()
        if b_s != expected or b_c != expected or b_l != expected:
            raise AssertionError(
                f"[{label}] partial byte mismatch: "
                f"expect={len(expected)} C={len(b_c)} strict={len(b_s)} loose={len(b_l)}"
            )
        return

    if rc_s == 0 and rc_l != 0:
        raise AssertionError(f"[{label}] strict partial accepted while loose rejected")

    if rc_s == 0:
        if rc_c != 0:
            raise AssertionError(f"[{label}] strict partial accepted but C rejected")
        if out_c.read_bytes() != out_strict.read_bytes():
            raise AssertionError(f"[{label}] partial byte mismatch between C and strict")

    if rc_l != 0 and rc_c == 0:
        raise AssertionError(f"[{label}] loose partial rejected but C accepted")

    if rc_c == 0 and rc_l == 0:
        if out_c.read_bytes() != out_loose.read_bytes():
            raise AssertionError(f"[{label}] partial byte mismatch between C and loose")


with tempfile.TemporaryDirectory(prefix="lz4-verified-diff-") as tmp:
    tmp = pathlib.Path(tmp)
    total = 0

    # 1. Edge sizes + round-trips across fast, accel, and HC levels
    print("== 1. Round-trip tests (edge sizes, datagen, fast/accel/HC) ==")
    edge_payloads = [
        ("empty", b""),
        ("1B", b"A"),
        ("4B", b"ABCD"),
        ("5B", b"ABCDE"),
        ("11B", b"A" * 11),
        ("12B", b"A" * 12),
        ("13B", b"A" * 13),
        ("rle-64B", b"X" * 64),
        ("rle-4096B", b"Z" * 4096),
        ("period-2", b"AB" * 500),
        ("period-3", b"ABC" * 500),
        ("period-7", b"ABCDEFG" * 500),
        ("long-lit-300", bytes((i * 73 + 19) & 0xFF for i in range(300))),
    ]
    for name, data in edge_payloads:
        raw = tmp / f"{name}.raw"
        blk = tmp / f"{name}.lz4b"
        raw.write_bytes(data)
        for mode_label, extra in [("default", []), ("accel5", ["--accel", "5"]),
                                  ("hc3", ["--level", "3"]), ("hc12", ["--level", "12"])]:
            rc = run([REF_TOOL, "compress", str(raw), str(blk)] + extra).returncode
            assert rc == 0, f"compress failed for {name}/{mode_label}"
            check_differential(blk, len(data), expect_valid_bytes=data,
                               label=f"edge/{name}/{mode_label}/exact")
            check_differential(blk, len(data) + 64, expect_valid_bytes=data,
                               label=f"edge/{name}/{mode_label}/slack")
            if len(data) > 0:
                check_differential(blk, len(data) - 1, label=f"edge/{name}/{mode_label}/too-small")
            total += 3 if len(data) > 0 else 2

    # 2. datagen corpus at various sizes, compressibilities, seeds, levels
    datagen_cases = [
        (100, 0, 1), (100, 50, 2), (100, 95, 3),
        (4096, 0, 4), (4096, 50, 5), (4096, 90, 6),
        (65536, 50, 7), (65536, 85, 8),
        (262144, 60, 9), (1048576, 50, 10),
    ]
    for sz, prob, seed in datagen_cases:
        raw = tmp / f"dg_{sz}_{prob}_{seed}.raw"
        blk = tmp / f"dg_{sz}_{prob}_{seed}.lz4b"
        p = run([DATAGEN, f"-g{sz}", f"-P{prob}", f"-s{seed}"])
        assert p.returncode == 0
        raw.write_bytes(p.stdout)
        levels = [("default", []), ("hc9", ["--level", "9"])] if sz <= 65536 else [("default", [])]
        for lvl_name, extra in levels:
            rc = run([REF_TOOL, "compress", str(raw), str(blk)] + extra).returncode
            assert rc == 0
            check_differential(blk, sz, expect_valid_bytes=p.stdout,
                               label=f"datagen/{sz}/P{prob}/s{seed}/{lvl_name}")
            total += 1

    # 3. Dictionary compression & decompression tests (small, medium, 64KB, >64KB)
    print("== 2. Dictionary differential tests ==")
    for dict_sz in (16, 256, 4096, 65536, 98304):
        p_dict = run([DATAGEN, f"-g{dict_sz}", "-P50", f"-s{dict_sz}"])
        assert p_dict.returncode == 0
        dict_path = tmp / f"dict_{dict_sz}.bin"
        dict_path.write_bytes(p_dict.stdout)
        # Payload sharing fragments with the end of the dictionary
        tail = p_dict.stdout[-min(dict_sz, 2048):]
        payload = tail + b"SEPARATOR" + tail[::-1] + tail[:min(len(tail), 512)] * 3 + b"TAIL12345"
        raw = tmp / f"dpay_{dict_sz}.raw"
        blk = tmp / f"dpay_{dict_sz}.lz4b"
        raw.write_bytes(payload)
        for lvl_name, extra in [("fast", []), ("hc9", ["--level", "9"])]:
            rc = run([REF_TOOL, "compress", str(raw), str(blk),
                      "--dict", str(dict_path)] + extra).returncode
            assert rc == 0
            # External dictionary path (usingExtDict)
            check_differential(blk, len(payload), dict_path=dict_path,
                               expect_valid_bytes=payload,
                               label=f"dict/{dict_sz}/{lvl_name}/ext")
            # Contiguous prefix path (small prefix or withPrefix64k)
            check_differential(blk, len(payload), dict_path=dict_path,
                               expect_valid_bytes=payload, prefix=True,
                               label=f"dict/{dict_sz}/{lvl_name}/prefix")
            # Also test with wrong/empty dict (must obey differential invariant)
            check_differential(blk, len(payload), dict_path=None,
                               label=f"dict/{dict_sz}/{lvl_name}/nodict")
            total += 3

    # 4. Crafted adversarial & mutated blocks
    print("== 3. Crafted adversarial & mutated block tests ==")
    crafted = [
        ("empty-input", b"", 64),
        ("zero-token", b"\x00", 0),
        ("zero-offset-valid-tail", bytes([0x14, 65, 0, 0, 0x50, 66, 67, 68, 69, 70]), 64),
        ("zero-offset-short-tail", bytes([0x14, 65, 0, 0, 0x40, 66, 67, 68, 69]), 64),
        ("zero-offset-exact-cap", bytes([0x14, 65, 0, 0, 0x50, 66, 67, 68, 69, 70]), 14),
        ("zero-offset-cap-minus1", bytes([0x14, 65, 0, 0, 0x50, 66, 67, 68, 69, 70]), 13),
        ("short-tail-4", bytes([0x14, 65, 1, 0, 0x40, 66, 67, 68, 69]), 64),
        ("close-match-9", bytes([0x10, 65, 1, 0, 0x50, 66, 67, 68, 69, 70]), 64),
        ("bad-offset", bytes([0x14, 65, 2, 0, 0x50, 66, 67, 68, 69, 70]), 64),
        ("no-final-seq", bytes([0x14, 65, 1, 0]), 64),
        ("trunc-offset", bytes([0x10, 65, 1]), 64),
        ("trunc-ll-varlen", bytes([0xF0, 255, 255]), 1024),
        ("trunc-ml-varlen", bytes([0x1F, 65, 1, 0, 255, 255]), 1024),
        ("all-ff", b"\xFF" * 32, 1024),
        ("huge-ll-small-cap", bytes([0xF0, 100]) + b"A" * 115, 50),
    ]
    for name, data, cap in crafted:
        blk = tmp / f"crafted_{name}.lz4b"
        blk.write_bytes(data)
        check_differential(blk, cap, label=f"crafted/{name}")
        total += 1

    # Seeded mutations of a real compressed block
    rng = random.Random(20261216)
    seed_raw = run([DATAGEN, "-g4096", "-P65", "-s42"]).stdout
    raw_p = tmp / "mut_seed.raw"
    blk_p = tmp / "mut_seed.lz4b"
    raw_p.write_bytes(seed_raw)
    assert run([REF_TOOL, "compress", str(raw_p), str(blk_p)]).returncode == 0
    base_bytes = blk_p.read_bytes()

    # 64 KB dictionary for exercising withPrefix64k on adversarial/mutated blocks
    prefix64k_path = tmp / "dict_65536.bin"
    assert prefix64k_path.exists()

    for i in range(150):
        buf = bytearray(base_bytes)
        kind = i % 5
        if kind == 0:
            # Flip 1..3 random bytes
            for _ in range(rng.randint(1, 3)):
                buf[rng.randrange(len(buf))] = rng.randrange(256)
        elif kind == 1:
            # Truncate to random prefix
            buf = buf[:rng.randrange(len(buf))]
        elif kind == 2:
            # Zero out a random 2-byte window (creates offset = 0)
            pos = rng.randrange(max(1, len(buf) - 1))
            buf[pos:pos + 2] = b"\x00\x00"
        elif kind == 3:
            # Splice 0xFF bytes (varlen stress)
            pos = rng.randrange(len(buf))
            buf[pos:pos] = b"\xFF" * rng.randint(1, 8)
        else:
            # Pure random bytes
            buf = bytearray(rng.randbytes(rng.randint(0, 64)))
        cap = rng.choice([0, 1, 5, 16, 64, 512, 4096, 8192])
        mpath = tmp / f"mut_{i}.lz4b"
        mpath.write_bytes(buf)
        check_differential(mpath, cap, label=f"mut/{i}/kind{kind}/cap{cap}")
        total += 1
        if i % 3 == 0:
            check_differential(mpath, cap, dict_path=prefix64k_path, prefix=True,
                               label=f"mut/{i}/prefix64k/kind{kind}/cap{cap}")
            total += 1

    # 5. Partial decoding differential tests (noDict, usingExtDict, prefix64k, mutated)
    print("== 4. Partial decoding differential tests ==")
    # 5a. Valid blocks across diverse target sizes (0, 1, mid-block, exact, > size, target > maxOut)
    for name, data in [("empty", b""), ("5B", b"ABCDE"), ("rle-64B", b"X" * 64),
                       ("period-3", b"ABC" * 500), ("long-lit-300", bytes((i * 73 + 19) & 0xFF for i in range(300)))]:
        blk = tmp / f"partial_{name}.lz4b"
        raw = tmp / f"partial_{name}.raw"
        raw.write_bytes(data)
        assert run([REF_TOOL, "compress", str(raw), str(blk)]).returncode == 0
        targets = sorted(set([0, 1, len(data) // 3, len(data) // 2,
                              max(0, len(data) - 5), len(data), len(data) + 64]))
        for t in targets:
            cap = max(t, len(data))
            check_differential_partial(blk, t, cap, expect_valid_bytes=data,
                                       label=f"partial/{name}/t{t}/cap{cap}")
            total += 1
        if len(data) >= 10:
            # target > maxOut: effective output limit is min(target, maxOut)
            check_differential_partial(blk, len(data), len(data) // 2,
                                       expect_valid_bytes=data,
                                       label=f"partial/{name}/t_gt_cap")
            total += 1

    # 5b. Partial decoding with external dictionary and contiguous prefix (small + 64 KB)
    for dict_sz in (256, 65536, 98304):
        dict_path = tmp / f"dict_{dict_sz}.bin"
        raw = tmp / f"dpay_{dict_sz}.raw"
        blk = tmp / f"dpay_{dict_sz}.lz4b"
        payload = raw.read_bytes()
        for t in (0, 1, 17, len(payload) // 2, len(payload), len(payload) + 32):
            cap = max(t, len(payload))
            check_differential_partial(blk, t, cap, dict_path=dict_path,
                                       expect_valid_bytes=payload, prefix=False,
                                       label=f"partial/dict{dict_sz}/ext/t{t}")
            check_differential_partial(blk, t, cap, dict_path=dict_path,
                                       expect_valid_bytes=payload, prefix=True,
                                       label=f"partial/dict{dict_sz}/prefix/t{t}")
            total += 2

    # 5c. Crafted & mutated blocks under partial decoding (noDict + prefix64k)
    for name, _, cap in crafted:
        blk = tmp / f"crafted_{name}.lz4b"
        for t in (0, min(5, cap), cap):
            check_differential_partial(blk, t, cap, label=f"partial/crafted/{name}/t{t}")
            total += 1

    for i in range(0, 150, 3):
        mpath = tmp / f"mut_{i}.lz4b"
        t = rng.choice([0, 1, 5, 16, 64, 512, 4096])
        cap = rng.choice([t, t + 64, max(0, t // 2)])
        check_differential_partial(mpath, t, cap, label=f"partial/mut/{i}/t{t}/cap{cap}")
        check_differential_partial(mpath, t, cap, dict_path=prefix64k_path, prefix=True,
                                   label=f"partial/mut/{i}/prefix64k/t{t}/cap{cap}")
        total += 2

    # 6. CLI contract checks for Lz4Decoder (--check, --target, --help, exit code 2 on CLI/I/O error)
    print("== 5. Lz4Decoder CLI contract checks ==")
    assert run([DECODER, "--help"]).returncode == 0
    assert run([DECODER, "--check", str(blk_p)]).returncode == 0
    assert run([DECODER, "--check", str(blk_p), "--target", "64"]).returncode == 0
    assert run([DECODER, "--check", str(tmp / "crafted_bad-offset.lz4b")]).returncode == 1
    assert run([DECODER, "--check", str(tmp / "nonexistent.lz4b")]).returncode == 2
    assert run([DECODER, "--check", str(blk_p), "--max-out"]).returncode == 2
    assert run([DECODER, "--check", str(blk_p), "--target"]).returncode == 2
    assert run([DECODER, "--check", str(blk_p), "--dict"]).returncode == 2
    total += 8

    print(f"DIFFERENTIAL TESTS PASSED ({total} checks, 0 disagreements)")
PY
