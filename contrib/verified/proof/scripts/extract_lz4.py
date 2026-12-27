#!/usr/bin/env python3
"""Extract the LZ4 block decoder from lib/lz4.c into Lz4Proof/Program/Lz4Src.lean.

ProofCert's whole-translation-unit VerifierWF check inspects every function present in the
exported C file.  To prove the unmodified decoder in lib/lz4.c without editing lib/lz4.c,
this script generates a temporary C translation unit that wraps the three unreachable
compressor-only / obsolete-wrapper sections in `#if 0 ... #endif`, verifies byte-for-byte
that the entire "Decompression functions" section is untouched, appends a minimal `main`,
and runs ProofCert's `csem-extract.sh`.
"""

import argparse
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path


def find_unique(lines: list[str], needle: str) -> int:
    matches = [i for i, line in enumerate(lines) if needle in line]
    if len(matches) != 1:
        raise RuntimeError(
            f"Expected exactly 1 occurrence of {needle!r} in lib/lz4.c, found {len(matches)}: {matches}"
        )
    return matches[0]


def make_decoder_tu(lz4_c: Path) -> str:
    src = lz4_c.read_text(encoding="utf-8")
    lines = src.splitlines(keepends=True)

    # 1. LZ4_count (compressor-only match-length counter)
    idx_stepsize = find_unique(lines, "#define STEPSIZE sizeof(reg_t)")
    idx_commondefs = find_unique(lines, "#ifndef LZ4_COMMONDEFS_ONLY")

    # 2. Compression functions section
    idx_comp_banner = find_unique(lines, "*  Compression functions")
    idx_decomp_banner = find_unique(lines, "*  Decompression functions")
    comp_start = idx_comp_banner - 1
    decomp_start = idx_decomp_banner - 1
    assert "/*" in lines[comp_start], f"Unexpected line before Compression banner: {lines[comp_start]!r}"
    assert "/*" in lines[decomp_start], f"Unexpected line before Decompression banner: {lines[decomp_start]!r}"

    # 3. Obsolete functions & deprecated unsafe LZ4_decompress_fast* wrappers
    idx_obs_banner = find_unique(lines, "*  Obsolete Functions")
    idx_end_commondefs = find_unique(lines, "#endif   /* LZ4_COMMONDEFS_ONLY */")
    obs_start = idx_obs_banner - 1
    assert "/*" in lines[obs_start], f"Unexpected line before Obsolete banner: {lines[obs_start]!r}"

    assert idx_stepsize < idx_commondefs < comp_start < decomp_start < obs_start < idx_end_commondefs

    # Preserve the entire Decompression functions section verbatim
    original_decoder_section = "".join(lines[decomp_start:obs_start])

    out_lines: list[str] = []
    out_lines.extend(lines[: idx_stepsize + 1])
    out_lines.append("#if 0 /* compressor-only: LZ4_count */\n")
    out_lines.extend(lines[idx_stepsize + 1 : idx_commondefs])
    out_lines.append("#endif /* compressor-only: LZ4_count */\n")
    out_lines.extend(lines[idx_commondefs:comp_start])
    out_lines.append("#if 0 /* compressor-only: compression functions */\n")
    out_lines.extend(lines[comp_start:decomp_start])
    out_lines.append("#endif /* compressor-only: compression functions */\n")
    out_lines.extend(lines[decomp_start:obs_start])
    out_lines.append("#if 0 /* compressor-only: obsolete wrappers */\n")
    out_lines.extend(lines[obs_start:idx_end_commondefs])
    out_lines.append("#endif /* compressor-only: obsolete wrappers */\n")
    out_lines.extend(lines[idx_end_commondefs:])
    out_lines.append("\n/* Minimal entry point for ProofCert program verification. */\n")
    out_lines.append("int main(void) { return 0; }\n")

    rendered = "".join(out_lines)
    if original_decoder_section not in rendered:
        raise RuntimeError("Integrity check failed: decoder section was altered!")
    return rendered


def make_compressor_tu(lz4_c: Path) -> str:
    """Build a TU keeping the VerifierWF-clean compressor helpers of lib/lz4.c verbatim.

    ProofCert's whole-TU VerifierWF check rejects functions with unsequenced side effects
    inside binary operands or call arguments (`unorderedEffect`, e.g. `LZ4_read32(a) == LZ4_read32(b)`).
    Until those functions are either hoisted or verified separately, this TU excludes only the
    unreachable functions containing `unorderedEffect` (and the decoder/obsolete sections) via
    `#if 0 ... #endif`, while asserting byte-for-byte identity of every kept compressor helper.
    """
    src = lz4_c.read_text(encoding="utf-8")
    lines = src.splitlines(keepends=True)

    # 1. Exclude LZ4_count (has LZ4_read_ARCH(pMatch) ^ LZ4_read_ARCH(pIn))
    idx_stepsize = find_unique(lines, "#define STEPSIZE sizeof(reg_t)")
    idx_commondefs = find_unique(lines, "#ifndef LZ4_COMMONDEFS_ONLY")

    # 2. Exclude LZ4_hashPosition (has LZ4_hash5(LZ4_read_ARCH(p), tableType))
    idx_hashpos = find_unique(lines, "LZ4_hashPosition(const void* const p, tableType_t const tableType)")
    idx_clearhash = find_unique(lines, "LZ4_clearHash(U32 h, void* tableBase, tableType_t const tableType)")

    # 3. Exclude LZ4_putPosition (calls LZ4_hashPosition)
    idx_putpos = find_unique(lines, "LZ4_putPosition(const BYTE* p, void* tableBase, tableType_t tableType, const BYTE* base)")
    idx_getidx = find_unique(lines, "LZ4_getIndexOnHash(U32 h, const void* tableBase, tableType_t tableType)")

    # 4. Exclude LZ4_match8 .. LZ4_compress_generic (unorderedEffect in LZ4_match8 / LZ4_compress_generic_validated)
    idx_match8 = find_unique(lines, "LZ4_match8(const void* p, const void* q)")
    idx_clampacc = find_unique(lines, "static int LZ4_clampAcceleration(int acceleration)")

    # 5. Exclude LZ4_compress_fastReset_generic .. LZ4_compress_fast_extState (calls excluded LZ4_compress_generic)
    idx_fastreset_gen = find_unique(lines, "LZ4_FORCE_INLINE int LZ4_compress_fastReset_generic(")
    idx_outwrap = find_unique(lines, "static int LZ4_outputMayWrap(const char* dst, int srcSize)")

    # 6. Exclude LZ4_compress_exact .. LZ4_initStream (calls excluded LZ4_compress_generic / unorderedEffect)
    idx_comp_exact = find_unique(lines, "LZ4_FORCE_NOINLINE int LZ4_compress_exact(")
    idx_resetstream = find_unique(lines, "void LZ4_resetStream (LZ4_stream_t* LZ4_stream)")

    # 7. Exclude LZ4_freeStream .. end of commondefs (streaming + decoder + obsolete)
    idx_freestream = find_unique(lines, "int LZ4_freeStream (LZ4_stream_t* LZ4_stream)")
    idx_end_commondefs = find_unique(lines, "#endif   /* LZ4_COMMONDEFS_ONLY */")

    assert (
        idx_stepsize < idx_commondefs < idx_hashpos < idx_clearhash
        < idx_putpos < idx_getidx < idx_match8 < idx_clampacc
        < idx_fastreset_gen < idx_outwrap < idx_comp_exact < idx_resetstream
        < idx_freestream < idx_end_commondefs
    )

    kept_sections = [
        "".join(lines[: idx_stepsize + 1]),
        "".join(lines[idx_commondefs:idx_hashpos]),
        "".join(lines[idx_clearhash:idx_putpos]),
        "".join(lines[idx_getidx:idx_match8]),
        "".join(lines[idx_clampacc:idx_fastreset_gen]),
        "".join(lines[idx_outwrap:idx_comp_exact]),
        "".join(lines[idx_resetstream:idx_freestream]),
    ]

    out_lines: list[str] = []
    out_lines.extend(lines[: idx_stepsize + 1])
    out_lines.append("#if 0 /* excluded: LZ4_count */\n")
    out_lines.extend(lines[idx_stepsize + 1 : idx_commondefs])
    out_lines.append("#endif\n")
    out_lines.extend(lines[idx_commondefs:idx_hashpos])
    out_lines.append("#if 0 /* excluded: LZ4_hashPosition */\n")
    out_lines.extend(lines[idx_hashpos:idx_clearhash])
    out_lines.append("#endif\n")
    out_lines.extend(lines[idx_clearhash:idx_putpos])
    out_lines.append("#if 0 /* excluded: LZ4_putPosition */\n")
    out_lines.extend(lines[idx_putpos:idx_getidx])
    out_lines.append("#endif\n")
    out_lines.extend(lines[idx_getidx:idx_match8])
    out_lines.append("#if 0 /* excluded: LZ4_match8..LZ4_compress_generic */\n")
    out_lines.extend(lines[idx_match8:idx_clampacc])
    out_lines.append("#endif\n")
    out_lines.extend(lines[idx_clampacc:idx_fastreset_gen])
    out_lines.append("#if 0 /* excluded: LZ4_compress_fastReset_generic..LZ4_compress_fast_extState */\n")
    out_lines.extend(lines[idx_fastreset_gen:idx_outwrap])
    out_lines.append("#endif\n")
    out_lines.extend(lines[idx_outwrap:idx_comp_exact])
    out_lines.append("#if 0 /* excluded: LZ4_compress_exact..LZ4_initStream */\n")
    out_lines.extend(lines[idx_comp_exact:idx_resetstream])
    out_lines.append("#endif\n")
    out_lines.extend(lines[idx_resetstream:idx_freestream])
    out_lines.append("#if 0 /* excluded: LZ4_freeStream..obsolete */\n")
    out_lines.extend(lines[idx_freestream:idx_end_commondefs])
    out_lines.append("#endif\n")
    out_lines.extend(lines[idx_end_commondefs:])
    out_lines.append("\n/* Minimal entry point keeping static compressor helpers alive for ProofCert. */\n")
    out_lines.append("int main(void) {\n")
    out_lines.append("    if (0) {\n")
    out_lines.append("        BYTE buf[16];\n")
    out_lines.append("        U32 tbl[16];\n")
    out_lines.append("        (void)LZ4_NbCommonBytes(1);\n")
    out_lines.append("        (void)LZ4_read32(buf);\n")
    out_lines.append("        (void)LZ4_read_ARCH(buf);\n")
    out_lines.append("        LZ4_write16(buf, 0);\n")
    out_lines.append("        LZ4_write32(buf, 0);\n")
    out_lines.append("        LZ4_writeLE16(buf, 0);\n")
    out_lines.append("        LZ4_wildCopy8(buf, buf, buf);\n")
    out_lines.append("        (void)LZ4_hash4(0, byU32);\n")
    out_lines.append("        (void)LZ4_hash5(0, byU32);\n")
    out_lines.append("        LZ4_clearHash(0, tbl, byU32);\n")
    out_lines.append("        LZ4_putIndexOnHash(0, 0, tbl, byU32);\n")
    out_lines.append("        (void)LZ4_getIndexOnHash(0, tbl, byU32);\n")
    out_lines.append("        (void)LZ4_clampAcceleration(1);\n")
    out_lines.append("        (void)LZ4_largeInputTableType((const char*)buf);\n")
    out_lines.append("        (void)LZ4_outputMayWrap((const char*)buf, 0);\n")
    out_lines.append("        (void)LZ4_dictInputMayWrap((const char*)buf, 0);\n")
    out_lines.append("    }\n")
    out_lines.append("    return 0;\n")
    out_lines.append("}\n")

    rendered = "".join(out_lines)
    for idx, sec in enumerate(kept_sections):
        if sec not in rendered:
            raise RuntimeError(f"Integrity check failed: compressor section #{idx} was altered!")
    return rendered


def run_extract(
    extractor: Path,
    lib_dir: Path,
    tu_name: str,
    tu_text: str,
    namespace: str,
    prog_name: str,
    out_dir: Path,
    env: dict[str, str],
) -> int:
    out_dir.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="lz4_proofcert_") as tmp:
        tu_path = Path(tmp) / tu_name
        tu_path.write_text(tu_text, encoding="utf-8")

        cmd = [
            "bash",
            str(extractor),
            "--ns", namespace,
            "--name-ids",
            "--first-unused", "100000",
            "--out-dir", str(out_dir),
            "--no-build",
            "--force",
            "--cflags", f"-I{lib_dir}",
            str(tu_path),
            prog_name,
        ]
        res = subprocess.run(cmd, env=env)
        return res.returncode


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--lz4-c", required=True, type=Path, help="Path to lib/lz4.c")
    ap.add_argument("--proofcert", required=True, type=Path, help="Path to ProofCert checkout")
    ap.add_argument("--out-dir", required=True, type=Path, help="Output directory for Lz4Src.lean")
    ap.add_argument(
        "--comp-out-dir",
        type=Path,
        default=None,
        help="Optional output directory for CompSrc.lean (compressor TU)",
    )
    ap.add_argument("--exporter", type=Path, default=None, help="Optional path to prebuilt csyntax2sexp-rs binary")
    args = ap.parse_args()

    lz4_c = args.lz4_c.resolve()
    lib_dir = lz4_c.parent
    proofcert = args.proofcert.resolve()
    out_dir = args.out_dir.resolve()

    extractor = proofcert / "verifier" / "tools" / "csem-extract.sh"
    if not extractor.is_file():
        print(f"ERROR: ProofCert extractor not found at {extractor}", file=sys.stderr)
        return 1

    env = os.environ.copy()
    if args.exporter is not None:
        env["CSYNTAX2SEXP_LGPL"] = str(args.exporter.resolve())

    rc = run_extract(
        extractor, lib_dir, "lz4_decoder_tu.c", make_decoder_tu(lz4_c),
        "Lz4Proof.Program", "Lz4", out_dir, env,
    )
    if rc != 0:
        return rc

    if args.comp_out_dir is not None:
        rc = run_extract(
            extractor, lib_dir, "lz4_compressor_tu.c", make_compressor_tu(lz4_c),
            "Lz4Proof.Compress.Program", "Comp", args.comp_out_dir.resolve(), env,
        )
        if rc != 0:
            return rc

    return 0


if __name__ == "__main__":
    raise SystemExit(main())
