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


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--lz4-c", required=True, type=Path, help="Path to lib/lz4.c")
    ap.add_argument("--proofcert", required=True, type=Path, help="Path to ProofCert checkout")
    ap.add_argument("--out-dir", required=True, type=Path, help="Output directory for Lz4Src.lean")
    ap.add_argument("--exporter", type=Path, default=None, help="Optional path to prebuilt csyntax2sexp-rs binary")
    args = ap.parse_args()

    lz4_c = args.lz4_c.resolve()
    lib_dir = lz4_c.parent
    proofcert = args.proofcert.resolve()
    out_dir = args.out_dir.resolve()
    out_dir.mkdir(parents=True, exist_ok=True)

    extractor = proofcert / "verifier" / "tools" / "csem-extract.sh"
    if not extractor.is_file():
        print(f"ERROR: ProofCert extractor not found at {extractor}", file=sys.stderr)
        return 1

    tu_text = make_decoder_tu(lz4_c)

    env = os.environ.copy()
    if args.exporter is not None:
        env["CSYNTAX2SEXP_LGPL"] = str(args.exporter.resolve())

    with tempfile.TemporaryDirectory(prefix="lz4_proofcert_") as tmp:
        tu_path = Path(tmp) / "lz4_decoder_tu.c"
        tu_path.write_text(tu_text, encoding="utf-8")

        cmd = [
            "bash",
            str(extractor),
            "--ns", "Lz4Proof.Program",
            "--name-ids",
            "--first-unused", "100000",
            "--out-dir", str(out_dir),
            "--no-build",
            "--force",
            "--cflags", f"-I{lib_dir}",
            str(tu_path),
            "Lz4",
        ]
        res = subprocess.run(cmd, env=env)
        return res.returncode


if __name__ == "__main__":
    raise SystemExit(main())
