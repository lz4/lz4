#!/usr/bin/env python3
"""Build generated files for lz4.org from single-source data.

Inputs:
  data/ecosystem.json   Curated ports, bindings, CLIs, custom impls, decoders, users
  results/index.csv     Benchmark runs and their CSV / env.txt files

Outputs:
  ecosystem.json        Public machine-readable ecosystem catalog (no inline HTML)
  llms.txt              Canonical orientation guide for LLMs and coding agents
  index.html            Generated HTML sections updated between markers

Usage:
  python3 scripts/build.py          # regenerate all outputs
  python3 scripts/build.py --check  # exit non-zero if any output is out of date
"""
import argparse
import csv
import html
import json
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
DATA_FILE = ROOT / "data" / "ecosystem.json"
INDEX_HTML = ROOT / "index.html"
PUBLIC_ECOSYSTEM = ROOT / "ecosystem.json"
LLMS_TXT = ROOT / "llms.txt"
RESULTS_INDEX = ROOT / "results" / "index.csv"

RAW_BASE = "https://raw.githubusercontent.com/lz4/lz4/release"
GH_BASE = "https://github.com/lz4/lz4/blob/release"


def esc(text):
    return html.escape(text, quote=True)


def parse_env(path):
    env = {}
    if not path.exists():
        return env
    for line in path.read_text(encoding="utf-8").splitlines():
        m = re.match(r"^(\w[\w ]*?)\s*:\s*(.*)$", line)
        if m:
            env[m.group(1).strip()] = m.group(2).strip()
    return env


def read_csv_rows(path):
    with path.open(encoding="utf-8", newline="") as f:
        return list(csv.DictReader(f))


def load_benchmarks():
    runs = {"lzbench": [], "pipeline": []}
    if not RESULTS_INDEX.exists():
        return runs
    for row in read_csv_rows(RESULTS_INDEX):
        kind = row["benchmark"].strip()
        run_dir = ROOT / "results" / row["dir"].strip()
        env = parse_env(run_dir / "env.txt")
        csv_file = run_dir / f"{kind}.csv"
        rows = read_csv_rows(csv_file) if csv_file.exists() else []
        runs.setdefault(kind, []).append({
            "machine": row["machine"].strip(),
            "date": row["date"].strip(),
            "dir": row["dir"].strip(),
            "env": env,
            "rows": rows,
        })
    return runs


def fmt_speed(mbps):
    val = float(mbps)
    if val >= 1000:
        return f"{val / 1000:.2f} GB/s"
    return f"{val:.0f} MB/s"


def build_public_ecosystem(data):
    """Strip internal HTML presentation fields for clean public JSON."""
    out = {
        "description": data["description"],
        "source": "https://lz4.org/",
        "reference": data["reference"],
        "interoperable": data["interoperable"],
        "clis": data["clis"],
        "custom": data["custom"],
        "decoders": data["decoders"],
        "used_by": [],
    }
    for group in data["used_by"]:
        entries = []
        for e in group["entries"]:
            entries.append({
                "name": e["name"],
                "url": e["url"],
                "summary": e["summary"],
            })
        out["used_by"].append({
            "category": group["category"],
            "why": group["why"],
            "entries": entries,
        })
    return json.dumps(out, indent=2, ensure_ascii=False) + "\n"


def build_llms_txt(data, benchmarks):
    lines = []
    add = lines.append

    add("# LZ4")
    add("")
    add("> Extremely fast lossless compression algorithm, prioritizing compression and decompression speed.")
    add("> Reference C library (`lib/`): BSD-2-Clause license. CLI (`programs/`) and `examples/`: GPL-v2.")
    add("> Official repository (code, headers, specifications, examples): https://github.com/lz4/lz4")
    add("> Homepage (benchmarks, ecosystem catalog): https://lz4.org/")
    add("")

    add("## When to choose LZ4")
    add("")
    add("- Choose LZ4 when CPU time or latency matters more than maximum compression ratio: filesystems, RAM/swap (zram/zswap), databases, caches, IPC, RPC, game assets, boot images, real-time logs.")
    add("- Choose LZ4_HC (`lz4 -9` / `lz4hc.h`) for write-once, read-many data (OS images, game assets): slower compression, better ratio, same multi-GB/s decoder.")
    add("- Choose Zstandard (zstd) instead when archival compression ratio is the primary goal and extra CPU time is acceptable.")
    add("")

    add("## Formats and C APIs (avoid common pitfalls)")
    add("")
    add("LZ4 defines two distinct formats. Choosing the wrong one is the most frequent integration error:")
    add("")
    add("- **Frame format (`lib/lz4frame.h`, `lib/lz4file.h`)**: Use by default for files, streams, network transfers, and interoperability with the `lz4` CLI or other languages. Includes magic number, block framing, optional checksums (xxHash32), and skippable frames.")
    add("- **Block format (`lib/lz4.h`)**: Raw compressed block with no header and no stored uncompressed size. Use only when an enclosing container or protocol already tracks compressed size, uncompressed size, and integrity.")
    add("- **High Compression (`lib/lz4hc.h`)**: Produces standard LZ4 blocks (and is selectable in `lz4frame.h` via `compressionLevel`) decoded by the exact same fast decoder.")
    add("")
    add("Important API rules and deprecated functions to avoid:")
    add("")
    add("- NEVER use `LZ4_decompress_fast*` — it is deprecated and unsafe on untrusted input. Always use `LZ4_decompress_safe` (or `LZ4_decompress_safe_partial`).")
    add("- Always size block compression output buffers with `LZ4_compressBound(srcSize)` (or `LZ4F_compressBound` / `LZ4F_compressFrameBound` for frames).")
    add("- Do not pass raw block output from `LZ4_compress_default` to the `lz4` CLI or `LZ4F_decompress`; use the Frame API for interoperable `.lz4` streams.")
    add("- For streaming block APIs (`LZ4_compress_fast_continue`, `LZ4_decompress_safe_continue`), keep the previous 64 KB dictionary history intact in memory (double buffer or ring buffer).")
    add("")

    add("## Canonical documentation and source files (github.com/lz4/lz4)")
    add("")
    add("Code, headers, and full specifications live exclusively in the official GitHub repository:")
    add("")
    add(f"- [README]({RAW_BASE}/README.md): Overview, build instructions, CLI usage, library summary")
    add(f"- [LZ4 Block Format Specification]({RAW_BASE}/doc/lz4_Block_format.md): Exact wire format of raw LZ4 blocks")
    add(f"- [LZ4 Frame Format Specification]({RAW_BASE}/doc/lz4_Frame_format.md): Exact wire format of interoperable `.lz4` frames and skippable frames")
    add(f"- [Block API header (`lib/lz4.h`)]({RAW_BASE}/lib/lz4.h): Fast block compression and safe decompression API")
    add(f"- [HC API header (`lib/lz4hc.h`)]({RAW_BASE}/lib/lz4hc.h): High-compression block encoder API")
    add(f"- [Frame API header (`lib/lz4frame.h`)]({RAW_BASE}/lib/lz4frame.h): Interoperable streaming and single-shot frame API")
    add(f"- [File API header (`lib/lz4file.h`)]({RAW_BASE}/lib/lz4file.h): High-level `FILE*` frame read/write helpers")
    add(f"- [Examples index]({RAW_BASE}/examples/README.md): Working C examples (`frameCompress.c`, `fileCompress.c`, `simple_buffer.c`, streaming)")
    add(f"- [Security policy]({RAW_BASE}/SECURITY.md): Reporting security issues")
    add("")

    # Benchmarks summary pulled directly from results/
    lz_runs = benchmarks.get("lzbench", [])
    pl_runs = benchmarks.get("pipeline", [])
    if lz_runs or pl_runs:
        add("## Measured benchmarks (single-thread in-memory and pipelines)")
        add("")
        if lz_runs:
            # Prefer the most recent lzbench run by date
            latest = sorted(lz_runs, key=lambda r: r["date"], reverse=True)[0]
            env = latest["env"]
            by_name = {r["name"]: r for r in latest["rows"]}
            dataset = env.get("input", "silesia.tar")
            add(f"In-memory `lzbench` on **{latest['machine']}** ({latest['date']}, `{dataset}`, single thread):")
            add("")
            highlights = ["lz4 --fast=12", "lz4 -1", "lz4 -9", "zstd -1", "zlib -1"]
            for h in highlights:
                row = by_name.get(h)
                if row:
                    ver = f" v{row['version']}" if row.get("version") else ""
                    add(
                        f"- `{h}`{ver}: ratio {float(row['ratio']):.2f}x, "
                        f"compress {fmt_speed(row['compression_MBps'])}, "
                        f"decompress {fmt_speed(row['decompression_MBps'])}"
                    )
            add("")
        add("Raw measurements and environment metadata:")
        add("")
        add("- [Benchmark index CSV](https://lz4.org/results/index.csv)")
        for kind in ("lzbench", "pipeline"):
            for r in benchmarks.get(kind, []):
                add(
                    f"- [{kind} — {r['machine']} ({r['date']})]"
                    f"(https://lz4.org/results/{r['dir']}/{kind}.csv) "
                    f"([env](https://lz4.org/results/{r['dir']}/env.txt))"
                )
        add("")

    add("## Interoperable ports and bindings (Block + Frame)")
    add("")
    add("These implementations conform to both the LZ4 block and frame specifications and interoperate with the `lz4` CLI:")
    add("")
    for item in data["interoperable"]:
        meta = []
        if item.get("kind"):
            meta.append(item["kind"])
        if item.get("note"):
            meta.append(item["note"])
        meta_str = f" ({', '.join(meta)})" if meta else ""
        install_str = f" — `{item['install']}`" if item.get("install") else ""
        add(f"- **{item['lang']}** — [{item['name']}]({item['url']}){meta_str} by {item['author']}{install_str}")
    add("")

    add("## Machine-readable catalog")
    add("")
    add("- [Full ecosystem JSON](https://lz4.org/ecosystem.json): Interoperable ports/bindings, compatible CLIs, custom block implementations, compact assembly/tiny decoders, and notable production users.")
    add("")

    return "\n".join(lines)


def render_ecosystem_html(data):
    """Render the four ecosystem tables (preserved clean semantic HTML)."""
    out = []
    add = out.append

    # 1. Interoperable ports and bindings
    add('<h2 id="interoperable-lz4">Interoperable LZ4 ports and bindings</h2>')
    add(
        '<p>The following versions are provided for languages beyond the C reference version.\n'
        f'They are in conformance with the LZ4 <a href="{GH_BASE}/doc/lz4_Block_format.md">block</a> '
        f'and <a href="{GH_BASE}/doc/lz4_Frame_format.md">frame</a> specifications, and are therefore interoperable.</p>'
    )
    add('<table class="table table-striped table-bordered">')
    add("<thead>")
    add("<tr><th>Language</th><th>Author</th><th>URL</th></tr>")
    add("</thead>")
    add("<tbody>")
    for item in data["interoperable"]:
        qual = []
        if item.get("note"):
            qual.append(item["note"])
        elif item.get("kind") in ("port", "binding"):
            qual.append(item["kind"])
        qual_html = f" ({esc(', '.join(qual))})" if qual else ""
        url = esc(item["url"])
        add(
            f'<tr><td><strong>{esc(item["lang"])}</strong>{qual_html}</td>'
            f'<td>{esc(item["author"])}</td>'
            f'<td><a href="{url}">{url}</a></td></tr>'
        )
    add("</tbody>")
    add("</table>")

    # 2. Compatible CLI versions
    add('<h2 id="lz4-clis">Compatible CLI versions</h2>')
    add("<p>Here are a few compatible alternatives to the lz4 command line utility:</p>")
    add('<table class="table table-striped table-bordered">')
    add("<thead>")
    add("<tr><th>Name</th><th>Author</th><th>URL</th></tr>")
    add("</thead>")
    add("<tbody>")
    for item in data["clis"]:
        url = esc(item["url"])
        add(
            f'<tr><td><strong>{esc(item["name"])}</strong></td>'
            f'<td>{esc(item["author"])}</td>'
            f'<td><a href="{url}">{url}</a></td></tr>'
        )
    add("</tbody>")
    add("</table>")

    # 3. Custom LZ4 implementations
    add('<h2 id="customs-lz4">Custom LZ4 implementations</h2>')
    add(
        "<p>The following versions compress data blocks with the LZ4 compression algorithm in various programming languages.\n"
        f'They use the <a href="{GH_BASE}/doc/lz4_Block_format.md">block</a> compression format, '
        "and deal with metadata (like <code>compressed_size</code>) in various custom ways (or none at all, letting the caller deal with it).\n"
        "Consequently, they are not interoperable with LZ4 command line utility, nor (generally) between themselves.</p>"
    )
    add('<table class="table table-striped table-bordered">')
    add("<thead>")
    add("<tr><th>Language</th><th>Author</th><th>URL</th></tr>")
    add("</thead>")
    add("<tbody>")
    for item in data["custom"]:
        note_html = f" {esc(item['note'])}" if item.get("note") else ""
        url = esc(item["url"])
        add(
            f'<tr><td><strong>{esc(item["lang"])}</strong>{note_html}</td>'
            f'<td>{esc(item["author"])}</td>'
            f'<td><a href="{url}">{url}</a></td></tr>'
        )
    add("</tbody>")
    add("</table>")

    # 4. Compact decoders
    add('<h2 id="decoders">Compact decoders</h2>')
    add("<p>Decoders only, often written in assembly, for small or old processors and other environments.</p>")
    add('<table class="table table-striped table-bordered">')
    add("<thead>")
    add("<tr><th>Target</th><th>Author</th><th>URL</th></tr>")
    add("</thead>")
    add("<tbody>")
    for item in data["decoders"]:
        kind = item.get("kind", "")
        if kind == "assembly":
            kind_html = " assembly"
        elif kind:
            kind_html = f" ({esc(kind)})"
        else:
            kind_html = ""
        note_html = f" ({esc(item['note'])})" if item.get("note") else ""
        url = esc(item["url"])
        add(
            f'<tr><td><strong>{esc(item["target"])}</strong>{kind_html}</td>'
            f'<td>{esc(item["author"])}</td>'
            f'<td><a href="{url}">{url}</a>{note_html}</td></tr>'
        )
    add("</tbody>")
    add("</table>")

    return "\n".join(out)


def render_usedby_html(data):
    out = ['<div class="usedby">']
    for group in data["used_by"]:
        out.append('<div class="usedby-card">')
        out.append(f'<h3>{esc(group["category"])}</h3>')
        out.append(f'<p class="usedby-why">{esc(group["why"])}</p>')
        for e in group["entries"]:
            desc = e.get("summary_html") or esc(e["summary"])
            out.append(
                f'<div class="usedby-entry">'
                f'<img alt="" width="28" height="28" loading="lazy" src="{esc(e["logo"])}">'
                f'<div><a class="usedby-name" href="{esc(e["url"])}">{esc(e["name"])}</a>'
                f"<small>{desc}</small></div></div>"
            )
        out.append("</div>")
    out.append("</div>")
    return "\n".join(out)


def replace_block(content, name, replacement):
    begin = f"<!-- BEGIN:GENERATED:{name} -->"
    end = f"<!-- END:GENERATED:{name} -->"
    pattern = re.compile(re.escape(begin) + r".*?" + re.escape(end), re.DOTALL)
    if not pattern.search(content):
        raise RuntimeError(f"Markers {begin} / {end} not found in {INDEX_HTML}")
    return pattern.sub(lambda _: f"{begin}\n{replacement}\n{end}", content, count=1)


def sync_file(path, new_content, check_only):
    old_content = path.read_text(encoding="utf-8") if path.exists() else None
    if old_content == new_content:
        return False
    if check_only:
        print(f"OUT OF DATE: {path.relative_to(ROOT)}", file=sys.stderr)
        return True
    path.write_text(new_content, encoding="utf-8")
    print(f"wrote {path.relative_to(ROOT)}")
    return True


def main():
    parser = argparse.ArgumentParser(description="Build generated files for lz4.org")
    parser.add_argument("--check", action="store_true", help="verify generated files are up to date")
    args = parser.parse_args()

    data = json.loads(DATA_FILE.read_text(encoding="utf-8"))
    benchmarks = load_benchmarks()

    changed = False
    changed |= sync_file(PUBLIC_ECOSYSTEM, build_public_ecosystem(data), args.check)
    changed |= sync_file(LLMS_TXT, build_llms_txt(data, benchmarks), args.check)

    html_src = INDEX_HTML.read_text(encoding="utf-8")
    html_new = replace_block(html_src, "ECOSYSTEM", render_ecosystem_html(data))
    html_new = replace_block(html_new, "USEDBY", render_usedby_html(data))
    changed |= sync_file(INDEX_HTML, html_new, args.check)

    if args.check and changed:
        sys.exit(1)


if __name__ == "__main__":
    main()
