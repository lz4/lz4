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
    add("- NEVER use `LZ4_decompress_fast*` — it is deprecated and unsafe on untrusted input (can be compiled out in static builds with `LZ4_STATIC_LINKING_ONLY_DISABLE_DECOMPRESS_FAST`). Always use `LZ4_decompress_safe` (or `LZ4_decompress_safe_partial`).")
    add("- Always size block compression output buffers with `LZ4_compressBound(srcSize)` (or `LZ4F_compressBound` / `LZ4F_compressFrameBound` for frames).")
    add("- Do not pass raw block output from `LZ4_compress_default` to the `lz4` CLI or `LZ4F_decompress`; use the Frame API for interoperable `.lz4` streams.")
    add("- For streaming block APIs (`LZ4_compress_fast_continue`, `LZ4_decompress_safe_continue`), keep the previous 64 KB dictionary history intact in memory (double buffer or ring buffer).")
    add("- After an error from `LZ4F_decompress()`, call `LZ4F_resetDecompressionContext()` before reusing the context.")
    add("")

    add("## Canonical documentation and source files (github.com/lz4/lz4)")
    add("")
    add("Code, headers, and full specifications live exclusively in the official GitHub repository:")
    add("")
    add(f"- [README]({RAW_BASE}/README.md): Overview, build instructions, CLI usage, library summary")
    add(f"- [Library build guide (`lib/README.md`)]({RAW_BASE}/lib/README.md): Build macros, freestanding block & frame decoding (`LZ4_FREESTANDING`), static opt-outs")
    add(f"- [LZ4 Block Format Specification]({RAW_BASE}/doc/lz4_Block_format.md): Exact wire format of raw LZ4 blocks")
    add(f"- [LZ4 Frame Format Specification]({RAW_BASE}/doc/lz4_Frame_format.md): Exact wire format of interoperable `.lz4` frames and skippable frames")
    add(f"- [Block API header (`lib/lz4.h`)]({RAW_BASE}/lib/lz4.h): Fast block compression and safe decompression API")
    add(f"- [HC API header (`lib/lz4hc.h`)]({RAW_BASE}/lib/lz4hc.h): High-compression block encoder API")
    add(f"- [Frame API header (`lib/lz4frame.h`)]({RAW_BASE}/lib/lz4frame.h): Interoperable streaming and single-shot frame API")
    add(f"- [File API header (`lib/lz4file.h`)]({RAW_BASE}/lib/lz4file.h): High-level `FILE*` frame read/write helpers")
    add(f"- [Examples index]({RAW_BASE}/examples/README.md): Working C examples (`frameCompress.c`, `fileCompress.c`, `simple_buffer.c`, streaming)")
    add(f"- [Security policy]({RAW_BASE}/SECURITY.md): Reporting security issues")
    add("")

    lz_runs = benchmarks.get("lzbench", [])
    pl_runs = benchmarks.get("pipeline", [])
    if lz_runs or pl_runs:
        add("## Measured benchmarks (single-thread in-memory and pipelines)")
        add("")
        if lz_runs:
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

    add("## Machine-readable catalog and tools")
    add("")
    add("- [Full ecosystem JSON](https://lz4.org/ecosystem.json): Interoperable ports/bindings, compatible CLIs, custom block implementations, compact assembly/tiny decoders, and notable production users.")
    add("- [LZ4 Block Format Inspector](https://lz4.org/inspector.html): Interactive client-side encoder, hex dissector, and teaching reference for the LZ4 block wire format.")
    add("")

    return "\n".join(lines)


def kind_text(kind, note=""):
    if kind == "port":
        return "port"
    if kind == "binding":
        return f"C binding ({esc(note)})" if note else "C binding"
    if kind == "rust-binding":
        return f"Rust binding ({esc(note)})" if note else "Rust binding"
    if kind == "hybrid":
        return esc(note) if note else "hybrid"
    return esc(note) if note else "&mdash;"


def render_ecosystem_html(data):
    """Render the ecosystem tables and compact decoders in a flat technical-reference style."""
    out = []
    add = out.append

    # Quiet single-line filter bar
    add('<div class="eco-bar" data-eco-toolbar>')
    add('  <label class="sr-only" for="eco-search">Filter ecosystem</label>')
    add('  <input id="eco-search" class="eco-search" type="search" placeholder="Filter by language, library, author, CPU&hellip;" autocomplete="off">')
    add('  <div class="eco-tabs" role="group" aria-label="Filter by category">')
    add('    <button type="button" class="eco-tab active" data-eco-cat="all" aria-pressed="true">All</button>')
    add('    <button type="button" class="eco-tab" data-eco-cat="interoperable" aria-pressed="false">Interoperable</button>')
    add('    <button type="button" class="eco-tab" data-eco-cat="clis" aria-pressed="false">CLIs</button>')
    add('    <button type="button" class="eco-tab" data-eco-cat="custom" aria-pressed="false">Block / custom</button>')
    add('    <button type="button" class="eco-tab" data-eco-cat="decoders" aria-pressed="false">Compact decoders</button>')
    add("  </div>")
    add('  <span class="eco-count" id="eco-count" aria-live="polite"></span>')
    add("</div>")
    add('<p id="eco-empty" class="eco-empty" hidden>No matching entries.</p>')

    # 1. Interoperable ports and bindings
    add('<div class="eco-group" data-eco-group="interoperable">')
    add('<h3 id="interoperable-lz4">Interoperable ports and bindings</h3>')
    add(
        '<p class="eco-group-desc">Conform to both the LZ4 '
        f'<a href="{GH_BASE}/doc/lz4_Block_format.md">block</a> and '
        f'<a href="{GH_BASE}/doc/lz4_Frame_format.md">frame</a> specifications; interoperable with the <code>lz4</code> CLI.</p>'
    )
    add('<div class="table-scroll">')
    add('<table class="table eco-table">')
    add("<thead><tr><th>Language</th><th>Project</th><th>Type</th><th>Install</th><th>Author</th></tr></thead>")
    add("<tbody>")
    for item in data["interoperable"]:
        url = esc(item["url"])
        kind = item.get("kind", "")
        note = item.get("note", "")
        install = item.get("install", "")
        search = " ".join([item["lang"], item["name"], kind, note, item["author"], install]).lower()
        if install:
            install_html = (
                f'<span class="install-cmd"><code>{esc(install)}</code>'
                f'<button type="button" class="copy-btn" data-copy="{esc(install)}" aria-label="Copy install command">copy</button></span>'
            )
        else:
            install_html = '<span class="muted">&mdash;</span>'
        add(
            f'<tr data-eco-item data-cat="interoperable" data-search="{esc(search)}">'
            f'<td class="eco-lang"><strong>{esc(item["lang"])}</strong></td>'
            f'<td class="eco-proj"><a href="{url}">{esc(item["name"])}</a></td>'
            f'<td class="eco-type">{kind_text(kind, note)}</td>'
            f'<td class="eco-install">{install_html}</td>'
            f'<td class="eco-author">{esc(item["author"])}</td>'
            "</tr>"
        )
    add("</tbody></table></div></div>")

    # 2. Compatible CLI versions
    add('<div class="eco-group" data-eco-group="clis">')
    add('<h3 id="lz4-clis">Compatible CLI versions</h3>')
    add('<p class="eco-group-desc">Standalone command-line alternatives compatible with the standard <code>.lz4</code> frame format.</p>')
    add('<div class="table-scroll">')
    add('<table class="table eco-table eco-table-compact">')
    add("<thead><tr><th>Name</th><th>Author</th><th>URL</th></tr></thead>")
    add("<tbody>")
    for item in data["clis"]:
        url = esc(item["url"])
        search = " ".join([item["name"], item["author"], "cli"]).lower()
        add(
            f'<tr data-eco-item data-cat="clis" data-search="{esc(search)}">'
            f'<td class="eco-proj"><a href="{url}"><strong>{esc(item["name"])}</strong></a></td>'
            f'<td class="eco-author">{esc(item["author"])}</td>'
            f'<td class="eco-url"><a href="{url}">{url}</a></td>'
            "</tr>"
        )
    add("</tbody></table></div></div>")

    # 3. Custom LZ4 implementations
    add('<div class="eco-group" data-eco-group="custom">')
    add('<h3 id="customs-lz4">Custom block implementations</h3>')
    add(
        '<p class="eco-group-desc">Use the raw '
        f'<a href="{GH_BASE}/doc/lz4_Block_format.md">block</a> format with custom or caller-managed framing '
        "(e.g. <code>compressed_size</code>); not interoperable with the <code>lz4</code> CLI.</p>"
    )
    add('<div class="table-scroll">')
    add('<table class="table eco-table eco-table-compact">')
    add("<thead><tr><th>Target</th><th>Project</th><th>Notes</th><th>Author</th></tr></thead>")
    add("<tbody>")
    for item in data["custom"]:
        url = esc(item["url"])
        note = item.get("note", "")
        search = " ".join([item["lang"], item["name"], note, item["author"], "block custom"]).lower()
        scope = f"block only, {esc(note)}" if note else "block only"
        add(
            f'<tr data-eco-item data-cat="custom" data-search="{esc(search)}">'
            f'<td class="eco-lang"><strong>{esc(item["lang"])}</strong></td>'
            f'<td class="eco-proj"><a href="{url}">{esc(item["name"])}</a></td>'
            f'<td class="eco-type">{scope}</td>'
            f'<td class="eco-author">{esc(item["author"])}</td>'
            "</tr>"
        )
    add("</tbody></table></div></div>")

    # 4. Compact decoders — dense typographic index
    add('<div class="eco-group" data-eco-group="decoders">')
    add('<h3 id="decoders">Compact decoders</h3>')
    add(
        '<p class="eco-group-desc">Decoders only — often written in assembly — for small, embedded, or retro processors and other constrained environments.</p>'
    )
    add('<ul class="decoder-list">')
    for item in data["decoders"]:
        url = esc(item["url"])
        kind = item.get("kind", "")
        note = item.get("note", "")
        search = " ".join([item["target"], kind, note, item["author"], "decoder"]).lower()
        meta_parts = [p for p in (kind, note) if p]
        meta_html = f' <span class="decoder-kind">({esc(", ".join(meta_parts))})</span>' if meta_parts else ""
        add(
            f'<li data-eco-item data-cat="decoders" data-search="{esc(search)}">'
            f'<a class="decoder-target" href="{url}">{esc(item["target"])}</a>{meta_html}'
            f'<span class="decoder-author">{esc(item["author"])}</span>'
            "</li>"
        )
    add("</ul></div>")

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


def render_footer_meta_html():
    assets = [ROOT / "css" / "site.css", ROOT / "js" / "charts.js"]
    asset_kb = sum(p.stat().st_size for p in assets if p.exists()) / 1024.0
    return (
        'Machine-readable: <a href="llms.txt">llms.txt</a> &middot; '
        '<a href="ecosystem.json">ecosystem.json</a> &middot; '
        f'<a href="results/index.csv">results/index.csv</a> &mdash; '
        f"static HTML/CSS/JS (~{asset_kb:.0f} KB assets, zero external dependencies)."
    )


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
    html_new = replace_block(html_new, "FOOTER_META", render_footer_meta_html())
    changed |= sync_file(INDEX_HTML, html_new, args.check)

    if args.check and changed:
        sys.exit(1)


if __name__ == "__main__":
    main()
