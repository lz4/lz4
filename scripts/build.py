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

    add("## Machine-readable catalog")
    add("")
    add("- [Full ecosystem JSON](https://lz4.org/ecosystem.json): Interoperable ports/bindings, compatible CLIs, custom block implementations, compact assembly/tiny decoders, and notable production users.")
    add("")

    return "\n".join(lines)


def render_hero_stats_html(benchmarks):
    lz_runs = benchmarks.get("lzbench", [])
    if not lz_runs:
        return ""
    latest = sorted(lz_runs, key=lambda r: r["date"], reverse=True)[0]
    by_name = {r["name"]: r for r in latest["rows"]}
    lz1 = by_name.get("lz4 -1")
    lz9 = by_name.get("lz4 -9")
    lzf = by_name.get("lz4 --fast=12")
    if not (lz1 and lz9):
        return ""
    ver = f"v{lz1['version']}" if lz1.get("version") else ""
    fast_note = f"up to {fmt_speed(lzf['compression_MBps'])} with <code>--fast=12</code>" if lzf else "single thread"
    out = [
        '<div class="hero-metrics" aria-label="Measured single-thread performance">',
        '  <div class="metric-card">',
        '    <span class="metric-label">Compression (<code>lz4 -1</code>)</span>',
        f'    <strong class="metric-value">{esc(fmt_speed(lz1["compression_MBps"]))}</strong>',
        f'    <span class="metric-sub">{fast_note}</span>',
        "  </div>",
        '  <div class="metric-card metric-card-accent">',
        '    <span class="metric-label">Decompression</span>',
        f'    <strong class="metric-value">{esc(fmt_speed(lz1["decompression_MBps"]))}</strong>',
        f'    <span class="metric-sub">same decoder for HC (<code>lz4 -9</code>: {esc(fmt_speed(lz9["decompression_MBps"]))})</span>',
        "  </div>",
        '  <div class="metric-card">',
        '    <span class="metric-label">Compression ratio</span>',
        f'    <strong class="metric-value">{float(lz1["ratio"]):.2f}&times; &ndash; {float(lz9["ratio"]):.2f}&times;</strong>',
        '    <span class="metric-sub"><code>lz4 -1</code> fast to <code>lz4 -9</code> HC on silesia.tar</span>',
        "  </div>",
        f'  <p class="hero-metrics-foot">Single-thread in-memory <a href="#benchmarks">lzbench</a> on {esc(latest["machine"])} ({esc(latest["date"])}, LZ4 {esc(ver)}).</p>',
        "</div>",
    ]
    return "\n".join(out)


def kind_badge(kind, note=""):
    if kind == "port":
        return '<span class="badge badge-port">Pure port</span>'
    if kind == "binding":
        lbl = f"C binding · {esc(note)}" if note else "C binding"
        return f'<span class="badge badge-binding">{lbl}</span>'
    if kind == "hybrid":
        lbl = esc(note) if note else "Hybrid"
        return f'<span class="badge badge-hybrid">{lbl}</span>'
    if note:
        return f'<span class="badge badge-neutral">{esc(note)}</span>'
    return ""


def render_ecosystem_html(data):
    """Render the filterable ecosystem directory and compact decoders showcase."""
    n_inter = len(data["interoperable"])
    n_cli = len(data["clis"])
    n_custom = len(data["custom"])
    n_dec = len(data["decoders"])
    n_total = n_inter + n_cli + n_custom + n_dec

    out = []
    add = out.append

    # Unified filter bar (hidden controls enhance progressively with JS)
    add('<div class="eco-toolbar" data-eco-toolbar>')
    add('  <div class="eco-search-wrap">')
    add('    <label class="sr-only" for="eco-search">Filter ecosystem</label>')
    add('    <input id="eco-search" class="eco-search" type="search" placeholder="Filter by language, library, author, CPU (e.g. rust, java, z80, cuda)&hellip;" autocomplete="off">')
    add('    <span class="eco-count" id="eco-count" aria-live="polite"></span>')
    add("  </div>")
    add('  <div class="eco-pills" role="group" aria-label="Filter by category">')
    add(f'    <button type="button" class="pill active" data-eco-cat="all" aria-pressed="true">All <span class="pill-n">{n_total}</span></button>')
    add(f'    <button type="button" class="pill" data-eco-cat="interoperable" aria-pressed="false">Interoperable <span class="pill-n">{n_inter}</span></button>')
    add(f'    <button type="button" class="pill" data-eco-cat="clis" aria-pressed="false">CLIs <span class="pill-n">{n_cli}</span></button>')
    add(f'    <button type="button" class="pill" data-eco-cat="custom" aria-pressed="false">Block / Custom <span class="pill-n">{n_custom}</span></button>')
    add(f'    <button type="button" class="pill" data-eco-cat="decoders" aria-pressed="false">Compact decoders <span class="pill-n">{n_dec}</span></button>')
    add("  </div>")
    add('  <div class="eco-subpills" role="group" aria-label="Filter by implementation type">')
    add('    <span class="eco-sublabel">Type:</span>')
    add('    <button type="button" class="pill pill-sm active" data-eco-kind="all" aria-pressed="true">Any</button>')
    add('    <button type="button" class="pill pill-sm" data-eco-kind="port" aria-pressed="false">Pure port</button>')
    add('    <button type="button" class="pill pill-sm" data-eco-kind="binding" aria-pressed="false">C binding</button>')
    add("  </div>")
    add("</div>")
    add('<p id="eco-empty" class="eco-empty" hidden>No matching entries. Try clearing the search or category filter.</p>')

    # 1. Interoperable ports and bindings
    add('<div class="eco-group" data-eco-group="interoperable">')
    add('<div class="eco-group-head">')
    add('  <h3 id="interoperable-lz4">Interoperable ports and bindings</h3>')
    add('  <span class="badge badge-frame">Block + Frame</span>')
    add("</div>")
    add(
        '<p class="eco-group-desc">Implementations for languages beyond the reference C library. '
        f'They conform to both the LZ4 <a href="{GH_BASE}/doc/lz4_Block_format.md">block</a> '
        f'and <a href="{GH_BASE}/doc/lz4_Frame_format.md">frame</a> specifications and interoperate with the <code>lz4</code> CLI.</p>'
    )
    add('<div class="eco-table-wrap">')
    add('<table class="eco-table">')
    add("<thead><tr><th>Language</th><th>Project</th><th>Implementation</th><th>Install</th><th>Author</th></tr></thead>")
    add("<tbody>")
    for item in data["interoperable"]:
        url = esc(item["url"])
        kind = item.get("kind", "")
        note = item.get("note", "")
        install = item.get("install", "")
        search = " ".join([item["lang"], item["name"], kind, note, item["author"], install]).lower()
        badge_html = kind_badge(kind, note) or '<span class="eco-dash">&mdash;</span>'
        if install:
            install_html = (
                f'<span class="install-cmd"><code>{esc(install)}</code>'
                f'<button type="button" class="copy-btn" data-copy="{esc(install)}" aria-label="Copy install command">Copy</button></span>'
            )
        else:
            install_html = '<span class="eco-dash">&mdash;</span>'
        add(
            f'<tr data-eco-item data-cat="interoperable" data-kind="{esc(kind or "other")}" data-search="{esc(search)}">'
            f'<td class="eco-lang"><strong>{esc(item["lang"])}</strong></td>'
            f'<td class="eco-proj"><a href="{url}">{esc(item["name"])}</a></td>'
            f'<td class="eco-kind">{badge_html}</td>'
            f'<td class="eco-install">{install_html}</td>'
            f'<td class="eco-author">{esc(item["author"])}</td>'
            "</tr>"
        )
    add("</tbody></table></div></div>")

    # 2. Compatible CLI versions
    add('<div class="eco-group" data-eco-group="clis">')
    add('<div class="eco-group-head">')
    add('  <h3 id="lz4-clis">Compatible CLI versions</h3>')
    add('  <span class="badge badge-frame">Frame compatible</span>')
    add("</div>")
    add('<p class="eco-group-desc">Standalone command-line alternatives compatible with the standard <code>.lz4</code> frame format.</p>')
    add('<div class="cli-grid">')
    for item in data["clis"]:
        url = esc(item["url"])
        search = " ".join([item["name"], item["author"], "cli"]).lower()
        add(
            f'<a class="cli-card" href="{url}" data-eco-item data-cat="clis" data-kind="all" data-search="{esc(search)}">'
            f'  <span class="cli-card-name">{esc(item["name"])}</span>'
            f'  <span class="cli-card-author">by {esc(item["author"])}</span>'
            "</a>"
        )
    add("</div></div>")

    # 3. Custom LZ4 implementations
    add('<div class="eco-group" data-eco-group="custom">')
    add('<div class="eco-group-head">')
    add('  <h3 id="customs-lz4">Custom block implementations</h3>')
    add('  <span class="badge badge-block">Block only &middot; non-interoperable</span>')
    add("</div>")
    add(
        '<p class="eco-group-desc">These libraries use the raw '
        f'<a href="{GH_BASE}/doc/lz4_Block_format.md">block</a> format with custom or caller-managed framing '
        '(e.g. <code>compressed_size</code>). They are not directly compatible with the <code>lz4</code> CLI.</p>'
    )
    add('<div class="eco-table-wrap">')
    add('<table class="eco-table">')
    add("<thead><tr><th>Target / Language</th><th>Project</th><th>Scope</th><th>Author</th></tr></thead>")
    add("<tbody>")
    for item in data["custom"]:
        url = esc(item["url"])
        note = item.get("note", "")
        search = " ".join([item["lang"], item["name"], note, item["author"], "block custom"]).lower()
        scope_html = f'<span class="badge badge-block">Block{(" · " + esc(note)) if note else ""}</span>'
        add(
            f'<tr data-eco-item data-cat="custom" data-kind="all" data-search="{esc(search)}">'
            f'<td class="eco-lang"><strong>{esc(item["lang"])}</strong></td>'
            f'<td class="eco-proj"><a href="{url}">{esc(item["name"])}</a></td>'
            f'<td class="eco-kind">{scope_html}</td>'
            f'<td class="eco-author">{esc(item["author"])}</td>'
            "</tr>"
        )
    add("</tbody></table></div></div>")

    # 4. Compact decoders showcase
    add('<div class="eco-group" data-eco-group="decoders">')
    add('<div class="eco-group-head">')
    add('  <h3 id="decoders">Compact decoders</h3>')
    add('  <span class="badge badge-neutral">Decoder only</span>')
    add("</div>")
    add(
        '<p class="eco-group-desc">Minimal decoders — many written in hand-tuned assembly — '
        "demonstrating how small and portable the LZ4 block format is on 8-bit, 16-bit, embedded, and modern CPUs.</p>"
    )
    add('<div class="decoder-grid">')
    for item in data["decoders"]:
        url = esc(item["url"])
        kind = item.get("kind", "")
        note = item.get("note", "")
        search = " ".join([item["target"], kind, note, item["author"], "decoder"]).lower()
        sub = []
        if kind:
            sub.append(esc(kind))
        if note:
            sub.append(esc(note))
        sub_html = f'<span class="decoder-meta">{" &middot; ".join(sub)}</span>' if sub else ""
        add(
            f'<a class="decoder-card" href="{url}" data-eco-item data-cat="decoders" data-kind="all" data-search="{esc(search)}">'
            f'  <span class="decoder-top"><span class="decoder-target">{esc(item["target"])}</span>{sub_html}</span>'
            f'  <span class="decoder-author">{esc(item["author"])}</span>'
            "</a>"
        )
    add("</div></div>")

    return "\n".join(out)


def render_usedby_html(data):
    out = []
    add = out.append
    total = sum(len(g["entries"]) for g in data["used_by"])
    add('<div class="usedby-pills" role="group" aria-label="Filter users by domain">')
    add(f'  <button type="button" class="pill active" data-usedby-filter="all" aria-pressed="true">All <span class="pill-n">{total}</span></button>')
    for group in data["used_by"]:
        cat = group["category"]
        add(f'  <button type="button" class="pill" data-usedby-filter="{esc(cat)}" aria-pressed="false">{esc(cat)} <span class="pill-n">{len(group["entries"])}</span></button>')
    add("</div>")
    add('<div class="usedby">')
    for group in data["used_by"]:
        cat = group["category"]
        add(f'<div class="usedby-card" data-usedby-card="{esc(cat)}">')
        add(f'<h3>{esc(cat)}</h3>')
        add(f'<p class="usedby-why">{esc(group["why"])}</p>')
        for e in group["entries"]:
            desc = e.get("summary_html") or esc(e["summary"])
            add(
                f'<div class="usedby-entry">'
                f'<img alt="" width="28" height="28" loading="lazy" src="{esc(e["logo"])}">'
                f'<div><a class="usedby-name" href="{esc(e["url"])}">{esc(e["name"])}</a>'
                f"<small>{desc}</small></div></div>"
            )
        add("</div>")
    add("</div>")
    return "\n".join(out)


def render_footer_meta_html():
    assets = [ROOT / "css" / "site.css", ROOT / "js" / "charts.js"]
    asset_kb = sum(p.stat().st_size for p in assets if p.exists()) / 1024.0
    return (
        f"Static HTML + CSS + vanilla JS (~{asset_kb:.0f} KB assets, zero external dependencies or trackers). "
        'Machine-readable: <a href="llms.txt">llms.txt</a> &middot; '
        '<a href="ecosystem.json">ecosystem.json</a> &middot; '
        '<a href="results/index.csv">results/index.csv</a>.'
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
    html_new = replace_block(html_src, "HERO_STATS", render_hero_stats_html(benchmarks))
    html_new = replace_block(html_new, "ECOSYSTEM", render_ecosystem_html(data))
    html_new = replace_block(html_new, "USEDBY", render_usedby_html(data))
    html_new = replace_block(html_new, "FOOTER_META", render_footer_meta_html())
    changed |= sync_file(INDEX_HTML, html_new, args.check)

    if args.check and changed:
        sys.exit(1)


if __name__ == "__main__":
    main()
