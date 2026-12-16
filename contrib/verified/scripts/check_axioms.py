#!/usr/bin/env python3
"""Generic axiom audit for any Lake project with a theorems module.

Usage: check_axioms.py [--source-root DIR] [--module MODULE]
                       [--exclude RELPATH ...]

Adopted from proofcert's / zstd's axiom audit:
- Scans all .lean files in the project (excluding .lake/ and --exclude) for
  forbidden constructs (sorry, axiom, opaque, native_decide, #[extern], etc.).
- Derives the expected theorem list from the theorems module source.
- Runs a Lean discovery probe to confirm every theorem in that module depends
  only on {propext, Classical.choice, Quot.sound}.
- Runs one `#print axioms` probe per theorem in a temp directory outside the
  project.
"""

import argparse
import os
import pathlib
import re
import subprocess
import sys
import tempfile

STATED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

FORBIDDEN_RE = re.compile(
    r"\b(sorry|sorryAx|admit|axiom|opaque|native_decide|macro_rules|elab_rules"
    r"|run_cmd|run_elab|run_meta|initialize|builtin_initialize)\b"
    r"|\+native|implemented_by|@\[extern|#print"
)

DECL_RE = re.compile(
    r"^[ \t]*(?:@\[[^\]]*\][ \t]*)?"
    r"(?:(?:public|private|protected|noncomputable|partial|unsafe|nonrec)[ \t]+)*"
    r"(theorem|lemma|def|abbrev|instance|structure|inductive|class|opaque|axiom)"
    r"[ \t]+([^\s(:{\[]+)",
    re.M,
)
SCOPE_RE = re.compile(r"^[ \t]*(namespace|section|end)\b[ \t]*([^\s-]*)", re.M)

MODULE_RE = re.compile(r"[A-Za-z_][A-Za-z0-9_']*(\.[A-Za-z_][A-Za-z0-9_']*)*")


def make_discovery_probe(module):
    return f"""import {module}
import Lean
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let stated : List Name := [`propext, `Classical.choice, `Quot.sound]
  let mut found : Array Name := #[]
  for (name, info) in env.constants do
    if !info.isTheorem then continue
    let some idx := env.getModuleIdxFor? name | continue
    let some mod := env.header.moduleNames[idx]? | continue
    if mod != `{module} then continue
    if name.components.any (fun c => c.toString.startsWith "_") then continue
    found := found.push name
  if found.isEmpty then
    throwError "axiom audit: no theorems discovered in module {module}"
  let sorted := found.qsort (fun a b => a.toString < b.toString)
  for thm in sorted do
    let axioms ← Lean.collectAxioms thm
    for ax in axioms do
      if ax ∉ stated then
        throwError s!"axiom audit: {{thm}} depends on unstated axiom {{ax}}"
    let csv := String.intercalate "," (axioms.toList.map fun a => a.toString)
    logInfo s!"AXIOM_AUDIT {{thm}} [{{csv}}]"
  logInfo s!"AXIOM_AUDIT_COUNT {{sorted.size}}"
"""


def is_ident(c):
    return c.isalnum() or c in "_'!?."


def literal_end(src, i):
    m = re.match(r'r(#*)"', src[i:])
    if m:
        close = '"' + m.group(1)
        j = src.find(close, i + m.end())
        return len(src) if j < 0 else j + len(close)
    j = i + 1
    while j < len(src):
        if src[j] == "\\":
            j += 2
        elif src[j] == '"':
            return j + 1
        else:
            j += 1
    return len(src)


def strip_comments(src):
    out = []
    i, n, depth = 0, len(src), 0
    while i < n:
        c, two = src[i], src[i : i + 2]
        if depth:
            if two == "/-":
                depth, i = depth + 1, i + 2
                out.append("  ")
            elif two == "-/":
                depth, i = depth - 1, i + 2
                out.append("  ")
            else:
                out.append("\n" if c == "\n" else " ")
                i += 1
            continue
        if two == "/-":
            depth, i = 1, i + 2
            out.append("  ")
        elif two == "--":
            j = src.find("\n", i)
            j = n if j < 0 else j
            out.append(" " * (j - i))
            i = j
        elif c == '"' or (
            c == "r" and re.match(r'r#*"', src[i:]) and not (i and is_ident(src[i - 1]))
        ):
            j = literal_end(src, i)
            out.append(src[i:j])
            i = j
        elif c == "'" and not (i and is_ident(src[i - 1])):
            m = re.match(r"'(\\(x[0-9a-fA-F]{2}|u[0-9a-fA-F]{4}|.)|[^\\'\n])'", src[i:])
            j = i + (m.end() if m else 1)
            out.append(src[i:j])
            i = j
        elif c == "«":
            j = src.find("»", i)
            j = n if j < 0 else j + 1
            out.append(src[i:j])
            i = j
        else:
            out.append(c)
            i += 1
    return "".join(out)


def scan_sources(root, excludes=()):
    errors = []
    excluded = [pathlib.PurePosixPath(e) for e in excludes]
    for path in sorted(root.rglob("*.lean")):
        if ".lake" in path.parts:
            continue
        rel = path.relative_to(root)
        if any(rel == e or e in rel.parents for e in excluded):
            continue
        raw = path.read_text(encoding="utf-8", errors="replace").splitlines()
        stripped = strip_comments("\n".join(raw)).splitlines()
        for lineno, line in enumerate(stripped, 1):
            m = FORBIDDEN_RE.search(line)
            if m:
                errors.append(
                    f"{rel}:{lineno}: forbidden {m.group(0)!r} | {raw[lineno - 1].strip()}"
                )
    return errors


def module_path(root, module):
    return root / (module.replace(".", "/") + ".lean")


def derive_expected_theorems(root, module):
    path = module_path(root, module)
    code = strip_comments(path.read_text(encoding="utf-8"))
    events = [(m.start(), "scope", m) for m in SCOPE_RE.finditer(code)]
    events += [(m.start(), "decl", m) for m in DECL_RE.finditer(code)]
    stack, names = [], []
    for _, what, m in sorted(events, key=lambda e: e[0]):
        if what == "scope":
            kw, name = m.group(1), m.group(2)
            if kw in ("namespace", "section"):
                stack.append((kw, name))
            elif stack:
                stack.pop()
            continue
        kind, name = m.group(1), m.group(2)
        if kind not in ("theorem", "lemma"):
            continue
        ns = ".".join(n for k, n in stack if k == "namespace" and n)
        full = (
            name[len("_root_.") :]
            if name.startswith("_root_.")
            else (f"{ns}.{name}" if ns else name)
        )
        names.append(full)
    return names


def run_lean(root, tmpdir, filename, content, lake="lake", lean="lean"):
    probe = pathlib.Path(tmpdir) / filename
    probe.write_text(content, encoding="utf-8")
    proc = subprocess.run(
        [lake, "env", lean, "-j", "1", str(probe)],
        cwd=root,
        capture_output=True,
        text=True,
    )
    return proc.returncode, proc.stdout + proc.stderr


def check_discovery(root, tmpdir, expected, module, lake, lean):
    rc, out = run_lean(
        root, tmpdir, "AxiomDiscovery.lean", make_discovery_probe(module), lake, lean
    )
    if rc != 0:
        return [
            f"discovery probe failed (unstated axiom or elaboration error):\n{out.strip()}"
        ], {}
    found, count = {}, None
    for line in out.splitlines():
        m = re.match(r"^AXIOM_AUDIT (\S+) \[([^\]]*)\]$", line.strip())
        if m:
            raw = m.group(2).strip()
            found[m.group(1)] = (
                [a.strip() for a in raw.split(",") if a.strip()] if raw else []
            )
        m = re.match(r"^AXIOM_AUDIT_COUNT (\d+)$", line.strip())
        if m:
            count = int(m.group(1))
    errors = []
    if not found:
        errors.append("discovery probe reported no theorems (vacuous audit)")
    if count is not None and count != len(found):
        errors.append(f"discovery count {count} != parsed theorems {len(found)}")
    if set(found) != set(expected):
        errors.append(
            f"theorem set mismatch: Lean discovered {sorted(found)}, "
            f"{module}.lean declares {sorted(expected)}"
        )
    for thm, axioms in found.items():
        for ax in axioms:
            if ax not in STATED_AXIOMS:
                errors.append(f"{thm}: depends on unstated axiom {ax!r}")
    return errors, found


def check_print_probes(root, tmpdir, expected, module, lake, lean):
    errors = []
    for i, thm in enumerate(expected):
        rc, out = run_lean(
            root,
            tmpdir,
            f"Audit{i}.lean",
            f"import {module}\n#print axioms {thm}\n",
            lake,
            lean,
        )
        flat = " ".join(out.splitlines())
        if rc != 0:
            errors.append(
                f"MISSING {thm}: not found or did not elaborate: {out.strip().splitlines()[:3]}"
            )
        elif "does not depend on any axioms" in flat:
            continue
        else:
            m = re.search(r"depends on axioms: \[([^\]]*)\]", flat)
            if not m:
                errors.append(
                    f"UNPARSED {thm}: #print axioms output not understood: {flat[:200]}"
                )
                continue
            axioms = [a.strip() for a in m.group(1).split(",") if a.strip()]
            extra = [a for a in axioms if a not in STATED_AXIOMS]
            if extra:
                errors.append(f"NONSTD {thm}: depends on {extra}")
    return errors


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--source-root", default=".", help="Lake package root")
    ap.add_argument("--lake", default=os.environ.get("LAKE", "lake"))
    ap.add_argument("--lean", default=os.environ.get("LEAN", "lean"))
    ap.add_argument("--module", default="Theorems")
    ap.add_argument("--exclude", action="append", default=[])
    args = ap.parse_args()
    if not MODULE_RE.fullmatch(args.module):
        print(f"FAIL: invalid module name {args.module!r}", file=sys.stderr)
        return 1
    root = pathlib.Path(args.source_root).resolve()
    if not module_path(root, args.module).is_file():
        print(
            f"FAIL: {args.module.replace('.', '/')}.lean not found under --source-root",
            file=sys.stderr,
        )
        return 1
    expected = derive_expected_theorems(root, args.module)
    if not expected:
        print(
            f"FAIL: no theorems derived from {args.module} (vacuous audit)",
            file=sys.stderr,
        )
        return 1
    errors = scan_sources(root, args.exclude)
    with tempfile.TemporaryDirectory(prefix="axiom-audit-") as tmpdir:
        disc_errors, found = check_discovery(
            root, tmpdir, expected, args.module, args.lake, args.lean
        )
        errors += disc_errors
        if not disc_errors:
            errors += check_print_probes(
                root, tmpdir, expected, args.module, args.lake, args.lean
            )
    if errors:
        for e in errors:
            print(f"FAIL: {e}", file=sys.stderr)
        print(f"axiom check FAILED ({len(errors)} problem(s))", file=sys.stderr)
        return 1
    print(
        f"audited theorems (derived from {args.module}, discovered by Lean): {sorted(found)}"
    )
    print(
        f"axiom check PASSED: {len(found)} theorems depend only "
        f"on stated axioms {sorted(STATED_AXIOMS)}; no forbidden constructs"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
