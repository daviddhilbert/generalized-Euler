#!/usr/bin/env python3
"""Check the blueprint against the Lean sources.

Checks that every label is defined once, every \\uses target exists, the
dependency graph has no cycle, every \\lean declaration exists in the Lean
sources or in src/shared-links.tsv (declarations owned by hilbert-mathlib, linked at the
revision pinned in section 2/lakefile.toml), and src/source-links.tsv points at the
declaration lines.

  python3 scripts/check_blueprint.py                  # check
  python3 scripts/check_blueprint.py --write --pin REV  # regenerate the links
  python3 scripts/check_blueprint.py --rendered       # also check blueprint/web
"""
from __future__ import annotations

import argparse
import re
import subprocess
import sys
from pathlib import Path
from urllib.parse import quote

ROOT = Path(__file__).resolve().parents[1]
SRC = ROOT / "blueprint" / "src"
CONTENT = SRC / "content.tex"
LINKS = SRC / "source-links.tsv"
PIN = SRC / "source-pin.txt"
SHARED = SRC / "shared-links.tsv"  # declarations owned by hilbert-mathlib
PACKAGES = ["section 2", "section 3", "section 4", "section 5"]

DECL = re.compile(
    r"^(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|partial|unsafe|nonrec)\s+)*"
    r"(theorem|lemma|def|abbrev|structure|class|inductive|instance|opaque|axiom)\s+([^\s:({\[]+)"
)


def lean_files() -> list[Path]:
    out = subprocess.run(
        ["git", "-C", str(ROOT), "ls-files", "-z", "--", *PACKAGES],
        check=True, capture_output=True,
    ).stdout.split(b"\0")
    return [ROOT / p.decode() for p in out if p.endswith(b".lean")]


def index_declarations() -> dict[str, tuple[str, int]]:
    """Map fully qualified declaration names to (relative path, line)."""
    index: dict[str, tuple[str, int]] = {}
    for path in lean_files():
        stack: list[tuple[str, str]] = []  # (kind, name)
        structure: str | None = None
        in_comment = 0
        for n, raw in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
            line = raw
            if in_comment:
                if "-/" in line:
                    in_comment = 0
                    line = line.split("-/", 1)[1]
                else:
                    continue
            if line.lstrip().startswith("/-") and "-/" not in line:
                in_comment = 1
                continue
            s = line.strip()
            m = re.match(r"namespace\s+(\S+)", s)
            if m:
                stack.append(("namespace", m.group(1)))
                continue
            m = re.match(r"(?:@\[[^\]]*\]\s*)?(?:(?:public|noncomputable)\s+)*section(?:\s+(\S+))?\s*$", s)
            if m:
                stack.append(("section", m.group(1) or ""))
                continue
            m = re.match(r"end(?:\s+(\S+))?\s*$", s)
            if m and stack:
                stack.pop()
                continue
            m = DECL.match(s)
            if m and not raw.startswith((" ", "\t")):
                name = m.group(2)
                if name.startswith("_root_."):
                    full = name[len("_root_."):]
                else:
                    ns = ".".join(x for k, x in stack if k == "namespace")
                    full = f"{ns}.{name}" if ns else name
                index.setdefault(full, (str(path.relative_to(ROOT)), n))
                structure = full if m.group(1) in ("structure", "class") else None
                continue
            if raw and not raw.startswith((" ", "\t")):
                structure = None
            elif structure:
                f = re.match(r"  ([A-Za-z_][\w'₀-₉]*)\s*:", raw)
                if f:
                    index.setdefault(f"{structure}.{f.group(1)}", (str(path.relative_to(ROOT)), n))
    return index


def parse_content() -> list[dict]:
    text = CONTENT.read_text(encoding="utf-8")
    text = "\n".join(l.split("%", 1)[0] if not l.lstrip().startswith("\\%") else l
                     for l in text.splitlines())
    nodes = []
    env_re = re.compile(
        r"\\begin\{(theorem|definition|lemma|proposition|corollary|remark|assumption)\}"
        r"(?:\[(.*?)\])?(.*?)\\end\{\1\}(\s*\\begin\{proof\}(.*?)\\end\{proof\})?",
        re.S,
    )
    for m in env_re.finditer(text):
        body = m.group(3) + (m.group(5) or "")
        label = re.findall(r"\\label\{([^}]*)\}", m.group(3))
        leans = [x.strip() for g in re.findall(r"\\lean\{([^}]*)\}", m.group(3))
                 for x in g.split(",") if x.strip()]
        uses = [x.strip() for g in re.findall(r"\\uses\{([^}]*)\}", body)
                for x in g.split(",") if x.strip()]
        nodes.append({
            "env": m.group(1), "title": m.group(2) or "", "labels": label,
            "lean": leans, "uses": uses,
            "leanok": "\\leanok" in m.group(3),
        })
    return nodes


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--write", action="store_true")
    ap.add_argument("--pin")
    ap.add_argument("--rendered", action="store_true")
    args = ap.parse_args()
    errors: list[str] = []

    nodes = parse_content()
    labels: dict[str, dict] = {}
    for node in nodes:
        if len(node["labels"]) != 1:
            errors.append(f"node {node['title']!r} has {len(node['labels'])} labels")
            continue
        lab = node["labels"][0]
        if lab in labels:
            errors.append(f"duplicate label {lab}")
        labels[lab] = node
    for lab, node in labels.items():
        for u in node["uses"]:
            if u not in labels:
                errors.append(f"{lab}: \\uses unknown label {u}")
        if node["env"] == "assumption" and node["lean"]:
            errors.append(f"{lab}: literature inputs carry no \\lean declaration")
        if node["lean"] and not node["leanok"]:
            errors.append(f"{lab}: has \\lean but no \\leanok")
    # cycle check
    state: dict[str, int] = {}

    def visit(lab: str, path: list[str]) -> None:
        if state.get(lab) == 2:
            return
        if state.get(lab) == 1:
            errors.append("cycle: " + " -> ".join(path + [lab]))
            return
        state[lab] = 1
        for u in labels[lab]["uses"]:
            if u in labels:
                visit(u, path + [lab])
        state[lab] = 2

    for lab in labels:
        visit(lab, [])

    index = index_declarations()
    names = sorted({n for node in nodes for n in node["lean"]})
    shared = dict(row.split("\t") for row in SHARED.read_text(encoding="utf-8").splitlines())
    lakefile = (ROOT / "section 2" / "lakefile.toml").read_text(encoding="utf-8")
    rev = re.search(r'hilbert-mathlib\.git"\s*rev = "([0-9a-f]{40})"', lakefile).group(1)
    for n, url in sorted(shared.items()):
        if n not in names:
            errors.append(f"shared link for unused declaration {n}")
        if n in index:
            errors.append(f"{n} is declared here and in shared-links.tsv")
        if f"/hilbert-mathlib/blob/{rev}/" not in url:
            errors.append(f"shared link for {n} is not at the pinned revision {rev}")
    missing = [n for n in names if n not in index and n not in shared]
    errors += [f"declaration not found in the Lean sources: {n}" for n in missing]

    def link(name: str) -> str:
        path, line = index[name]
        return f"{quote(path)}#L{line}"

    if args.write:
        if not args.pin:
            ap.error("--write needs --pin")
        LINKS.write_text("".join(f"{n}\t{link(n)}\n" for n in names if n in index),
                         encoding="utf-8")
        PIN.write_text(args.pin + "\n", encoding="utf-8")
    else:
        recorded = {}
        if LINKS.exists():
            for row in LINKS.read_text(encoding="utf-8").splitlines():
                n, p = row.split("\t")
                recorded[n] = p
        for n in names:
            if n in index and recorded.get(n) != link(n):
                errors.append(f"source link out of date for {n}: {recorded.get(n)} != {link(n)}")
        extra = set(recorded) - set(names)
        errors += [f"source link for unused declaration {n}" for n in sorted(extra)]
        if not PIN.exists():
            errors.append("missing src/source-pin.txt")

    if args.rendered:
        for f in ("index.html", "dependency-graph.svg"):
            if not (ROOT / "blueprint" / "web" / f).is_file():
                errors.append(f"blueprint/web/{f} was not rendered")

    lit = sum(1 for n in nodes if n["env"] == "assumption")
    print(f"{len(nodes)} nodes ({lit} literature inputs), {len(names)} Lean declarations")
    for e in errors:
        print("error:", e, file=sys.stderr)
    return 1 if errors else 0


if __name__ == "__main__":
    sys.exit(main())
