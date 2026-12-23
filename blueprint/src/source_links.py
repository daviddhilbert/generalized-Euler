# Adapted from daviddhilbert/special-transformations (MIT); see blueprint/README.md.
"""Link Lean Blueprint declarations to their source lines at the pinned revision."""

from pathlib import Path

REPO = "https://github.com/daviddhilbert/generalized-Euler/blob/"


def ProcessOptions(options, document):
    here = Path(__file__).parent
    pin = (here / "source-pin.txt").read_text(encoding="utf-8").strip()
    links = {}
    for entry in (here / "source-links.tsv").read_text(encoding="utf-8").splitlines():
        name, path = entry.split("\t")
        links[name] = f"{REPO}{pin}/{path}"
    # Declarations owned by hilbert-mathlib, with full links at the pinned revision.
    for entry in (here / "shared-links.tsv").read_text(encoding="utf-8").splitlines():
        name, url = entry.split("\t")
        links[name] = url

    def set_source_links():
        for graph in document.userdata["dep_graph"]["graphs"].values():
            for node in graph.nodes:
                node.userdata["lean_urls"] = [
                    (name, links[name]) for name in node.userdata.get("leandecls", [])
                ]

    # Run after Lean Blueprint has prepared its default documentation links.
    document.addPostParseCallbacks(160, set_source_links)
