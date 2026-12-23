# Lean blueprint

The blueprint follows the revised manuscript in [`manuscript/`](../manuscript),
*Generalized Euler characteristic in power-bounded T-convex valued fields*. Each node gives the
manuscript number, a short restatement, the Lean declarations that formalize it and the
statements its proof uses. Amber nodes are results from the literature that the Lean theorems
take as hypotheses. A sentence beginning "Lean:" marks a node whose Lean statement differs from
the manuscript.

## Build

Install Python, Graphviz with its development headers and, for the PDF, a LaTeX distribution with
`latexmk`. From the repository root:

```sh
python3 scripts/check_blueprint.py
python -m pip install -r blueprint/requirements.txt
(cd blueprint/src && plastex -c plastex.cfg web.tex)
(cd blueprint/src && latexmk -output-directory=../print print.tex)
```

The Lake packages live in subfolders, so the renderers that `leanblueprint web` and
`leanblueprint pdf` wrap are called directly.

Open `blueprint/web/index.html` and select **Open the dependency graph**. The PDF is
`blueprint/print/print.pdf`.

`src/content.tex` holds the nodes. `src/source-links.tsv` gives the source line of every linked
declaration at the commit in `src/source-pin.txt`; `src/shared-links.tsv` does the same for the
declarations owned by hilbert-mathlib. `scripts/check_blueprint.py` checks that every
label is defined once, every `\uses` target exists, the graph has no cycle, every declaration
exists in the Lean sources and the links point at the declaration lines. After a change to the
Lean sources, commit it and run `python3 scripts/check_blueprint.py --write --pin <commit>`.

## Attribution

The scaffolding (`src/dependency_graph.py`, `src/source_links.py`, the web and print layout) is
adapted from the MIT-licensed blueprints of
[special-transformations](https://github.com/daviddhilbert/special-transformations) and
[ACVF-QE](https://github.com/daviddhilbert/ACVF-QE). The renderer is Patrick Massot's
`leanblueprint` 0.0.20.
