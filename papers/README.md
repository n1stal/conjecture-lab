# Mathematical research notes

These standalone articles present the mathematical arguments independently of the Lean source. Each article has editable LaTeX and a compiled PDF, with numbered statements, complete proofs, precise references, AI-assistance disclosures, and links to its immutable formal verification.

The PDFs are research manuscripts, not claims of human peer review. The [citable catalogue](../results-index.md) remains the authoritative list of formal verification and registry statuses. Historical proof links are preserved.

| Research note | Read | Source | Formal proof and status |
| --- | --- | --- | --- |
| An infinite family of counterexamples to Turau's amnesiac flooding conjecture | [PDF](amnesiac-flooding/paper.pdf) | [LaTeX](amnesiac-flooding/paper.tex) | [Catalogue](../catalogue/amnesiac-flooding.md) |

To rebuild an article with a standard TeX Live installation:

```sh
cd papers/amnesiac-flooding
latexmk -pdf -interaction=nonstopmode -halt-on-error paper.tex
```
