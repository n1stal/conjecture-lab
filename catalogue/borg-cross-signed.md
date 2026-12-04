# Borg’s cross-intersection and strict signed-system conjectures

**Jaime Nistal · AI research and formalization: OpenAI Codex**

**Scope.** The exact three 2012 cross-intersecting hereditary-family conjectures 3.1, 3.2 and 3.5, including sharp product and all-parameter sum bounds and attaining families; and Borg’s full 2007 strict signed-system Conjecture 1.4 and 2009 restatement, with the precise binary equal-incidence exception. All 14 actual finite rational Lean modules passed fresh replay byte-identically. The cross-family proof builds on EFF’s 2026 Chvátal approach, and the weak signed bound follows prior weighted Chvátal; no independent priority claim for those prior theorems. Grouped proof, not a new Chvátal resolution.

**Status:** Hosted mechanical verification passed; not registered.
A registry listing is not independent human peer review.

**Immutable source:** [`0b917375df160c3c0da7175e3c3c0bd29e562553`](https://github.com/n1stal/conjecture-lab/tree/0b917375df160c3c0da7175e3c3c0bd29e562553)

- [Lean source](https://github.com/n1stal/conjecture-lab/blob/0b917375df160c3c0da7175e3c3c0bd29e562553/PalomarPackages/BorgHereditarySigned/Solution.lean)
- [Paper (PDF)](../papers/borg-cross-signed/paper.pdf) · [LaTeX source](../papers/borg-cross-signed/paper.tex)
- [Written proof or audit](https://github.com/n1stal/conjecture-lab/blob/0b917375df160c3c0da7175e3c3c0bd29e562553/PalomarPackages/BorgHereditarySigned/PROOF-AND-PROVENANCE.md)
- [Hosted preflight](https://github.com/n1stal/conjecture-lab/actions/runs/47246481303)

## Original source and attribution
- [Borg 2012 JCTA Conjectures 3.1, 3.2, 3.5; Borg 2007 EJC R41 Conj.1.4 and 2009 JLMS Conj.6.1](https://arxiv.org/abs/1103.3858)

## Statement and platform acknowledgements
- [Peter Borg](https://doi.org/10.1016/j.jcta.2011.12.002) — Original 2012 cross-intersection conjectures. Exact original source and attribution in the accompanying manuscript.
- [Peter Borg](https://doi.org/10.37236/959) — Original 2007 strict signed systems conjecture and 2009 restatement. The 2009 restatement DOI 10.1112/jlms/jdn062.
- [Ellis–Filmus–Friedgut](https://arxiv.org/abs/2609.28404v3) — Recent Chvátal Walsh spectral proof underpinning cross-extension. Exact original source and attribution in the accompanying manuscript.
- [Chang–Liu–Liu](https://arxiv.org/abs/2609.19123) — Prior weighted Chvátal theorem, implying weak signed bound. Exact original source and attribution in the accompanying manuscript.

## Earlier verified versions
- Canonical public Lean proof and manuscript before hosted independent registry port: [proof](https://github.com/n1stal/conjecture-lab/blob/eacad12be4d1c706d22e7f1b097521750df76107/research/borg-cross-signed/PROOF-AND-PROVENANCE.md)

## Lean declarations

- `BorgRegistry.palomar_main_result`

## Cite this result

```bibtex
@misc{nistal2026borgcrosssigned,
  author = {Nistal, Jaime},
  title = {{Borg’s cross-intersection and strict signed-system conjectures}},
  year = {2026},
  url = {https://github.com/n1stal/conjecture-lab/tree/0b917375df160c3c0da7175e3c3c0bd29e562553},
  note = {Conjecture Lab, source commit 0b917375df160c3c0da7175e3c3c0bd29e562553; AI-assisted research and Lean formalization with OpenAI Codex}
}
```

[All results](../results-index.md) · [Machine-readable index](../results.json)
