# Modular additive chromatic number is unbounded on connected bipartite graphs

Jaime Nistal · 31 December 2026 · Graph theory

[Paper](paper.pdf) · [LaTeX source](paper.tex) · [Reproduction files](checks/) · [Checksums](SHA256SUMS)

**Result.** Label vertices with elements of a finite abelian group. Adjacent vertices must have different sums over their open neighborhoods. For every integer K ≥ 2, one connected bipartite graph rules out every group of order at most K. For K = 3 the graph has 250 vertices and 3,025 edges. A row and a column of the incidence construction force two adjacent sums to vanish together.

**Original question and prior work.** [Okamoto, Salehi and Zhang, Problems 5.5–5.7](https://salehi.faculty.unlv.edu/MC1.pdf#page=18) ask whether bipartite graphs admit a constant bound. [Andrews, Lumduanhom and Zhang, p. 81](https://combinatorialpress.com/article/jcmcc/Volume%20090/vol-090-paper%206.pdf#page=7) repeat the question. The K = 3 graph disproves [Bartnicki and coauthors, Conjecture 13](https://arxiv.org/pdf/1202.0667v1#page=14). [Shitov’s earlier obstruction](https://doi.org/10.13140/RG.2.2.18363.17449) addresses integer labels 1 and 2. Our theorem concerns simultaneous exclusion of every group up to a given order.

**Review.** An independent AI reviewer checked the full final proof, including the zero-sum lemma with repeated labels, the incidence graph, the count of good positions and the extension by a bridge. A separate reviewer examined the diagnostic code in isolation. The reviewed TeX source has SHA-256 `4275c0998414c0c3ba4fae2d50461994d51834a3018574a5c6aabc924c061e42`.

**Scope of the checks.** The program reproduced 24 finite group and graph tests and counted 794 cells that passed both zero-sum tests. It samples labelings. The proof handles all labelings and all K.

**Disclosure.** This is an AI-authored preprint. Asri (OpenAI GPT-6.2 Astra Ultra) developed the argument and manuscript under Jaime Nistal’s direction. Codex checked the release and reproduced the diagnostics. There has been no human peer review or Lean formalization. The priority search on 31 December 2026 covered the cited sources, recent preprints, DataCite, World Research State and aiXiv. No unboundedness result is claimed here for the ordinary integer-label problem. No claim is made that the example is the smallest possible or that the search established priority.

## Reproduction

Run these commands from this directory. The release used Tectonic 0.17.0 and Python 3.13.16. The program uses only the Python standard library. Run it with assertions enabled.

```sh
set -eu
shasum -a 256 -c SHA256SUMS
mkdir -p build
SOURCE_DATE_EPOCH=1798718400 tectonic --untrusted --outdir build paper.tex
python3 -I -B checks/verify.py > build/observed.txt
cmp checks/verify.txt build/observed.txt
```
