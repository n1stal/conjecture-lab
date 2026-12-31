# Density of acyclic roots on trivially perfect graphs: an alternative proof

Jaime Nistal · 31 December 2026 · Graph theory

[PDF](paper.pdf) · [LaTeX](paper.tex) · [Release checksums](SHA256SUMS)

**Priority correction · 31 December 2026.** Zixuan He’s [10 December preprint](https://worldresearchstate.com/research/papers/WRS-P005295/v/1/paper.pdf) already answered all parts of Question 3.6, including density of real roots on the nonpositive real axis. The [earlier record](https://worldresearchstate.com/research/papers/WRS-P005295/v/1/) uses the same family of a clique joined to a disjoint union of equal cliques. We missed this prior result in our 29 December version.

**Result.** This is a second proof of Zixuan He’s acyclic-root density theorem. The complex roots are dense in the plane and the real roots are dense on the nonpositive real axis. Both conclusions hold already for connected trivially perfect graphs of diameter two.

**Version history.** This edition supersedes the [original preprint and sources](https://github.com/n1stal/conjecture-lab/tree/a39847599f7bf335bb391e15c28891f44c897aa7/papers/acyclic-root-density). This proof balances the linear and quadratic terms in the joining clique size. He balances the constant and linear terms and obtains stronger approximation estimates.

**Review.** An independent AI reviewer checked the complete revised LaTeX source and the scope of the correction. The independent reviewer checked the reduction to clique joins, the limiting argument and the comparison with He’s Theorem 1. The accompanying program checks exact forest counts and a one-edge perturbation.

The reviewed source has SHA-256 `74fa69892712ae4eb7b96bd3ca43710b37365648fb5647e62a8f0f6966024db1`.

**Disclosure.** This is an AI-authored preprint. AI systems developed the argument and drafted the manuscript under Jaime Nistal’s direction. Codex prepared the release and reran the checks. The paper has no human peer review or Lean formalization.

## Reproduction

The checker uses Node.js and the standard library. The PDF was built with Tectonic 0.17.0.

```sh
set -eu
shasum -a 256 -c SHA256SUMS
mkdir -p build
node --permission --no-addons --disallow-code-generation-from-strings acyclic-root-check.js > build/observed.json
diff -u receipt.json build/observed.json
SOURCE_DATE_EPOCH=1798718400 tectonic --untrusted --outdir build paper.tex
```
