# Priority and source audit

- Source: Ghent finite geometry lecture notes, printed p.207 / PDF page 215, [Problem 5.0.7](https://euclides.ugent.be/fgaf/resources2019/notes/FGaF-complete-lecture-notes.pdf#page=215). Problem 5.0.6 is the broader parameter classification and is **not** claimed solved.
- De Boeck–Van de Voorde, [arXiv:1512.04818](https://arxiv.org/abs/1512.04818), Theorems 2.1–2.2: translation KM-arcs of type 2^i and maximal-rank binary i-clubs are equivalent. The i=2 case corresponds to Limbupasiriporn's conjecture.
- De Boeck–Van de Voorde, [arXiv:2006.04961v4](https://arxiv.org/abs/2006.04961v4), Remark 1.3.4 / rank-five case: earlier computer nonexistence for q=2 and separate all-q width-five theorem; no priority claim for n=5.
- Recent [arXiv:2610.11926v1](https://arxiv.org/abs/2610.11926v1) Theorem 2.16 cites only the rank-five nonexistence. The 2026 Regular fat linear sets survey discusses known low-degree examples; it did not reveal a full binary 2-club proof.
- Independent searches December 2, 2026 covered the precise conjecture, source problems, translation KM-arcs of type 4 (distinct from elation arcs), club classification, Dickson/Moore determinants, and author names. No earlier complete resolution of n>5 was located. This is a priority assessment, not a guarantee of novelty or editorial acceptance.

The selected source theorem is strictly verified; any translation KM-arc corollary uses the cited established equivalence and is not a separate Lean theorem here.

## Stronger uniform bounds
Targeted independent searches December 2 covered arbitrary binary k-club head-weight bounds, size gaps below scattered sets, second-largest projective-line linear-set cardinality, non-scattered linear sets, finite-field directions, and r-fat polynomial instability. Closest works located:
- arXiv:2508.00502v1 Corollary 4.11 gives rank at most field-degree and constraints on head weight; §8 emphasizes that head weights below half the field degree are least understood, with rank-five two-club nonexistence as a special case. This does not establish n≤2^k+1.
- arXiv:2012.15357, r-fat linearized polynomials: instability and bounds depending on q-polynomial degree; not a dimension-only gap for every nonscattered maximal-rank binary set.
- The geometric field of linearity of linear sets (doi:10.1007/s10623-022-01011-9), classical direction-count theorem: broad size intervals depending on field of linearity; not an upper gap of n−3 below 2^n−1 for all nonscattered binary maximal-rank sets.
- 2026 Regular fat linear sets (doi:10.1007/s10623-026-01926-7), and arXiv:2610.17055: general regular fat sets and selected constructions/nonexistence; no matching all-n arbitrary weight-gap theorem found.

No earlier exact n≤2^k+1 or |L(U)|+n≤2^n+2 theorem was located in these searches. The source question explicitly resolved remains Problem5.0.7; these are additional structural strengthenings, not claims to settle the full Problem5.0.6 parameter classification.
