# Independent exact mathematical and source audit — 2026-12-03

Audited immutable PROOF.md SHA256
b52dbac73ab727c980ff7199344038eb48af425684b7f1972655481459b9bede
and projectors.json SHA256
ab6a31a6b2a2cc431a3cdc1441b58534fcea183c82996f38d20efc18ef0fb5dc.
**PASS**: no mathematical gap located. This is an independent AI-assisted
proof review, not a new Lean certification or comprehensive priority audit.

## Source and exact scope

Faleiro et al. arXiv:2603.17030v2, paragraph after Eq.(8), explicitly
conjecture strict L<Q<NS=S for all nonpositivity bipartite equality
facets. Their Theorem2 also explicitly uses rectangular m_A,m_B,k,k
scenarios; their adjacent enumerated examples focus on symmetric m.
The present sharp setting-count theorem is valid as stated for rectangular
settings, k≥12, min(m_A,m_B)=k+3. The already-established square
counterexamples refute even the narrower symmetric reading of the
source. The new theorem addresses the projected equality facet,
not the ordinary local-polytope facet or strict lower-gap Gill question.
Exact sharpness relies on the separately proved two-excess upper
obstruction; that proof was independently audited earlier.

## Physical and local proof

All k positive consistency tests and oriented clique negatives force
distinct synchronized anchors. The three extra labels lie in disjoint
palettes. Their chosen tuple e makes blocker Z_e unsatisfiable. All
other blockers can choose a differing tag, and one failed comparison
at Z_e attains k−1. The ordinary signed-algebraic maximum is k, all
negative tests avoid equality. The three displayed bases are genuinely
orthonormal and mutually unbiased (after normalizing rows); the
u_p Gram matrix matches every selected v_p exactly, including signs
and rank-deficient triples. The isometry on their span extends to
O(4), so grouped rows r=p and row3 are orthogonal to every relevant
selected ray. No hidden output labels occur. The real maximally
entangled ququart state gives joint Born probabilities (v·w)^2/4,
with normalization and nonsignalling. Independent integer parsing of
projectors.json, not invocation of its generator, verified all 67
orthogonal bases and 384 exclusion constraints.

## Normal elimination

Every described test word is tight:
1. Anchor-clean label variation is possible since two designated
   extra choices can avoid the corresponding t_i,t_j. Only the
   two allowed anchor cells of Z_t change equality. This yields b_t.
   The unique failed extra--blocker cell in Z_e and the forbidden
   extra-anchor words force Γ and α_p as claimed.
2. A forbidden blocker tag j outside its tuple, with extras e=t,
   causes exactly the forbidden single anchor test. ΓW subtraction
   cancels all active negative shifts; outside anchor block residual
   has exactly constant α_p rows, b_t columns, zero lower-right.
3. Same-palette merged anchor pair: all extras use spare label j;
   changing one extra to an unaffected own-palette h is possible.
   A different extra's unmerged palette exists for blocker tags
   in both words. Only that extra's anchor-match count changes,
   eliminating α_p.
4. For any blocker t merge two of its distinct tags, leave all
   extras on spare j and other blockers on unaffected tags. The
   special blocker can use merged label i or unaffected third
   tag, giving match counts 2 or 1, eliminating b_t.
5. Every pair can be merged with unaffected blocker tags since
   each has three distinct tags. Residual opposite cells sum zero.
6. For i→j, split B_i=j or A_j=i; gained opposite cell is untested;
   respective spare i or j labels avoid the other active tests.
   This yields V(A_j,B_i)=d_i=d_j. All diagonal entries equal d.
7. For incoming j→i and outgoing i→ell, mixed split A_i=j,B_i=ell
   loses one positive diagonal and gains two *untested* opposite
   equalities. Extras can avoid all three labels with each palette
   size four; blockers use absent Alice label i. Residual change d
   forces d=0. Thus the complete normal annihilator is one-dimensional.

Independent direct integer score checks replayed 1291, 1394, 1721
representative tight words for k=12,13,16, including merge and split
operations with unpaletted labels. These supplement, not replace,
the symbolic all-k proof. Full ambient affine dimension follows
by two-colour row/column double differences isolating individual
raw equality coordinate matrices; W≠0 gives exact codimension one.
