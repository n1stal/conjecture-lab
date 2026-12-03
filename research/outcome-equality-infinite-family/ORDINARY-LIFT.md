# Companion: ordinary-probability Bell facets in every alphabet size at least four

Date: 2026-12-03. Scope: strengthening of the projected equality-facet construction in PROOF.md (SHA bc6fbdeab2a4d3adc33b932527095be89b59bbb00bfd51a83353e1f4aaead264). This is a private exact mathematical proof; independent audit and general Lean replay are pending. It is not another claimed resolution or first ordinary tight pseudo-telepathy result.

Let \(W=W_t\), \(k=t+4\), and \(W^+=W_{t+1}\) denote consecutive signed matrices defined in PROOF.md. There are \(m=n=k+6\) old inputs on each party, \(k\) old outputs. The new inputs are indexed by \(*\); the new output palette has \(k+1\ge5\) letters. The old-old block is unchanged. The new scores consist of a positive diagonal test on \((*,*)\) and negative tests from each monitored input to the opposite new input. Define the full ordinary Bell functional
\[
S_W(a,b)=\sum_{xy}w_{xy}\mathbf1[a_x=b_y]
\]
on each deterministic behavior. Its local bound is \(k+1\), and the new bound is \(k+2\). The physical quantum and nonsignalling upper scores at the two stages are \(k+2\) and \(k+3\), respectively, already established in PROOF.md. All tight behaviors and isolation witnesses referred to below are exactly the deterministic words constructed in that proof.

## Theorem
For every \(k\ge4\), the level-\(k+1\) local face of \(S_{W_{k-4}}\) is a facet of the **ordinary full-probability** local Bell polytope as well as the equality projection. The ordinary local affine dimension is
\[
  d_k=\big(1+(k+6)(k-1)\big)^2-1,
\]
and the exposed face has affine dimension \(d_k-1\).

The local state-space dimension of the explicit quantum strategy remains four, independent of \(k\); the extra output effects may be zero or deterministic identity effects. We do not claim that \(k\) output effects are all nonzero, that this local dimension is minimal, or that this is a novel quantum graph-coloring construction.

## Proof
The pinned base \((m,n,k)=(10,10,4)\) has ordinary local dimension 960 and exposed-face dimension 959 (Theorem BellOrdinary.full_probability_facet in the sealed ordinary base proof). We prove an inductive lift.

Take any full linear joint-event functional \(F\) on the larger scenario, with coefficient table \(f_{xy}(u,v)\in\mathbb R\), including the two new settings. Thus on a deterministic word
\[
 F(a,b)=\sum_{x,y} f_{xy}(a_x,b_y).
\]
Suppose \(F=C\) on every new tight word. We prove that there is a real \(\lambda\) for which \(F-\lambda S_{W^+}\) is constant on **all** new deterministic words. This normal criterion is equivalent to codimension one in the ordinary local affine hull.

### 1. All old mixed contrasts are proportional to the equality contrasts

Choose any letter \(c\) in the new palette. Set both new outputs to \(c\), and restrict every old output to the other \(k\) letters. This is the reserved-letter lift. Every old tight word lifts to a new tight word. Restricted to the old settings, \(F_c\) is an ordinary old score functional: terms with one new index depend on at most one old output, hence can be absorbed into old joint-event coefficients by selecting any opposite-side old setting; the constant \((*,*)\) term can be absorbed too. By the induction hypothesis there is a scalar \(\lambda_c\), such that
\[
 F_c(a,b)=\lambda_c S_W(a,b)+C_c
\]
for **every** old deterministic word avoiding \(c\), not merely the old tight words.

Vary a single old Alice output \(a_x\) between \(u,u'\) and a single old Bob output \(b_y\) between \(v,v'\); keep every other setting fixed in the palette avoiding \(c\). In the mixed four-term alternating sum all other coefficients and one-party terms cancel. Hence for any four letters avoiding \(c\),
\[
 f_{xy}(u,v)+f_{xy}(u',v')-f_{xy}(u,v')-f_{xy}(u',v)
 =\lambda_c w_{xy}(\delta_{uv}+\delta_{u'v'}-\delta_{uv'}-\delta_{u'v}).
\]
For two excluded letters \(c,d\), choose distinct \(u,u'\not\in\{c,d\}\), and use \(v=u,v'=u'\). Choose an old cell with \(w_{xy}\ne0\) (there are positive tests). The contrast is \(2w_{xy}\ne0\); thus \(\lambda_c=\lambda_d\). Write the common scalar as \(\lambda\).

Every four letters in the new palette avoid at least one letter, since its size is at least five. Consequently the relation holds for arbitrary choices of the four letters. Subtract \(\lambda S_{W^+}\) from \(F\). This new residual functional \(G\) is still constant on all new tight words (call the new constant \(C_0\)). Its old-old coefficient matrices all have vanishing mixed contrasts.

### 2. Absorb old-old one-party terms and reduce to equality on the new crosses

Fix arbitrary reference letters \(u_0,v_0\). Each old-old residual matrix is additively separable, since
\[
 g_{xy}(u,v)=g_{xy}(u,v_0)+g_{xy}(u_0,v)-g_{xy}(u_0,v_0).
\]
Sum over the old settings and absorb the resulting old one-party terms into the new cross coefficient matrices. The residual may therefore be written on every deterministic word as
\[
 G(a,b)=D(p,q)+\sum_x A_x(a_x,q)+\sum_y B_y(p,b_y),
\]
where \(p=a_*,q=b_*\), and the sums are only over old settings.

By the same old-facet relation from step 1, for every reserved letter \(c\) the residual is constant when \(p=q=c\) and arbitrary old outputs avoid \(c\). It equals \(C_0\) because at least one such word is tight. Vary just one old Alice or Bob output across the palette excluding \(c\). This shows \(A_x(u,c)\) is independent of \(u\ne c\), and \(B_y(c,v)\) independent of \(v\ne c\). For each \(c\) absorb these off-diagonal constants, summed over \(x\) and \(y\), into \(D\). Renaming the latter \(D'\) we obtain
\[
 G(a,b)=D'(p,q)+\sum_x\alpha_x(q)\delta_{a_x,q}
                  +\sum_y\beta_y(p)\delta_{b_y,p}.
\]
The reserved words imply \(D'(c,c)=C_0\) for every letter \(c\).

### 3. Use the existing exact tight isolation witnesses, at arbitrary labels

The proof of projected facetness provides:
* For every unmonitored old Alice setting \(x\), a tight word with \(p=q=c\), \(a_x=c\), all other old outputs avoiding \(c\); likewise for an unmonitored old Bob setting \(y\). Only the old consistency test at this copied vertex fails. Apply a global output permutation to make \(c\) any desired letter. Substitution gives \(\alpha_x(c)=0\) and \(\beta_y(c)=0\) for all unmonitored settings.
* For every monitored old setting, a tight word with \(p=q=c\), exactly its underlying vertex (one or two old settings) assigned \(c\), and all others avoiding \(c\). Only the monitored negative cross fails. The other copy, if present, is unmonitored; its coefficient already vanishes. Thus every remaining \(\alpha_x(c)\) and \(\beta_y(c)\) vanishes, for all \(c\).

We are left with \(G(a,b)=D'(p,q)\). The projected proof also supplies a tight word with \(p\ne q\), and all tests save the new positive diagonal pass. Global output permutations act transitively on ordered pairs of distinct letters. Therefore \(D'(p,q)=C_0\) for every \(p\ne q\), as well as for \(p=q\).

It follows that \(F-\lambda S_{W^+}=C_0\) on every deterministic word, the desired normal criterion. The equality projection's all-zero and isolated-unit-cell deterministic patterns prove \(S_{W^+}\) nonconstant, because some entry of \(W^+\) is nonzero. Thus the tight affine hull is exactly codimension one.

### 4. The dimension formula

For completeness the ordinary local affine hull has dimension \((1+m(k-1))(1+n(k-1))-1\), not \(mnk^2-1\). Use normalization, all Alice and Bob one-party probabilities for the first \(k-1\) letters, and all pair probabilities for those letters as coordinates. Every omitted event probability can be recovered using normalization and the marginals, so the local affine dimension is at most the asserted number. The deterministic word with every output at the omitted letter gives origin for all nonconstant coordinates. Words assigning a chosen retained letter at just one chosen setting generate all single-party unit coordinates. Words assigning retained letters at just one Alice and one Bob setting, and subtracting the two single-party unit vectors, generate every joint coordinate. This shows exact dimension. The function-space normal quotient modulo globally constant functions is therefore dual to this coordinate space. The normal criterion of steps 1-3 says its subspace annihilating all differences of tight words is one-dimensional. The tight hull consequently has dimension one less. Using \(m=n=k+6\) gives the asserted formula. This proves the induction.

## Provenance and verification scope
The base proof's ordinary geometry was independently formalized and replayed by the companion auditor, all standard Lean axioms. The general ordinary argument above is analytical, not a rank computation at several growing instances. It uses only the projected family's exact witnesses and the base ordinary facet theorem. The physical strategy remains the G14 quaternion-basis construction (credited in the pinned paper), extended by deterministic new output labels and zero effects. Gisin–Méthot–Scarani's 2007 Magic Square work already gives ordinary tight pseudo-telepathy; we claim only this specific equality-only family with simultaneous projected and ordinary facetness. The Faleiro et al. upper-clause disproof concerns the fixed-alphabet equality projection, not ordinary Bell facets. The surviving lower-violation conjecture is not addressed by this extension.

Do not label the infinite ordinary family Lean-proven until its general endpoint compiles and replays from a clean source tree.

