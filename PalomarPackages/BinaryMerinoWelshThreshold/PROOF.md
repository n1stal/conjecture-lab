# The sharp binary Merino–Welsh axis threshold

## Statement and provenance

The published paper Beke, Csáji, Csikvári and Pituk, *The Merino–Welsh conjecture is false for matroids*, Advances in Mathematics **446** (2024), 109674, DOI [10.1016/j.aim.2024.109674](https://doi.org/10.1016/j.aim.2024.109674), asks at the end of §4 (printed p.9, [open copy](https://real.mtak.hu/193338/1/1-s2.0-S0001870824001890-main.pdf#page=9)) for the smallest axis parameter yielding the multiplicative inequality in each matroid class, explicitly including binary matroids. The final questions in the published version are not all present in the older arXiv version.

Write \(c_*\) for the largest real root of \(c^3=9(c-1)\), approximately 2.2266816. Liu ([Zenodo 22911905](https://doi.org/10.5281/zenodo.22911905)) and Chen–Xie ([arXiv:2610.06589v2](https://arxiv.org/abs/2610.06589v2), see §3) establish the general-matroid sharp upper threshold: for every loopless coloopless matroid the multiplicative inequality holds at \(c_*\). That previously established upper theorem is not a new claim or an assumption of our Lean theorem.

**New lower theorem.** For every real \(y\ge2\) with \(y^3<9(y-1)\), there exists a finite binary loopless coloopless matroid \(M\) such that

\[
T_M(x,0)T_M(0,x)<T_M(1,1)^2\qquad(0\le x\le y).
\]

In particular every nonnegative parameter strictly below \(c_*\) fails on some binary matroid, so the binary threshold is exactly \(c_*\), by the cited universal upper theorem. The stronger uniform interval statement uses one matroid for all \(x\le y\). This is a whole-parameter theorem, not a numerical search or a bound on one fixed rank. Binary failure at \(x=2\) is already established in the [ProbXiv solution](https://probxiv.com/problems/the-merino-welsh-conjecture-is-false-for-matroids-2), which uses random binary matroids and parallel doubling. We credit that precedent; the new step is controlling both axes up to the general sharp constant. No previous exact binary threshold was found in our prior-art search.

## Proof

Let \(m\) be a positive integer, \(n=3m,r=2m\), and take independent uniformly distributed columns \(v_1,\ldots,v_n\) in \(\mathbb F_2^r\), including zero. For each subset \(S\subseteq[n]\) let \(\rho(S)\) denote its vector-space rank and let \(b\) count all \(r\)-subsets of rank \(r\). All expectations below are ordinary arithmetic averages over the finite set of matrices.

### 1. Many bases and bounded rank deficits

A square random \(r\times r\) binary matrix is nonsingular with probability

\[
\prod_{i=0}^{r-1}(1-2^{i-r})\ge \frac14.
\]

Indeed, separate the final factor \(1/2\); the remaining product is at least one minus the sum of its subtracted terms, which is at least \(1/2\). Consequently \(\mathbf E b\ge \binom{n}{r}/4\).

For any fixed \(S\) of size \(s\), set \(d=\min(r,s)-\rho(S)\). Transposing its random matrix if necessary, view it as a linear map from the shorter-dimensional space to the longer-dimensional one. Each nonzero vector of the domain vanishes with probability \(2^{-\max(r,s)}\), by uniformity of each row. The kernel has size \(2^d\), hence

\[
\mathbf E 2^d=1+(2^{\min(r,s)}-1)2^{-\max(r,s)}\le 2.
\]

This bound avoids any asymptotic rank-tail approximation. It holds for every subset, including the empty set.

### 2. Parallel doubling and the Tutte sums

Replace each original column by two identical copies. This gives an actual binary vector matroid \(M\) on \([n]\times\{0,1\}\). Assume initially the columns span the whole ambient space. The rank of a subset of copies is the rank of its projection \(S\) to \([n]\). Gathering subsets of copies by that projection, their multiplicity-generating function is \((2z+z^2)^{|S|}\): for each used original element, choose either singleton copy or both. From the usual rank-subset expansion of the Tutte polynomial, substituting \(z=-1\) gives

\[
T_M(x,0)=\sum_{S\subseteq[n]}(x-1)^{r-\rho(S)}(-1)^{|S|-\rho(S)}.
\]

For \(x\ge2\), define the nonnegative bounds

\[
L_x=\sum_S (x-1)^{r-\rho(S)},\qquad
R_x=\sum_S\frac{(x^2-1)^{|S|}}{(x-1)^{\rho(S)}} .
\]

Then \(|T_M(x,0)|\le L_x\) and \(|T_M(0,x)|\le R_x\). The latter follows by taking absolute values in the rank-subset expansion and substituting \(z=x-1\) in the multiplicity-generating function. Every original full-rank \(r\)-subset yields \(2^r\) distinct bases by picking one copy at each element; hence \(T_M(1,1)\ge 2^r b\).

### 3. Expected axis bounds at the sharp scale

Put \(t=x-1\) and \(g(x)=x^3/(x-1)\). For \(2\le x\le3\), \(1\le t\le2\), so \(\mathbf E t^d\le\mathbf E2^d\le2\). For fixed \(S\) this bounds the left summand by \(2t^{r-\min(r,s)}\) in expectation, and the right one by \(2(x^2-1)^s/t^{\min(r,s)}\).

Splitting by \(s\le r\) and \(s\ge r\), then extending each partial nonnegative sum to all subsets, yields

\[
\begin{aligned}
\mathbf E L_x&\le2[t^r(1+1/t)^n+2^n]
=2[g(x)^m+8^m]\
&\le4g(x)^m,\\
\mathbf E R_x&\le2[(x^2)^n/t^r+(x+2)^n]
=2[g(x)^{2m}+(x+2)^{3m}]\\
&\le4g(x)^{2m}.
\end{aligned}
\]

Here \(g(x)\ge8\) for \(x\ge2\), and \((x+2)^3\le g(x)^2\). The latter is equivalent to nonnegativity of
\(x^6-(x+2)^3(x-1)^2\), whose expansion in \(u=x-2\) is
\(u^6+11u^5+46u^4+87u^3+68u^2+16u\).

### 4. A single good matrix

Set \(N=\binom{n}{r}\), \(G=g(x)^m\). Consider the score
\[
\frac bN-\frac{L_x}{64G}-\frac{R_x}{64G^2}.
\]
Its finite average is at least \(1/4-1/16-1/16=1/8\). Some matrix therefore achieves score at least \(1/8\). Since all three numerators are nonnegative and \(b\le N\), it has
\[
b\ge N/8,\qquad L_x\le64G,\qquad R_x\le64G^2.
\]
Replace every zero column with any fixed nonzero column. This only increases ranks of subsets and cannot decrease \(b\); since \(t\ge1\), it cannot increase either axis bound. Full rank follows from \(b>0\). All columns are now nonzero, so the doubled matroid is loopless; every element lies in a two-element parallel circuit, so it is coloopless.

### 5. Exponential separation and all smaller parameters

The maximum term of the binomial expansion \(3^{3m}=\sum_k\binom{3m}{k}2^k\) is attained at \(k=2m\), as seen by the ratio of adjacent terms. Thus
\[
2^{2m}\binom{3m}{2m}\ge \frac{27^m}{3m+1}.
\]
It follows that the squared base lower bound is at least \(729^m/[64(3m+1)^2]\), whereas the product of axis upper bounds is at most \(4096g(x)^{3m}\). If \(g(x)<9\), then \((9/g(x))^{3m}\) eventually exceeds \(262144(3m+1)^2\); this gives the desired strict inequality for sufficiently large positive \(m\). The Lean proof checks this elementary exponential-vs-polynomial fact.

For uniformity, choose a target \(y\in[2,c_*)\) and the good matrix at \(y\). For all \(x\in[2,y]\), \(L_x\le L_y\) termwise; also
\[
R_x=\sum_S (x+1)^{|S|}(x-1)^{|S|-\rho(S)}\le R_y
\]
termwise. For \(0\le x\le2\), \(|x-1|\le1\); the gathered left expansion gives \(|T_M(x,0)|\le2^n\), and the ungrouped right expansion gives \(|T_M(0,x)|\le2^{2n}\). Both are below the same bounds at \(y\), since \(g(y)\ge8\). Therefore the one doubled matroid defeats the multiplicative inequality throughout \([0,y]\). QED.

## Formalization

`BinaryMW.binary_merino_welsh_sharp_lower` in `Solution.lean` is the exact new theorem. `MWModel.lean` uses the actual Mathlib `Matroid`, full-ground binary independence representation and literal rank-subset Tutte sum over all subsets. `VectorModel.lean` and `VectorMatroid.lean` provide general actual vector matroid construction. `VectorRank.lean` proves actual rank and no loops/coloops. `SupportFiber.lean`, `Axes.lean`, `DoubleBases.lean` implement the parallel doubling identities. `RandomKernel.lean`, `RestrictAverage.lean`, `BasisAverage.lean`, `AxisAverage.lean` prove the finite averages rigorously. `Score.lean`, `Sanitize.lean`, `FinalCore.lean`, `MonotoneAxis.lean`, and `ScalarGrowth.lean` close the selection, interval and strict exponential separation. Only standard Lean axioms are used. The earlier universal upper theorem is cited in mathematical prose, not imported as an axiom or claimed machine-checked.
