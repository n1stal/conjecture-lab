# Cape–Zemel Conjecture 6.2: a proof via harmonic bracket matchings

**Author:** Jaime Nistal.
**AI-assisted research, proof development and formalization:** OpenAI Codex/Dot.

## Result

We prove Conjecture 6.2 of Noah Cape and Shaul Zemel, [Generating Series of Key Polynomials and Bounded Ascending Sequences of Integers](https://arxiv.org/abs/2411.08465v1), §6. In fact, for every permutation $w$, $k\le l$, quadratic content $\eta$, and labels $i<j$ with $\eta_i<\eta_j$, we prove

$$m^{k,l}_\eta(w)\le m^{k,l}_{(i\,j)\eta}(w).$$

Neither the adjacent-label nor the permutation-ascent hypothesis of the original conjecture is necessary. This is a general proof, not a bounded computation. It does not resolve the separate Conjecture 6.1.

## 1. The source coefficient

Let $\omega_k=(1^k)$. The source's $A_k(w)$ consists of increasing $k$-subsets componentwise at most the sorted initial $k$ entries of $w$. Let $N^{k,l}_\eta(w)$ be the number of presentations of content $\eta$ by a pair of columns in $A_k(w)$ and $A_l(w)$, unordered if $k=l$ (repeated columns permitted), height-distinguished otherwise.

The generating function in Theorem 3.9 has denominator $\prod_{h,a\in A_h(w)}(1-x^aT_h)$. Proposition 3.10 says the numerator equals $1-P_{w,2}+O(T^3)$, with no degree-one term. Comparing $x^\eta T_kT_l$ gives

$$m^{k,l}_\eta(w)=N^{k,l}_\eta(w)-[x^\eta]K_{\omega_k+\omega_l,w}(x). \tag{1}$$

The denominator reciprocal contributes the pair count, including repetition for equal heights. The partition-gap vector makes distinct $T$-monomials independent for coefficient extraction. This is the exact finite coefficient difference defined as the Lean source multiplicity; the key coefficient uses the source's isobaric divided-difference operator, not an assumed geometric identity. All appearing content digits are at most two. Finite $n$ suffices: extend a permutation by fixed points to accommodate the finite data.

## 2. A bracket-matching character

Put $D=\{a:\eta_a=2\}$, $S=\{a:\eta_a=1\}$, $d=|D|$, $r=k-d$. For a content admitting a presentation, $d+r=k$, $d+|S|-r=l$ and $2r\le|S|$. Otherwise both counts in (1) will be zero.

A bracket matching on the ordered singleton set $S$ is a collection of $r$ disjoint arcs $(a,b)$ with $a<b$, no crossings and no unmatched vertex strictly inside an arc. Write $L(M),R(M)$ for matched left and right endpoints. Each ballot set of $r$ closing vertices determines one such matching: scanning left to right, put openings on a stack and pair each closing with the latest unpaired opening. Conversely each matching has ballot right endpoints. The matched left endpoint set likewise determines the matching, by reversing the line and arcs.

For completeness, uniqueness follows by descending contradiction. If two matchings with the same right set differ at the smallest differing closer $b$, with openers $a<a'$, then $a'$ is inside $(a,b)$ and must be paired to some $c<b$ by noncrossing. The second matching cannot pair $c$ to $a'$, which already meets $b$, contradiction. Existence follows by removing the first closer and its predecessor (which is an adjacent opening), applying induction to the remaining ballot set, and reinserting the arc. The prefix ballot condition is preserved under this deletion.

Define $C_w(\eta)$ to count matchings satisfying

$$D\cup R(M)\in A_k(w),\qquad D\cup (S\setminus L(M))\in A_l(w). \tag{2}$$

We prove directly that this is the actual source character coefficient:

$$C_w(\eta)=[x^\eta]K_{\omega_k+\omega_l,w}(x). \tag{3}$$

No Schubert or standard-monomial theorem is assumed.

### Identity

For $w=1$, the only bounded column of size $h$ is the initial $h$-set. If an admissible matching had an arc $(a,b)$, its closer $b$ lies in the initial $k$-set, but $a<b$ is absent from the initial $l$-set, contradiction. Hence the matching is empty. Conditions (2) then identify exactly the highest content $\omega_k+\omega_l$, and there is exactly one empty matching.

### Ascending simple reflection

Let $j=i+1$, and $w'=s_iw$ with $w^{-1}(i)<w^{-1}(j)$. The source's bounded-column update is

$$A_h(w')=A_h(w)\cup s_i A_h(w).$$

The new family is invariant under $s_i$. Moreover a tested column with no $j$-only occurrence (i.e. containing $j$ implies containing $i$) is in $A_h(w')$ exactly when it was in $A_h(w)$.

Lean proves these facts from cumulative prefix cardinalities, an equivalent form of componentwise dominance: swapping consecutive labels changes only the prefix count at $i$. Before the ascent, the sorted bound contains no $j$-only occurrence. Comparing counts at $i$, immediately below $i$, and at $j$ proves the equivalence and new symmetry.

The local content pairs $00,22$ are unchanged; $10,01$ become the old $10$ count; $20,02$ become old $20$; $21,12$ become old $21$. Indeed, in the higher-content case either $i$ is doubled or $j$ is absent, so all tested columns have no $j$-only occurrence. The lower case is obtained by label interchange in the symmetric saturated bound; with at most one of $i,j$ among singletons, this interchange preserves their order and bracket matches.

For content $11$, call $(i,j)$ a local arc. If it is absent, neither column in (2) can contain $j$ without $i$. If $j$ is a closer and $i$ is not, noncrossing and the no-unmatched-interior condition force $(i,j)$. Similarly if $i$ is an opener and $j$ is not, they must form this arc. Thus nonlocal matchings' admissibility is unchanged. Erasing the local arc and its endpoints, then treating $j$ as doubled, bijects the local matchings to content $02$ matchings and preserves both tested columns and heights. The number of local matchings for $w'$ is therefore $C_{w'}(\eta^{02})=C_w(\eta^{20})$, while for $w$ it is $C_w(\eta^{02})$. Hence

$$C_{w'}(\eta^{11})=C_w(\eta^{11})+C_w(\eta^{20})-C_w(\eta^{02}). \tag{4}$$

These nine cases give exactly the coefficient rules of the isobaric divided difference

$$\pi_i f=\frac{x_if-x_js_if}{x_i-x_j}.$$

The Lean proof verifies this entire monomial table by multiplying through by $x_i-x_j$ in an arbitrary commutative ring. For example, the pair monomials $x_i^2$ and $x_j^2$ give respectively $x_i^2+x_ix_j+x_j^2$ and $-x_ix_j$ under the operator. Induction over any reduced word establishes (3). Lean also proves the inversion-length change by adjacent swaps, reduced-tail ascents, existence of a reduced word for every permutation, and word independence of the quadratic source coefficient.

## 3. A harmonic basis

For a finite set $S$, let $F_r(S)$ have rational coordinates indexed by the $r$-subsets. Define

$$(D_rf)(A)=\sum_{\substack{B\supset A\\ |B|=r}}f(B),\qquad H_r(S)=\ker D_r.$$

For $r=0$ the down map is zero and the kernel is one-dimensional. For $r>0$, $2r\le|S|$, the map has full row rank. To see this, consider its transpose on $q=r-1$ subsets. If $f$ satisfies $\sum_{a\in B}f(B\setminus\{a\})=0$ for every $(q+1)$-subset $B$, subtract the equations on $T\cup\{x\}$ and $T\cup\{y\}$ for distinct $x,y$ outside a $q$-set $T$. The difference functions $g(R)=f(R\cup\{x\})-f(R\cup\{y\})$ satisfy the same premise on $(q-1)$-subsets of the ground set with $x,y$ removed. The size bound $|S|\ge2q+1$ permits induction. Therefore $f$ is equal across all single-element exchanges, hence constant; the original equation forces that constant to be zero over $\mathbb Q$. The $q=0$ base follows from singleton equations. Thus

$$\dim H_r(S)=\binom{|S|}{r}-\binom{|S|}{r-1}. \tag{5}$$

The number of ballot $r$-subsets is (5) by reflection up to the first prefix with more closers than openings. The reflected set has $r-1$ closers. Conversely every $(r-1)$-subset has a first prefix with more openings, because $2r\le|S|$, and reflection inverts the correspondence.

For a bracket matching $M$, define the vector

$$f_M(B)=\prod_{(a,b)\in M}(\mathbf 1_{b\in B}-\mathbf 1_{a\in B}).$$

Its nonzero coordinates choose exactly one endpoint of each arc, and no unmatched label. It lies in $H_r(S)$: for every $(r-1)$-set $A$, some arc has neither endpoint in $A$, and exchanging those endpoints pairs all nonzero terms of the down sum with negatives. Its extreme support sets in componentwise order are $L(M)$ and $R(M)$, with values $(-1)^r$ and $1$, respectively.

The vectors are linearly independent, by selecting a nonzero coefficient with maximal right endpoint set (the sum of the ordered label positions strictly increases upon replacing any chosen opening by its closing partner). Other terms with smaller extrema cannot contribute there, and extrema are distinct. By (5), the ballot reflection and matching bijection, they form a basis of $H_r(S)$.

## 4. Restriction to allowed presentations

Set

$$\mathcal F_w=\{B\subseteq S:|B|=r,\ D\cup B\in A_k(w),\ D\cup(S\setminus B)\in A_l(w)\}.$$

Let $U_w$ be the coordinate space supported on $\mathcal F_w$. The short condition is downward-closed in componentwise order, while the long-complement condition is upward-closed. Therefore a matching vector lies in $U_w$ precisely when (2) holds, as its largest right and smallest left sets are the extremes of support.

Furthermore, an arbitrary vector in $H_r(S)\cap U_w$ expands solely in these admissible matching vectors. If a nonzero term violated the short bound, choose one with maximal right extremum among such terms. Its nonzero coefficient there cannot be canceled by any term with a smaller right extremum, or by an admissible term, since short admissibility is downward-closed. The analogous argument using a minimal left extremum excludes violation of the long-complement bound. Thus

$$C_w(\eta)=\dim(H_r(S)\cap U_w). \tag{6}$$

For unequal heights $N_w=\dim U_w$ because the shorter column identifies the subset uniquely.

For equal heights $|S|=2r$, complementation preserves $\mathcal F_w$. If $r>0$, it acts freely. Every matching is perfect, so $f_M(S\setminus B)=(-1)^r f_M(B)$; the harmonic space is contained in the corresponding complement eigenspace $E$. The space $U_w\cap E$ has dimension the unordered pair count: one coordinate per complementary pair determines its vector uniquely. The harmonic intersection is still (6). When $r=0$, the single empty layer is its own complement, giving the same assertion, including repeated-column presentations.

Consequently, with $W_w=U_w$ for unequal heights and $W_w=U_w\cap E$ for equal heights, (1), (3), and (6) yield

$$m^{k,l}_\eta(w)=\dim W_w-\dim(H_r(S)\cap W_w). \tag{7}$$

## 5. Relabel and compare codimensions

Let $i<j$, $\eta_i<\eta_j$ and $\sigma=(i\,j)$. Neither column of a pair with content $\eta$ can contain $i$ without $j$: that column would contribute $+1$ to the difference $\eta_i-\eta_j$, and the other column contributes at least $-1$, contradiction. Thus each column is unchanged or replaces a single $j$ by a smaller $i$, preserving its boundedness. The relabeled allowed coordinate space lies inside the new one.

Arbitrary relabeling is a linear isomorphism $F_r(S)\cong F_r(\sigma S)$ commuting with the down map and complementation. It maps harmonic kernels and complement eigenspaces isomorphically. Hence the same inclusion holds for $W_w$.

For a fixed subspace $H$, $\dim W-\dim(W\cap H)$ is the dimension of the image of $W$ in the quotient by $H$, monotone under inclusion. Apply this to (7). If the content has impossible cardinal parameters, both source counts vanish, as verified separately in Lean, and swapping preserves those parameters. This proves the stated inequality in every case.

The original Conjecture 6.2 follows by taking $j=i+1$ and the strict local multiplicity cases $(0,1),(0,2),(1,2)$. Cape and Zemel's published Theorem 6.3 then gives its positivity, support and multiplicity-estimate conclusions as mathematical corollaries. These separate corollaries are not selected Lean theorems here.

## Formalization and fidelity

The selected theorem in the standalone package is **`CapeZemel.source_conjecture62`**, with all hypotheses and the actual finite Demazure-operator coefficient explicitly defined. **`CapeZemel.sourceMultiplicity_independent`** also checks reduced-word independence; **`reducedWord_exists`** verifies every permutation has such a word. All solution modules compile strictly with no sorry and the selected results use only propext, Classical.choice and Quot.sound.

The written proof explains the elementary generating-series coefficient extraction from the source's Theorem 3.9 and Proposition 3.10; it is not a separately formalized multivariate power-series theorem. All mathematical content of the inequality, the exact isobaric monomial operator and character equality are otherwise independently mechanized. The finite formal model includes invalid-cardinality contents, handled by zero counts.

Related classical background is Reiner–Shimozono, *Straightening for Standard Monomials on Schubert Varieties*, J. Algebra 195 (1997), 130–140, Theorems 4 and 10, which suggests a geometric relation-rank interpretation. The package includes independently verified generic Plücker determinant rank lemmas, but the final theorem does not assume any external standard-monomial identity.

---

# Conjecture 6.4: counterexample to the cubic support prediction

The separate cubic support conjecture in §6 is false even when the three
heights are distinct. Thus this counterexample does not turn on conventions
for permuting equal-height columns.

Take the one-line permutation **465231**, heights **(1,4,5)**, and content
**(1,1,2,2,2,2)** (coordinates 1 through 6). In multiplicative notation the
content is x₁ x₂ x₃² x₄² x₅² x₆². The actual cubic coefficient is 1, but the
content is not in the conjectured set C₁,₄,₅(w).

## A. Failure of the support condition

The allowable 1-columns are {1}, {2}, {3}, {4}. The allowable 4-columns
are all the 4-subsets except {3,4,5,6}, because the first four values of w
sort to (2,4,5,6). All 5-subsets are allowable.

There are exactly four height-distinguished triples with the specified content,
written in increasing order of height:

| 1-column | 4-column | 5-column |
|---|---|---|
| 3 | 1456 | 23456 |
| 3 | 2456 | 13456 |
| 4 | 1356 | 23456 |
| 4 | 2356 | 13456 |

To see completeness, a singleton equal to 1 or 2 would force the forbidden
4-column 3456. A singleton equal to 3 or 4 leaves three doubled positions
and three singly occurring positions, with the 4-column necessarily
taking exactly one of the latter. It must take 1 or 2, or it is again
3456. These give the four rows shown.

The source's Proposition 2.11 says that for distinct heights k<l, a presented
pair lies in Bₖ,ₗ(w) if and only if its doubled-position count is less than k.
In every row the singleton is in the 5-column, so their summed content has
exactly one doubled position. No row can therefore attest membership of
the (1,5)-pair in B₁,₅(w). By the definition immediately before Conjecture 6.4,
the full content is outside C₁,₄,₅(w), regardless of the other two pair types.

## B. Actual cubic coefficient

Write F_w for the inverse denominator in Theorem 3.9. In total T-degree,
K_w = (1 − P₂ + P₃ + …) F_w, using the source's signs and Proposition 3.10.
Consequently the degree-three coefficient at distinct heights (p,k,l)
is the corresponding coefficient of K_w minus the number of triple
presentations plus the coefficient of P₂ F_w in that multidegree.
The last coefficient has exactly three contributions: for each choice
of a singled-out height h in {p,k,l}, sum the quadratic coefficients
at the other two heights over the allowable h-columns, subtracting
the content of that column from the target. Negative residual
coordinates contribute zero. Because the heights are distinct there
are no extra multinomial factors. The quadratic coefficient itself is
the number of pair presentations minus the corresponding key coefficient,
as in equation (1).

For independent exact character evaluation, take the reduced word of
adjacent value transpositions

    s₁ s₂ s₃ s₂ s₁ s₄ s₃ s₂ s₅ s₄ s₃ s₂.

The product acts on the identity on the rightmost factor first and
gives w=465231; its length and the inversion count both equal 12.
Apply the operators in the same order to the highest-content monomial.
On adjacent coordinates with input exponents a,b, output exponents c,d,
the integral matrix entry is zero unless a+b=c+d. If a≥b, it is 1
for b≤c≤a and zero otherwise. If a<b, it is −1 for a<c<b and zero
otherwise. This follows by expanding the difference of monomials
divided by x_i−x_{i+1}. Each exponent stays at most 3.
All 16 input exponent pairs satisfy the polynomial identity checked by
`CapeCubic.kernel_factor` in Lean.

The key coefficient for shape (1,4,5) and the target content is **1**.
The quadratic corrections grouped by singled-out height are:

| Singled height | Singled column with nonzero correction | Pair presentation count | Pair key coefficient | Correction |
|---|---|---:|---:|---:|
| 1 | 3 | 2 | 1 | 1 |
| 1 | 4 | 2 | 1 | 1 |
| 4 | none | | | 0 |
| 5 | 13456 | 2 | 1 | 1 |
| 5 | 23456 | 2 | 1 | 1 |

All other singly-out column contributions are zero. Hence the cubic
coefficient is

    1 − 4 + 2 + 0 + 2 = 1.

In particular it is nonzero, contrary to the necessary support
direction of Conjecture 6.4. The formal certificate computes the entire
finite column families, the triple count, candidate membership,
key coefficient and three correction sums directly from the definitions.
The computation is reduced within Lean's kernel using `decide`;
`native_decide`, unverified external calculations and extra axioms
are not used. The selected theorem `CapeCubic.not_source_conjecture64`
negates the universal necessary support statement, already
restricted to strictly increasing positive heights. The two additional
selected theorems certify the witness coefficient and nonmembership.

The full source conjecture is thereby refuted, not merely a numerical
strengthening. This is independent of our proof of Conjecture 6.2, and
does not settle Conjecture 6.1 or a modified cubic support characterization.
