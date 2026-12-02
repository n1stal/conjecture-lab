# Canonical super-standard inclusion matrices

## Source and theorem

Joshua E. Ducey, Lauren Engelthaler, Jacob Gathje, Brant Jones, Isabel Pfaff and Jenna Plute, *Integer diagonal forms for subset intersection relations*, Algebraic Combinatorics 8 (2025), issue 1, DOI [10.5802/alco.406](https://doi.org/10.5802/alco.406), [arXiv:2310.09227v2](https://arxiv.org/abs/2310.09227v2), Conjecture E.3, Definitions E.1 and E.2. The index is their §2.2 row-lattice index.

For a sorted subset A={a_1<...<a_s} of [n], call A standard when a_i>=2i, and super-standard when also a_i<n−2s+2i for every i. The matrix P_{i,j}(n) has rows the super-standard subsets of size at most i, columns the standard subsets of size exactly j, entry 1 when the row subset is contained in the column subset and 0 otherwise. Put mu_k(n)=binom(n,k)−binom(n,k−1), with binom(n,−1)=0. Conjecture E.3 says that whenever 3i,3j <= n+1 these matrices have dimensions mu_i by mu_j, full rank over Q, and index one: every integral vector in the rational row span already belongs to the integer row lattice. In particular P_{k,k} is unimodular when n>=3k−1. We prove all clauses, and show the row/cardinality threshold is sharp in the meaningful range 2k<=n.

## 1. Universal/existential selection game for Boolean words

Identify subsets of [n] with their indicator words in {0,1}^n. Let F be any family of Boolean words, and let a be a mask word. Read the coordinates from first to last. At a coordinate i where a_i=1, an adversary chooses the bit b_i; at a coordinate with a_i=0, the selector may choose b_i using the previous history. Say that a is winning if the selector can force the finished word b to lie in F.

The set of winning masks is equivalently obtained by descending coordinate downshifts: the last coordinate separates the union and intersection of the two slices of F, and then recursively repeat on the lower coordinates. This is the familiar order-shattering or lexicographic standard-monomial recursion, but we give the full integral evaluation proof next.

### Integral basis lemma

For each winning mask a define m_a(b)=1_{a subset b}. The evaluation map from coefficients indexed by winning masks to functions on F is a bijection over **every commutative ring**. This holds for arbitrary Boolean families, including empty families.

Proof by induction on n. At the last coordinate write F_0 and F_1 for the lower-dimensional slices. Let U=F_0 union F_1 and I=F_0 intersection F_1. Winning masks with last bit zero have lower mask winning for U; those with last bit one have lower mask winning for I. For an arbitrary target function f on F, the high coefficients (last bit one) are uniquely chosen by induction to interpolate the difference f(x,1)−f(x,0) on I. Write this interpolated high function as H(x). The low coefficients are uniquely chosen by induction to interpolate on U the values
- f(x,0) if x is in F_0,
- f(x,1)−H(x) otherwise (so x is in F_1).

On a duplicated point x in I these two prescriptions agree by the difference interpolation. This constructs an interpolation of f, and uniqueness follows in reverse: the high coefficients are determined by differences on I, then the low coefficients by selected representatives on U. The dimension equality also follows from the slice identity |U|+|I|=|F_0|+|F_1|. This is integral; no division or field-specific argument occurs.

## 2. Exact winning-mask characterization

Take F to be the standard k-subsets: words b with exactly k ones and at every prefix r, number of ones at most floor(r/2). For a mask a, write u_t for its number of ones in the first t coordinates, and s=u_n.

A necessary condition for winning is s<=k and 2u_t<=t (the adversary chooses all selected bits one). After any reachable prefix t with x actual ones, both all-zero and all-one future adversary assignments must permit exactly k final ones. With A=s−u_t and N=n−t, this requires
  x+A<=k<=x+N−A,
hence 2A<=N. Therefore the mask satisfies both the prefix and reverse suffix ballot conditions:
  2u_t<=t,     2(s−u_t)<=n−t       (all t).
These are exactly super-standardness: at a selected position a_i, the first says a_i>=2i and the second applied just before a_i says a_i<n−2s+2i. The same bounds for intermediate positions follow by monotonicity of counts. Together with s<=k these are the rows proposed in E.3.

We show sufficiency when n>=3k−1. At a prefix t let A=s−u_t, N=n−t. A safe actual count x is one satisfying
  x+A<=k<=x+N−A,
  2(x+u_r−u_t)<=r for every r>=t.
The numerical lower bound is L_t=max(0,k−N+A). To show there always exists a safe count, it suffices to show L_t is safe. The terminal inequalities hold by the suffix ballot and A<=k. For the prefix inequalities put B=u_r−u_t, so B<=A and B<=r−t. If L_t=0 use prefix ballot. Otherwise the desired inequality is equivalent to
  k+A+B <= n−t+floor(r/2).

- If r>=2k, then A+B<=2A<=n−t and floor(r/2)>=k.
- If r<=2k−2, then A<=k and B<=r−t; the inequality follows from n>=3k−1 and ceil(r/2)<=k−1.
- The sole possible remaining case is r=2k−1. If the inequality were false, the same bounds would force n=3k−1, A=k and B=r−t. Prefix ballot gives B<=k−1, hence t>=k. But suffix ballot 2A<=n−t gives t<=k−1, impossible.

Now implement the strategy: x=0 is safe initially (s<=k, k<=n−s, and prefix ballot). At a universal next coordinate both choices preserve safety, since the remaining adversarial count decreases by one. At an existential next coordinate choose zero if still safe: the upper bounds cannot become tighter; if zero fails it is only the lower bound on the final count, by exactly one. Choose one in that case; the new count equals L_{t+1}, which was proved safe. Induction reaches t=n and x=k, with every prefix ballot condition satisfied.

This establishes that the winning masks are exactly the super-standard subsets of size <=k when 3k<=n+1. The argument is a deterministic exact argument, not a finite computation. The proof also gives the exact interval criterion for winning without that range restriction.

## 3. Matrices and index

Apply the integral basis lemma to F=standard k-subsets, using the exact characterization above. The matrix P_{k,k} induces a bijective row evaluation map over Z (and Q), so its inverse has integer entries on both sides. It follows that its number of rows equals its number of columns. Reflection at the first violated ballot prefix counts the standard k-subsets: each bad k-subset is mapped bijectively to an arbitrary (k−1)-subset by flipping the prefix, provided 2k<=n. Thus the count is mu_k, including the empty-set k=0 case.

For i<=j, P_{i,j} is a row submatrix of the square integral basis matrix P_{j,j}. Its rows are linearly independent, and any rational combination of these rows giving integral values has integral coefficients: interpolate the values over Z on the full row basis for j, then uniqueness over Q forces the extra coefficients to vanish and the retained coefficients to be exactly those prescribed. For i>=j, the additional rows indexed by sets of size >j are zero, and the j-basis spans all column values over Z. Hence in both cases the exact source rank and saturation statements hold, with row and column dimensions mu_i and mu_j.

## 4. Sharp threshold

If 2k<=n<=3k−2, let s=n−2k+1, so 1<=s<k, and take the consecutive set A={2k−s,...,2k−1} (1-indexed). For its i-th element, a_i=2k−s−1+i, direct substitution verifies both super-standard inequalities. Consider t=2k−s−1. There are 2s remaining positions and all s marked bits remain. A winning selector must then have x=k−s from the competing all-zero/all-one suffix choices. The next s bits are all adversarial; choosing all of them one produces k ones by prefix 2k−1, a violation. Thus A is not winning. The universal game basis has cardinality mu_k, and all its masks are necessarily super-standard, so the proposed super-standard row family strictly exceeds mu_k below the threshold. This shows the dimension/square criterion in the source cannot be extended to smaller n with 2k<=n.

## Verification and related literature

The generic evaluation recursion is closely related to lexicographic standard monomials/order shattering: Anstee, Rónyai and Sali, *Shattering news*, Graphs and Combinatorics 18 (2002); Mészáros and Rónyai on standard monomials of extremal vector systems; the recent [More Shattering News](https://arxiv.org/abs/2603.18708), Theorem 2.2, explicitly relates coordinate downshifts to order shattering and studies complete levels, not this restricted ballot family; Engström, Sanyal and Stump, *Standard complexes of matroids and lattice paths*, Vietnam J. Math. 50 (2022), DOI [10.1007/s10013-021-00546-z](https://doi.org/10.1007/s10013-021-00546-z), arXiv:1911.12290. These works provide broadly applicable standard-monomial descriptions. We credit this prior machinery and do not claim novelty for general order-shattering basis recursion. The new part is the exact super-standard condition via the ballot game, and the sharp threshold, which directly answer Ducey et al.'s explicitly later conjecture. Searches on December 2, 2026 using exact title, authors, arXiv ID, E.3, and super-standard terminology found the source, its published version, related standard-complex literature and an open MathDB entry, but no prior explicit resolution or exact interval characterization. This is a priority search, not a guarantee of exhaustive literature coverage.

Lean formalization: actual words, finite subsets, standard/super-standard sorted position predicates via prefix cardinality, literal zero/one integer matrix, actual Mathlib rational Matrix.rank, integral rational-row-span saturation exactly source index one, and an integer two-sided inverse. Reflection proof reuses the self-contained checked combinatorial reflection lemma from earlier project work (with attribution in metadata). All selected declarations built with the standard axioms only, no sorry in solution.

AI-generated mathematical research and proof formalization under Jaime Nistal's project; independent mathematical and code review by separate AI agents. Human attribution is project direction, not a claim of unaided human derivation.
