# Factorial-scale lower bound for chromatic evaluation spectra

## Result and source

For a finite simple graph G let P_G(X) be its chromatic polynomial and
S_n(q)={P_G(q): |V(G)|=n}. Rafael Miyazaki, Cosmin Pohoata and Michael
Zheng, Chromatic Polynomial Evaluation Spectra, arXiv:2512.19600v1
(22 December 2025), Section 6, Conjecture 6.1, ask whether |S_n(−1)|
grows superexponentially. They prove exponential lower bounds (even
on planar graphs), and point out the factorial upper bound n! at −1.

We prove the stronger order of growth lower bound at every fixed
negative integer −d. For each positive d, all sufficiently large n satisfy

    n^n ≤ |S_n(−d)|^240.

Thus |S_n(−d)| ≥ n^(n/240)=exp((n log n)/240), and every fixed exponential
A^n is eventually a lower bound. This answers the original conjecture
affirmatively and gives the same factorial order of growth (up to a
positive constant in the exponent) at −1.

## 1. Shared-core construction

Let G consist of a common clique K_k, t disjoint vertex pairs, and
w isolated vertices. Each pair is joined by its own edge. For pair
i choose two arbitrary subsets A_i,B_i of the clique, and make the
two vertices of that pair adjacent precisely to the corresponding
chosen core neighbors, in addition to their pair edge. No edges
connect different pairs. The total number of vertices is k+2t+w.

For a proper q-coloring of the core, the k distinct core colors
form an injective assignment. The number of extensions to one pair,
where a=|A_i|, b=|B_i|, u=|A_i∪B_i|, is exactly

    (q−a)(q−b)−(q−u).

Indeed, first choose the two endpoint colors independently avoiding
the respective forbidden images, then exclude equal choices; such
equal choices avoid the union of the forbidden images, giving q−u.
Every different pair and every isolate can be colored independently.

Therefore the actual chromatic polynomial is

    P_G(X) = (X)_k · X^w · ∏_i [(X−|A_i|)(X−|B_i|)−(X−|A_i∪B_i|)],

where (X)_k=X(X−1)…(X−k+1). This is established by counting the actual
proper colorings for every natural palette size. If q<k there is no
core injection, and the polynomial vanishes too. Polynomial uniqueness
follows since the natural palettes are an infinite set.

At X=−d for d≥1, each pair contributes a positive integer factor

    (d+a)(d+b)+(d+u).

The common factor (−d)_k (−d)^w is nonzero. Distinct products of pair
factors thus give distinct evaluations; the common factor never affects
injectivity.

## 2. Large pool of achievable prime factors

Take an integer r≥d+2 and put k=r². Fix a=r. For every b≥r and
0≤j≤r with b+j≤k, one can choose core subsets A,B with

    |A|=r, |B|=b, |A∪B|=b+j:

take A to be the first r core vertices, let B contain its first r−j
vertices and b−r+j vertices outside A. The union then has the desired
size and fits in the common clique. The resulting pair factor is

    (r+d+1)(b+d)+j.

Write m=r+d+1 and h=m(r+d). Consider all primes p at most r³, except
those below h and those with remainder p mod m greater than r.
Every remaining prime is an achievable pair factor: take b=floor(p/m)−d
and j=p mod m. The lower bound p≥h gives b≥r; also

    (r+2)(r²−r)=r³+r(r−2) ≥ r³,

so m(r²−r)≥r³ and floor(p/m)≤r²−r. Therefore b+j≤r², as required.
The Euclidean division identity proves the factor is exactly p.

The number of discarded low integers is at most h≤4r², since
r≥d+2 gives both m and r+d at most 2r. Among the remaining possible
remainders, the omitted ones r+1,…,r+d give exactly d residues.
There are at most r²+1 quotient values (in fact fewer), so at most
d(r²+1)≤(d+1)r² discarded residue integers. Thus the set of good
primes has cardinality M(r,d) satisfying

    M(r,d) ≥ π(r³)−(d+5)r²,

where π(x) counts primes at most x. This elementary cardinality bound
does not require distribution of primes in arithmetic progressions.

## 3. Elementary prime supply

For any positive integer v, the central binomial coefficient C(2v,v)
is at least 2^v. One way to see this is the recurrence
(v+1)C(2v+2,v+1)=2(2v+1)C(2v,v). The exponent of each prime p in
C(2v,v) is at most floor(log_p(2v)); thus each corresponding prime
power is at most 2v, and all prime divisors are at most 2v. Factoring
the coefficient gives

    2^v ≤ C(2v,v) ≤ (2v)^{π(2v)}.

The prime-power inequality is the ordinary binomial-coefficient
factorization estimate, proved in Mathlib and used in its exact
natural-number form. No prime number theorem or asymptotic
prime-count assumption is needed.

Choose s≥max(8,d+5) and r=4^s=2^(2s), so r³=2^(6s) is even.
Taking v=r³/2 yields

    r³/2 ≤ 6s π(r³).

For s≥8 we have 2^s≥24s by elementary induction, and 2^s≥s≥d+5.
Consequently

    12s(2^s+d+5) ≤ 24s·2^s ≤ (2^s)^2=r.

Multiplying by r² and dividing the resulting inequality by 12s
gives π(r³) ≥ r²(2^s+d+5). Hence

    M(r,d) ≥ r²·2^s.

## 4. Products distinguish exponentially many choices per pair

At this scale set k=r²=16^s and t=k. Choose an injection from
[1,k]×[1,2^s] into the M(r,d) good primes. For every function
f:[1,k]→[1,2^s], use the prime indexed by (i,f(i)) as the factor
of pair i, realizing it by the two core subsets in Section 2.

These products, one prime per pair, distinguish the entire function f.
Indeed, equality of two products forces every chosen prime of the
first to divide a prime of the second, and therefore equal it.
Injectivity of the index-to-prime map forces the pair index and
its associated choice to agree. The fixed common nonzero factor
cancels in the evaluation. Thus all (2^s)^k functions give distinct
values in S_{3k+w}(−d), for every w≥0.

The formal proof uses a literal injection into the finite type
of distinct real evaluations, not a count of merely distinct graphs.

## 5. All sufficiently large orders, quantitative bound

For an arbitrary n≥3·16^S where S=max(8,d+5), choose s≥S such that

    3·16^s ≤ n < 3·16^(s+1)=48·16^s.

Set k=16^s and w=n−3k. The construction above produces actual
n-vertex graphs, with remaining vertices isolated. If C=|S_n(−d)|,
we have C≥(2^s)^k and n<48k. Since s≥8, 48≤2^s and k=(2^s)^4, so

    n ≤ (2^s)^5,
    n^k ≤ ((2^s)^k)^5 ≤ C^5,
    n^n ≤ n^(48k) ≤ C^240.

This is exactly the selected natural-number quantitative inequality.
For any fixed natural base A, choose S also large enough that
A^48≤2^s for all s≥S; then A^n ≤ (2^s)^k ≤ C. The formal proof
also establishes this literal superexponential formulation separately.

## 6. Exact formal model

The Lean development defines the spectrum as a subtype of the real
numbers x for which there is an actual Mathlib SimpleGraph on Fin n
and a real polynomial P whose evaluation at every natural q equals
the cardinality of its proper colorings, with P(−d)=x. This is exactly
the ordinary chromatic-evaluation model: uniqueness is proved from
the finite root set of a nonzero polynomial, and existence is proved
for every constructed graph by the color-count bijections above.
For graphs in general the classical existence of the chromatic
polynomial ensures equivalence to the source notation; the
lower bound uses explicit verified polynomials only, so it does
not depend on a general existence theorem. The spectrum subtype
is proved finite by injection into the finite set of actual graphs
after choosing one graph with each value. All graphs on the
construction's explicit sum type are transported to Fin n using
actual graph maps and color-count-preserving equivalences.

There are no unproved number-theory, graph-polynomial, graph-order,
or asymptotic assumptions in the selected statements. They use only
the standard Lean axioms propext, Classical.choice and Quot.sound.
