# A matching bijection proves the odd-cycle Ehrhart conjecture of Davis and Kohl

**Jaime Nistal and Codex (AI collaborator)**

## Statement and provenance

Robert Davis and Florian Kohl, *Perfectly Matchable Set Polynomials and h-star-polynomials for Stable Set Polytopes of Complements of Graphs*, Discrete Mathematics (2024), [DOI](https://doi.org/10.1016/j.disc.2024.114018), [arXiv:2207.14759](https://arxiv.org/abs/2207.14759), Conjecture 3.15 in Section 3, ask whether for every cycle C_N of length N>=4
$$
h^*(P_{\overline{C_N}};z)
=p(C_N;z)+\frac{1+(-1)^{N+1}}2 z^{(N+1)/2}.
$$
Here p counts perfectly matchable vertex sets, giving a set S weight z^{|S|/2}. The paper establishes the even case (Corollary 3.14 and Proposition 3.3); we prove the remaining odd case for every odd N>=5, not just numerical instances. The proof below also explains why the even case has no correction, independently of the earlier result. Targeted literature searches for the conjecture and its exact formula did not locate a later published proof of the odd case; the [MathDB catalog entry](https://mathdb.com/p/355513/the-cycle-complement-stable-set-polynomial-conjecture) records no solution. This is a novelty assessment, not a claim of human peer review or author endorsement.

## 1. A cyclic recurrence for lattice points

Number vertices modulo N. For N>=4 the cliques of C_N, hence the stable sets of its complement, are exactly the empty set, singletons, and cycle edges. Consequently x lies in the t-dilate of its stable set polytope iff
$$
x_i=a_{i-1}+a_i+b_i,\quad a_i,b_i\ge0,\qquad
\sum_i(a_i+b_i)\le t.
$$
The unused mass is the coefficient of the empty set; a_i weights the edge i,i+1 and b_i the singleton i. The polytope has dimension N because it contains 0 and all N standard basis vectors.

For any x>=0 there exists a nonnegative real cyclic solution d of
$$
d_i=\max(0,x_i-d_{i-1}).
\tag{1}
$$
Indeed, compose the N continuous updates from an initial seed in [0,max_i x_i]. The resulting map maps the interval into itself, so has a fixed point by the intermediate value theorem.

The minimum feasible decomposition cost is exactly sum_i d_i for every solution of (1). For the upper bound put a_i=x_{i+1}-d_{i+1} and b_i=d_i-a_i. Equation (1) implies 0<=a_i<=d_i, and substitution proves the desired decomposition.

For the lower bound, choose cyclic reverse marks m_i=max(0,1_{d_i>0}-m_{i+1}), which exist by the same fixed-point argument. They satisfy 0<=m_i<=1, m_i+m_{i+1}<=1; if d_i=0 then m_i=0, and if d_i>0 then m_i+m_{i+1}=1. In the latter case x_i=d_i+d_{i-1}. Hence
$$
\sum_i m_i x_i
=\sum_i m_i(d_i+d_{i-1})
=\sum_i(m_i+m_{i+1})d_i=\sum_i d_i.
$$
For every decomposition of x, the same left-hand sum equals
$\sum_i(m_i+m_{i+1})a_i+\sum_i m_i b_i$, which is at most its cost. Therefore lattice membership is equivalent to sum d_i<=t.

## 2. Odd cycles: integral or half-integral recurrence solutions

For any two real solutions d,e of (1), its update is 1-Lipschitz and antitone, so
$|d_i-e_i|\le |d_{i-1}-e_{i-1}|$. The cyclic inequalities force equality throughout, and antitonicity forces differences to alternate signs. If N is odd this implies d=e.

Suppose x is integral. If some d_i=0, iterating (1) shows every d_i is integral. Otherwise x_i=d_i+d_{i-1} at every i. Alternating substitution around the odd cycle gives 2d_i integral. Since adjacent values sum to an integer, either all d_i are integers or all are positive nonintegral half-integers. In the latter case write d_i=r_i+1/2 with r_i>=0 integral. Conversely every such r gives x_i=r_i+r_{i-1}+1, which is an integer input with the indicated solution. Uniqueness makes these inputs distinct. Cost is sum r_i+N/2, whose ceiling is sum r_i+(N+1)/2.

## 3. Integral solutions: a direct matching bijection

For an integral recurrence pair (d,x), mark edge i,i+1 exactly when d_{i+1}=0 and x_{i+1}>0. Equation (1) implies 1<=x_{i+1}<=d_i; in particular d_i>0 and marked edges are disjoint.

Let M be the marked edge set. Define a vector of nonnegative integer slots s on the N cycle vertices. For each marked edge i,i+1 set
$$
s_i=x_{i+1}-1,\qquad s_{i+1}=d_i-x_{i+1}.
$$
At vertices not incident to M set s_j=d_j. Then the cost is |M|+sum s_i.

Conversely given any matching M and arbitrary nonnegative integer slots s, reconstruct d by
- d_i=s_i+s_{i+1}+1 at a marked edge's starting vertex i;
- d_{i+1}=0 at that edge's ending vertex;
- d_j=s_j elsewhere.

Reconstruct x_j=s_{j-1}+1 if edge j-1 is marked. Otherwise put x_j=0 when d_j=0, and x_j=d_j+d_{j-1} when d_j>0. These assignments satisfy (1) and recover exactly M and s. They are inverse to the original encoding: the non-marked zero coordinates necessarily have x_j=0, and positive coordinates necessarily have x_j=d_j+d_{j-1}.

Thus the integral recurrence pairs of cost at most t are in bijection, matching by matching, with arbitrary N-tuples of nonnegative integers whose sum is at most t-|M|. By stars and bars their number is
$$
\sum_{M\text{ matching}}\binom{t+N-|M|}{N},
$$
with zero contribution when t<|M|.

## 4. Count and numerator

On an odd cycle the endpoint set of a matching uniquely determines it. One direct argument is to compare edge indicators of two matchings with the same endpoint set. The difference at edge i plus that at edge i-1 is zero. Alternation around an odd cycle forces every difference to be zero. The endpoint set is exactly a perfectly matchable vertex set and has size 2|M|.

By uniqueness and the integral/half-integral dichotomy, summing the two disjoint classes therefore gives for every t>=0
$$
L(t)=\sum_{S\text{ perfectly matchable}}\binom{t+N-|S|/2}{N}
+\binom{t+N-(N+1)/2}{N}.
$$
The convention for a negative available budget is zero. The generating series for a shifted binomial coefficient is z^k/(1-z)^{N+1}. It follows that
$$
\sum_{t\ge0}L(t)z^t=
\frac{p(C_N;z)+z^{(N+1)/2}}{(1-z)^{N+1}},
$$
proving the missing odd-cycle assertion.

## 5. Why the even case has no correction (written supplementary argument)

For completeness, on an even cycle the Lipschitz equality argument shows that any two distinct solutions differ by an alternating shift; equality of their update differences also forces both to satisfy x_i=d_i+d_{i-1}, including zero boundary coordinates. If a solution has every coordinate positive, a small alternating shift keeps it positive and satisfies these linear equations. Hence either the solution is unique with a zero coordinate, or the nonnegative linear solutions lie on a closed interval of alternating shifts with a zero endpoint coordinate. Following (1) from that zero gives an integral solution.

For integral x, all integral solutions in a nontrivial shift interval form a sequence of consecutive integral shifts; their common cost does not change. When counting all integral recurrence pairs, subtract one for each adjacent pair of solutions. Choose the direction decreasing the even coordinates and increasing the odd coordinates. The existence of the next solution is equivalent to linearity x_i=d_i+d_{i-1} at every coordinate and all even d_i>=1. Such d are parametrized uniquely by arbitrary nonnegative r_i after subtracting one at every even coordinate, with cost sum r_i+N/2. Thus the duplicate contribution is z^{N/2}/(1-z)^{N+1}.

The matching bijection of Section 3 is valid also for even cycles. The only duplicated endpoint set of matchings on an even cycle is the whole vertex set: distinct matching indicators with the same cover must differ by a nonzero alternating sign at every edge, hence are the two alternating perfect matchings. Thus the matching generating polynomial is p(C_N;z)+z^{N/2}; subtracting the recurrence duplicates gives exactly p(C_N;z) as the Ehrhart numerator. The paper already proves this even-cycle assertion, so it is not claimed as a new result. The Lean package proves the entire previously missing odd-cycle part.

## Formalization

The source-facing theorem is `DK.davis_kohl_conjecture_odd`. Its polytope is the literal barycentric combination of all stable-set indicator vectors; the proof checks the generator classification and equivalence with the recurrence-based membership condition. It defines the actual lattice-point cardinality and numerator in the formal power series ring over the integers, and defines the perfectly matchable set series directly by its vertex sets. This is the stated polynomial identity, with polynomials embedded in the power series ring. The proof uses arbitrary dimensions and dilation parameters, explicit inverse bijections, and the exact binomial generating-function identity from Mathlib. No numerical-only proof or unproved mathematical assumptions are used.
