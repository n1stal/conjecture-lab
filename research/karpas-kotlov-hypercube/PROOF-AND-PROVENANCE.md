# Every coordinate orientation in one component of a dense cube

**Status:** complete mathematical proof, independently audited by two readers;
all six Lean modules strictly kernel checked and replayed in a fresh isolated object directory, with all six objects byte-identical. No external claim,
submission, or publication has been made.

## Original question

Ilan Karpas, "Two possible generalizations of a theorem of Kotlov about
the Hamming Cube", MathOverflow, 13 November 2017, question 285963:
https://mathoverflow.net/questions/285963/two-possible-generalizations-of-a-theorem-of-kotlov-about-the-hamming-cube

The first conjecture asks for integers 1 <= k < n: if fewer than 2^(n-k)
vertices are deleted from the n-cube, some ordinary edge-connected
component of the remaining induced graph contains a full k-dimensional
axis-parallel subcube in every one of the binomial(n,k) orientations.
The second, stronger conjecture requires connectivity of k-faces by
sharing (k-1)-faces. The proof below resolves the first, **not** the second.
For k=1 the conclusion is Kotlov's theorem, "Bulky Subgraphs of the
Hypercube", European J. Combin. 21 (2000), 503–507,
DOI 10.1006/eujc.1999.0362. The signed shift construction is the standard
Clifford/Huang signing (Hao Huang, "Induced subgraphs of hypercubes and a
proof of the Sensitivity Conjecture", Ann. Math. 190 (2019), 949–955,
arXiv:1907.00847). The generic multi-product argument below is the
proposed new part. Searches on 2026-12-04 found the original MO question,
with no posted answer, and no exact subsequent theorem matching Conj. 1;
this is a bounded search, not a guarantee of priority.

## Theorem

Let Q = {0,1}^n, S <= Q with |S| < 2^(n-k), G = Q \ S. For each
J <= [n] with |J|=k, a J-face is {x xor 1_I : I <= J}. Then there
exists an ordinary edge-connected component C of Q[G] that contains
a J-face for every such J.

Use real or rational finite-dimensional vector spaces below. We use
rational coefficients in the intended formalization.

### 1. Local scaled isometries

Coordinate i gives a signed permutation X_i on R^Q:
  (X_i w)(x) = (-1)^(sum_{j<i} x_j) w(x xor e_i).
Each X_i is symmetric and squares to I. For distinct i,j, X_i X_j =
-X_j X_i, since in either composition precisely one sign has been
changed by the other coordinate flip. Thus for any v in R^n,
  H(v) = sum_i v_i X_i,    H(v)^* H(v) = (sum_i v_i^2) I.
Also H(v) has support only along actual cube edges.

For a finite subset B of Q, write P_B for orthogonal coordinate
projection onto functions supported in B.

### 2. Joint support has a componentwise no-cancellation property

Let H=H(v), and suppose z, Hz are supported in G. Decompose
z = sum_C z_C over edge-connected components C of Q[G].
Because there are no cube edges between distinct components,
P_G H P_G is block diagonal, and P_C Hz=P_C H z_C. Hence
  sum_C ||H z_C||^2 = ||v||^2 sum_C ||z_C||^2
                     = ||Hz||^2
                     = sum_C ||P_C H z_C||^2 .
Each difference on the far left and far right is the nonnegative
quantity ||P_(Q\C) H z_C||^2. All differences vanish.
Thus H z_C is supported in C, and equals P_C Hz.

This argument also holds for an individual C and the two disjoint pieces
C, G\C and does NOT assume that outside-G cancellations cannot happen.

### 3. Generic ordered products force every orientation

Choose k independent coefficient vectors v_1,...,v_k (independence is
not required; genericity below is the only condition). Let H_j=H(v_j).
For I={i_1<...<i_r} <= [k], let H_I=H_(i1)...H_(ir) in this fixed
order; H_empty=I. There are 2^k-1 nonempty words. No assumption of
commutation between the H_j is made.

Suppose for contradiction that every ordinary component C of Q[G]
misses at least one orientation J_C={a_1,...,a_k}. Consider the
rectangular linear map on vectors supported in C:
  M_C(v) w = (P_(Q\C) H_I w)_(empty != I <= [k]).
At the specialization v_j=e_(a_j) this map is injective: if a
nonzero w has all H_I w supported in C, choose x with w(x)!=0.
Each word is a signed permutation flipping exactly the specified subset
of the k distinct coordinates. Therefore x xor 1_(a(I)) is in C for
all I (including empty), a full J_C-face, contradiction.

Every entry of M_C is a polynomial in the kn coefficients. At the
specialization an injective map has a full-column-rank minor. More
explicitly, for each x in C choose one nonempty I_x with
y_x=x xor 1_(a(I_x)) outside C. Index a square matrix by x,x' in C;
its (x,x') entry is (H_(I_x) delta_(x'))(y_x).
At the specialization it is diagonal with every diagonal entry +1
or -1, so its determinant is a nonzero polynomial.

The finite product of these determinant polynomials (one for each
nonempty component) is not the zero polynomial because the polynomial
ring over Q is an integral domain. It has a nonzero value at some
rational coefficient array (Q is infinite). Choose those coefficients.
Then simultaneously every M_C is injective.

Equivalently, one can avoid multivariable polynomials by a single
interpolation parameter t. Assign distinct rational t_C to components;
let L_C(t)=prod_(D!=C)(t-t_D). Set
v_(j,i)(t)=sum_C L_C(t) 1_(i=a_j(C)). At t=t_C this specializes the
j-th operator to the nonzero scalar L_C(t_C) X_(a_j(C)). The same
explicit square minor is diagonal with nonzero entries; the product
of its univariate determinants is nonzero. Choose t outside its finite
root set. This is the intended Lean route.

### 4. Dimension argument and confinement of every word

For the chosen generic coefficients, the map
  R^G -> (R^S)^(2^k-1),  w -> (P_S H_I w)_(nonempty I)
has fewer output dimensions than input dimensions, because
  |G|=2^n-|S| > (2^k-1)|S|.
There exists nonzero w supported in G with each H_I w supported in G.

Fix an ordinary component C. For any ordered I, apply Section 2
successively from right to left through the factors H_j. Every suffix
of the ordered word is itself one of the monitored subset words.
Starting from w_C=P_Cw, this induction proves
  H_I w_C = P_C H_I w
and the left side is supported in C, for every I. In particular
M_C(v) w_C=0. The generic injectivity from Section 3 forces w_C=0.
All components have w_C=0, contradicting nonzero w. This proves the
theorem.

The threshold is sharp: deleting one vertex from every parallel J-face,
for a fixed orientation J, uses exactly 2^(n-k) vertices and destroys
every J-face. The conclusion is also valid for k=n (where the strict
threshold permits only S=empty) and k=0 trivially, though the original
question is in the range 1<=k<n.

## Scope and audit

Two independent internal mathematical readers checked exact original
MO statement, specialized minor, simultaneous genericity, strict
dimension comparison, no-leakage norm argument and suffix induction.
Both found no gap in the first-conjecture proof. The stronger
facet-connected second conjecture is not concluded. The result is
unrelated to proving full Frankl's conjecture or Karpas 2017
upper-shadow Conj. 6.1, which remain open in our research.
