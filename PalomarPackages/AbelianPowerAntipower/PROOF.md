# Abelian power–antipower dichotomy and uniform finite thresholds

## Results

Every infinite word has abelian powers of arbitrarily large order or abelian
antipowers of arbitrarily large order. More generally, this holds for every
sequence of additive increments in an arbitrary abelian group, including
groups with torsion. For each desired power order m and antipower order k,
there is one finite threshold L that works for every such group and for every
alphabet, regardless of alphabet size. This answers Problem 1 of
Fici–Postic–Silva (2019), Problem 14 of the Fici–Puzynina survey, and
Conjecture 8.3(2) of Eriksson (2026).

## Proof in additive groups

Let f:N→A, where A is an additive abelian group, and write
g(t,n,i)=f(t+(i+1)n)−f(t+in). A power is a progression with equal increments;
an antipower is one with pairwise distinct increments. Suppose no order-k
antipower exists. We can assume k≥2. Fix m and R=km+k.

Color each lattice point (t,n−1), n≥1, by one pair 0≤i<j<k with
g(t,n,i)=g(t,n,j). There are finitely many colors. Define h=j−i, L_h=h(h+1).
For every possible such pair, every r=0,...,R, and a,b,c in {0,1}, form a
finite lattice pattern with coordinates

    A = r L_h + a(i+1)L_h + b(i+h)(h+1) + c(i+h+1)h,
    B = (1−a)L_h + (1−b)(h+1) + (1−c)h.

By the Gallai–Witt theorem, the whole pattern has a monochromatic translated
positive integer dilate. Write its coordinates as (T+qA, N−1+qB);
q>0 and N≥1. Use the pair (i,j) of that monochromatic color in the
subpattern above (whose inclusion was guaranteed for every possible pair).

For endpoint index u, put E_u=T+qA+u(N+qB).
The repeated pair implies
f(E_i)=f(E_(i+1))+f(E_(i+h))−f(E_(i+h+1)).
For u=i the endpoint equals

    t+(r+a+b+c)n,
    t=T+iN+qi(L_h+h+1+h), n=qL_h>0.

For u=i+1, varying a has no effect on E_u. Similarly varying b has no
effect for u=i+h, and varying c has no effect for u=i+h+1.
Consequently the alternating sum over the eight cube corners cancels
all terms on the right. The result is

    f(t+(r+3)n) − 3 f(t+(r+2)n)
       + 3 f(t+(r+1)n) − f(t+rn) = 0.

This is an identity in the abelian group; integer multipliers mean
repeated addition/subtraction. In particular it requires no division
or torsion-free hypothesis.

Write G_r=g(t,n,r). Then for every r<R the second difference of G_r
is zero, so G_r=G_0+rD for 0≤r≤R+1, with D=G_1−G_0. If the first k
values were distinct we would have an antipower. Otherwise there are
a'<b'<k with G_(a')=G_(b'). Thus pD=0 for p=b'−a', 1≤p<k.
The G sequence is periodic of period p throughout the run. By telescoping,

    g(t,pn,i)=sum_{s=0}^{p−1} G_(ip+s)

has the same value for every 0≤i<m. All needed indices are in the proved
run since p<k and R=km+k. This gives an order-m power. Since m was
arbitrary, absence of even one antipower order forces powers of
arbitrarily large order.

## Uniform finite threshold

Use the same finite pattern and finite colors. The needed bounded form
of Gallai–Witt follows from Hales–Jewett: given the finite pattern S,
take a sufficiently large finite word cube S^I for the color set.
Color a word by the color of the sum of its entries, and take a
monochromatic combinatorial line. A line's fixed coordinates sum to
the translation and its nonempty set of variable coordinates gives the
positive integer dilation q. Every entry in S has both coordinates
at most W=sum_{x in S}(x_1+x_2). Therefore every point of this copy has
both coordinates at most B=|I|W, uniformly over the input coloring.

Set the prefix length cutoff C=(k+1)(B+1). Suppose no order-k
antipower with endpoint ≤C exists. For every (t,n−1) in the box with
both coordinates ≤B, a repeated pair exists because
t+kn≤B+k(B+1)<C+1. Color these points by repeated pairs, and color
outside the box by any fixed legitimate pair. The bounded monochromatic
copy lies entirely inside the box, so every equation used in the
preceding cube argument is valid. In addition, its all-true corner for
r=R has target endpoint t+(R+3)n≤C. The initial k-block progression
and final m blocks of length pn fit within cutoff C. Thus either
a bounded antipower or a bounded power exists. The cases k=0,1 have
a trivial bounded antipower, and the theorem also allows m=0.

The cutoff depends only on m,k (the pattern and number of colors),
not the group or any alphabet. This proves the stronger uniform
finite statement without a compactness argument.

## Words and exact source semantics

For a word w over alphabet Σ, take f(t) to be its prefix Parikh vector
in Σ→Z. The increment g(t,n,i) is exactly the Parikh vector of the
length-n block starting at t+in. Equal group increments are equivalent
to equality of the actual natural-number letter-count functions. A
finite word of length C is extended arbitrarily outside its domain;
all blocks of the theorem satisfy the endpoint cutoff and hence
use only original letters. The finite theorem works for arbitrary
alphabets with decidable equality, in particular every finite alphabet.

The four selected Lean statements use these definitions directly,
without an assumed equivalence or an external unformalized theorem.
The Hales–Jewett theorem in pinned Mathlib is used for the standard
Gallai–Witt step and the finite variant. All remaining arguments,
including the cube cancellation, periodicity with torsion, cutoff
arithmetic, and exact Parikh correspondence, are checked in Lean.
