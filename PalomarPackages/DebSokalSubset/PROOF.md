# Two uniform obstructions for higher-order Stirling subset polynomials

Jaime Nistal (research direction and sponsorship). Proof development and Lean formalization with OpenAI Codex/AI assistance.

## Part I. A uniform negative Hankel coefficient

### Statement and prior work

Bishal Deb and Alan Sokal, [Higher-order Stirling cycle and subset triangles: Total positivity, continued fractions and real-rootedness](https://arxiv.org/html/2507.18959v1), Conjecture 1.4(d), predicts that the sequence of row-generating polynomials of the order-r Stirling subset triangle is coefficientwise Hankel-totally positive for r=1,2 and not coefficientwise Hankel-totally positive for every integer r>=3. The positive cases were already established, as explained immediately after the conjecture: the first case is the classical Stirling subset triangle, and the second is the Ward polynomial T-fraction result of Elvey Price and Sokal. We do not claim novelty or a fresh formalization for these cases.

In Appendix C, Deb and Sokal reported numerical evidence for a particular shifted 3-by-3 Hankel minor having negative coefficients for r>=3. We establish this observation exactly, for every order r>=3, by a simple closed formula for its coefficient at degree five. The primary source is arXiv:2507.18959v1, Lemma 1.1(b), equation (1.14), Conjecture 1.4(d) and Appendix C, now published in SIAM Journal on Discrete Mathematics (DOI 10.1137/25M1782297).

## Exact recurrence

Put p=r-1. Let S(n,k) be the higher-order Stirling subset numbers, defined by the source recurrence

S(n,k) = k S(n-1,k) + choose(n+pk-1,p) S(n-1,k-1),

for n>=1, k>=1, with S(0,0)=1, S(0,k)=0 for k>0 and S(n,0)=0 for n>0. Let

s_n(x) = sum_{k=0}^n S(n,k) x^k.

Induction gives S(n,1)=1 for n>=1. Write a_n = S(n,2) when n>=2 and a_1=0. With B_n=choose(n+2p-1,p), the same recurrence gives

a_n = 2 a_{n-1}+B_n, n>=2.

In particular:

a_1=0, a_2=B_2, a_3=2B_2+B_3,
a_4=4B_2+2B_3+B_4,
a_5=8B_2+4B_3+2B_4+B_5.

## The shifted determinant

Consider the literal Hankel minor

H = det [[s_1,s_2,s_3],[s_2,s_3,s_4],[s_3,s_4,s_5]].

Each of these five polynomials has constant coefficient zero and linear coefficient one. For any three polynomials f,g,h with these two properties,

[x^5](fgh) = f_3+g_3+h_3+f_2g_2+f_2h_2+g_2h_2,

where f_i denotes [x^i]f, and similarly for g,h. This follows because the only compositions of 5 into three positive integers are the permutations of (1,1,3) and of (1,2,2).

Expanding the 3-by-3 determinant and applying this identity, the degree-three coefficients cancel. Equivalently, the coefficient is the 2-by-2 determinant of the second differences of a:

[x^5]H = (a_3-2a_2+a_1)(a_5-2a_4+a_3)
           - (a_4-2a_3+a_2)^2
       = B_3(B_5+2B_2+B_3)-(B_4+B_2)^2.

## Uniform sign calculation

For n>=1 the elementary binomial identity gives

B_{n+1}/B_n=(n+2p)/(n+p).

Here B_2 is positive when p>=2. Substituting this ratio for n=2,3,4 and multiplying out yields

[x^5]H =
  - B_2^2 * p(p-1)(p^2+13p+18) /
    ((p+2)(p+3)^2(p+4)).

Every factor in the numerator after the minus sign, and every factor of the denominator, is strictly positive for p>=2. Hence [x^5]H<0 for all integers r>=3.

The determinant is thus not a polynomial with all coefficients nonnegative. Since this is a single finite minor of the infinite Hankel matrix, coefficientwise Hankel total positivity fails for every r>=3. For comparison the same coefficient is zero when p=1, consistent with the known positive Ward case.

## Formalization

The Lean solution defines the actual source recurrence and row polynomial; it verifies the degree-five coefficient directly using the antidiagonal product-coefficient formula. The literal determinant equality proves the explicit expression is the shifted minor. The theorem `subset_not_CHTP` applies the witness to the full quantified definition of coefficientwise Hankel total positivity. Both selected theorems quantify over every integer p>=2, corresponding to r=p+1.

Strict Lean replay succeeds with only the standard logical axioms propext, Classical.choice, and Quot.sound. Challenge contains only the conventional admitted theorem declarations; Solution has no admitted lemmas or additional axioms. The proof does not rely on finite parameter testing.

## Priority screen

The source itself proposes the exact minor in Appendix C, but states its behavior as numerical evidence rather than proving it uniformly. The search on December 2, 2026 included the exact conjecture number, source authors, "higher-order Stirling subset", "coefficientwise Hankel total positivity", and "negative minor". Chen and Wang's arXiv:2610.09362 settles the different row-log-concavity assertion and supplies a subset-permutation interpretation, not this Hankel coefficient. No earlier symbolic proof of the universal negative branch was identified in this bounded search. We credit Deb and Sokal for identifying the witness minor, and claim only the uniform sign proof, subject to independent review.


## Part II. Every third-order subset row from n=4 onward has a nonreal root

### Source question and exact scope

Deb and Sokal's Section 7.1 (immediately after Corollary 7.3) leaves open the order-three subset case. The authors anticipate a nonreal root for every n>=4, although the earlier shorthand Conjecture 1.4(c) says n>=3 for all r>=3. Row n=3 is in fact real-rooted, so the precise statement in Section 7.1 is the one resolved here.

### First three normalized coefficients

Specialize the same recurrence to p=2 and write S(n,k) for its entries. The leading coefficient of s_n is S(n,n)>0, since S(n+1,n+1)=choose(3n+2,2)S(n,n). Entries above the diagonal vanish by induction. Normalize the top coefficients by

e_j(n)=S(n,n-j)/S(n,n).

For j=1,2,3, the exact recurrence is

e_j(n+1) = [(n+1-j)e_{j-1}(n) + (3n+2-2j)(3n+1-2j)e_j(n)/2] /
            [(3n+2)(3n+1)/2].

Here e_0=1. Direct base evaluation at n=4 and substitution in this recurrence prove, for every n>=4,

e_1 = (n-1)/(2(3n-1)),

e_2 = (n-2)(5n-7)/(40(3n-2)(3n-1)),

e_3 = (n-3)(n-2)(5n^2-21n+20) /
      (80(3n-5)(3n-4)(3n-2)(3n-1)).

This derivation only uses the original recurrence; no root assumption, asymptotic estimate or numeric parameter search is involved.

### A necessary inequality for real roots

Suppose s_n splits over the real numbers. All its coefficients are nonnegative and its leading coefficient is positive, hence any real root is nonpositive: every positive real argument makes the leading term strictly positive and the other terms nonnegative.

Let rho_i be the negated roots, with multiplicity, including the zero root. These numbers are nonnegative. By the factorization of the monic polynomial, the three quantities e_j above are the first three elementary symmetric polynomials of the rho_i. If P_j=sum_i rho_i^j, the first three Newton identities give

P_1=e_1,
P_2=e_1^2-2e_2,
P_3=e_1^3-3e_1e_2+3e_3.

Weighted Cauchy-Schwarz gives

P_1 P_3 - P_2^2 = sum_{i<j} rho_i rho_j(rho_i-rho_j)^2 >= 0.

The equality follows directly on expanding the two products (diagonal terms cancel), and the inequality follows from rho_i>=0.

### The explicit contradiction

Substituting the three rational formulas for e_j and simplifying yields

P_1 P_3-P_2^2 =
  -(n-2)(36n^4-222n^3+416n^2-277n+45) /
  [50(3n-5)(3n-4)(3n-2)^2(3n-1)^3].

Let x=n-4>=0. The quartic in the numerator becomes

36x^4+354x^3+1208x^2+1611x+601,

strictly positive. The denominator and n-2 are also positive. Thus the determinant is strictly negative, contradicting the necessary inequality.

The fundamental theorem of algebra now supplies a complex root with nonzero imaginary part. This exact complex-root existence is a selected Lean theorem, not merely an informal consequence of nonsplitting.

### Sharpness

The initial rows are

s_0=1,
s_1=x,
s_2=x+10x^2,
s_3=x+35x^2+280x^3.

The quadratic factor of s_3 has discriminant 35^2-4*280=105>0; its two roots are (-35±sqrt(105))/560. All four rows split over the reals. Therefore the third-order family splits if and only if n<=3.

### Formalized scope and prior search

The second Lean proof specializes the exact all-order recurrence definition to p=2 and the row polynomial over reals; the final module verifies it agrees with the all-order rational definition from Part I after scalar extension. The coefficient formulas are proved by induction, the root factorization comes from mathlib, Newton's first three identities are proved by induction on the multiset of roots using reversed polynomial product coefficients, and weighted Cauchy-Schwarz is proved by the displayed sum-of-squares identity. A separate theorem uses mathlib's fundamental theorem of algebra to assert a literal complex root with nonzero imaginary part. The exact small-row factorization is also checked.

Both selected conclusions in Part II are axiom-clean. The source and current references were checked on December 2, 2026. Chen–Wang arXiv:2610.09362 treats row log-concavity rather than this nonreal-root assertion. The available source assessment and subsequent searches for third-order Stirling subset nonreal roots still identify the case as open; no earlier general proof was located. This is a bounded priority screen, not a guarantee of exclusive priority, and no human review is claimed.
