# Every number of simple order-polynomial roots occurs below one half

**Jaime Nistal**, with OpenAI Codex/AI assistance.

## Source and scope

Ferroni, Morales and Panova ask in *Skew shapes, Ehrhart positivity and beyond* (arXiv:2503.16403v3, §8.6) which numbers of roots an order polynomial of a finite poset can have in the open interval (0,1): [source](https://arxiv.org/html/2503.16403v3#S8.SS6).

For every nonnegative integer k, there is a finite nonempty poset whose order polynomial has exactly k roots in (0,1), all distinct and simple. More strongly, for any real a with 0<a<1/2, all k roots can be placed in (a,1/2).

This answers the unrestricted root-count question. The source also makes a parity observation under the separate condition that the linear coefficient of the order polynomial is negative. Our construction does not assert that extra condition or that the poset is connected. Counting with multiplicity alone would already follow from repeated disjoint copies of a one-root example; the extra requirement of distinct simple roots needs the argument below.

Classical real zeros and asymptotics of Bernoulli polynomials are established theory, as summarized in [NIST DLMF §24.12(i)](https://dlmf.nist.gov/24.12.i), including references to K. Inkeri (1959), Leeming (1989), and Delange (1991). The Faulhaber sum-of-powers identity is classical as well. We use an elementary self-contained construction of the needed odd Bernoulli polynomials and a comparison argument, not a novelty claim about their zeros. Searches for the exact Ferroni–Morales–Panova question and for distinct simple order-polynomial roots in (0,1) did not identify a previous answer; this is a bounded literature screen, not proof of priority.

## 1. Elementary polynomial identities

Define real polynomials F_m recursively by

    F_0(x) = 1/2 - x,
    F_(m+1)''(x) = - F_m(x),
    F_(m+1)(0) = F_(m+1)(1) = 0.

The recursion uniquely specifies a polynomial: take the double primitive with zero constants at 0, negate, and add the unique multiple of x making the value at 1 zero. In classical notation F_m(x)=(-1)^(m+1) B_(2m+1)(x)/(2m+1)!; we do not need this identification as an assumption.

The two useful identities are

    F_m(1-x) = -F_m(x),
    F_m(x+1)-F_m(x) = (-1)^(m+1) x^(2m)/(2m)!.

The first follows by induction from uniqueness for the second-derivative equation with the two endpoints. For the second, the case m=0 is direct. At each succeeding index, the second derivative of the difference on the left equals the second derivative of the displayed right-hand side by the recursion and induction. Their difference is affine. It vanishes at x=0, and both expressions are even in x: for the left side this follows from the first identity. Thus this affine difference vanishes identically. In particular F_m(1/2)=0.

For a positive even m, write

    P_m(x) = x^(2m) - (2m)! F_m(x).

The difference identity and F_m(0)=0 give, for every integer q>=0,

    P_m(q) = sum_(j=1)^q j^(2m).

This is precisely the order polynomial of the star poset with one minimum and 2m incomparable leaves. Given a root value from the q-element chain, each leaf can independently take its value or a value above it. Summing over the root value gives this sum of powers.

## 2. Positivity and a uniform lower bound

On the interval [0,1/2], let

    Q(x) = x(1/2-x),
    G(x) = Q(x)(1/4+x/2-x²)/12
         = x/96 - x³/12 + x⁴/12.

Then G''=-Q, G(0)=G(1/2)=0, and G(x)>=Q(x)/48 throughout the interval.

We prove by induction that

    F_m(x) >= 2 * 48^(-m) Q(x)   (0<=x<=1/2).

For m=0 this is 1/2-x >= 2x(1/2-x). Suppose it holds for m, and put c=2*48^(-m). The polynomial F_(m+1)-cG vanishes at the two endpoints of [0,1/2] and has nonpositive second derivative there in the interior, by the induction hypothesis and G''=-Q. It is concave, and hence nonnegative between its two endpoint zeros. The lower bound on G gives the required inequality at m+1.

Consequently F_m is strictly positive on (0,1/2). Its antisymmetry implies F_m(x)<=0 for 1/2<=x<=1. Thus P_m(x)>0 for 1/2<=x<=1.

## 3. A unique simple root arbitrarily close to one half

Fix a in (0,1/2). For sufficiently large even m, we have P_m(a)<0. To give a direct bound without infinite series, for m>=95,

    (2m)! >= (m+1)^m >= 96^m.

The lower bound from §2 then gives

    (2m)! F_m(a) >= 2 * 2^m Q(a).

Since Q(a)>0, the right-hand side exceeds 1 for all sufficiently large m, whereas a^(2m)<=1. The proof only needs a single sufficiently large even m, which is chosen using the Archimedean property and 2^m>m.

On the other hand, P_m(1/2)=(1/2)^(2m)>0. By continuity it has a root r in (a,1/2). This root is unique in (0,1): P_m(0)=0, and throughout (0,1/2),

    P_m''(x) = (2m)(2m-1)x^(2m-2) + (2m)!F_(m-1)(x) > 0.

Thus P_m is strictly convex on [0,1/2]. Two distinct positive zeros there, together with the zero at 0, contradict strict convexity. There are no zeros in [1/2,1] by §2.

Finally P_m'(r)>0. The mean value theorem between a and r yields a point c in (a,r) with P_m'(c)=(P_m(r)-P_m(a))/(r-a)>0. Strict positivity of the second derivative makes the first derivative strictly increasing on (0,1/2), so P_m'(r)>0. In particular r is simple.

The same argument can be repeated with any previously chosen root as the new lower threshold a. It constructs as many distinct simple star roots as desired, in a strictly increasing sequence bounded by 1/2.

## 4. Disjoint unions

The order polynomial of a disjoint union of finite posets is the product of their order polynomials: maps on each component can be chosen independently. For k>=1, choose k stars by §3 with distinct increasing roots above the initial prescribed a. The product has exactly these k roots in (0,1). At each root, the derivative of its factor is nonzero and every other factor is nonzero, so it remains simple in the product.

For k=0, the one-element poset has order polynomial x, with no zero in (0,1). We may also attach this as a disjoint additional component for the inductive construction, without changing any root in the open interval.

## Formal verification

The Lean model uses an actual finite type and a reflexive, antisymmetric and transitive relation. It defines the order polynomial by equality at every natural q with the number of weakly order-preserving maps to Fin q. For the star and for disjoint unions, these counts are proved by explicit equivalences.

- Model.lean: public source definitions.
- BernoulliOdd.lean: elementary polynomial primitive, second-derivative recursion and reflection symmetry.
- Difference.lean: exact finite-difference identity and all integer evaluations.
- Growth.lean: concavity comparison and signs.
- StarRoots.lean: existence, uniqueness and simplicity above an arbitrary threshold.
- PosetCounts.lean: literal finite star and disjoint-union counting.
- Solution.lean: all-k induction and both selected theorems.

The two selected theorems use only propext, Classical.choice, and Quot.sound. All solution modules compile with warnings treated as errors; only the conventional protected challenge has sorry placeholders. Neither a finite search nor an unverified numerical approximation occurs in the proof.

### Standalone challenge interface (v2)
The protected Challenge inlines the four proof-independent model definitions
verbatim and imports only Mathlib. The selected statements and all mathematical
solution proofs are unchanged.
