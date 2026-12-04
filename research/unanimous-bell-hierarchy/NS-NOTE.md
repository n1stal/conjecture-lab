# Exact full nonsignaling value of the parity-unanimous Bell family

Private grouped mathematical notebook, 4 December 2026.
Complete mathematical theorem; no Lean verification yet. Not the odd-qutrit
quantum dimension conjecture. No external submission or absolute priority claim.

## Source and exact statement

Faleiro, Hirsch, Zambrini Cruzeiro and Gisin, *Bell inequalities from
outcome equalities*, arXiv:2603.17030v2, Eq. (11), lines138–144 immediately
following, Appendix F; DOI 10.1103/wccm-zgnl.
https://arxiv.org/html/2603.17030v2

For N>=2 parties, two local inputs each, k>=2 outputs, define the actual
signed unanimous functional

    F_N(P) = sum_{x in {0,1}^N} (-1)^{|x|} Pr(all outputs equal | x).

The source proves local value 1 for odd N (k>=3), 2 for even N, and reports
numerical evidence that for every even N its ordinary nonsignaling value
equals its local value. It separately conjectures dimension-three
optimal quantum strategies for odd N; that latter conjecture is not
settled here. The source Appendix G.2 uses the weaker single-party
nonsignaling notion for a different general saturation theorem. Our
result concerns FULL subset nonsignaling: every proper subset's joint
marginal is independent of all omitted settings.

**Theorem.** The exact FULL nonsignaling value is

* 2 if N is even, all k>=2.
* 0 if N is odd and k=2.
* 2^N / (2^(N-1)+binom(N-1,(N-1)/2)) if N is odd (N>=3) and k>=3.

For the last case an exact three-output fully nonsignaling strategy
attains the value, so allowing more output labels does not change it.
Examples: 4/3, 16/11, 32/21 for N=3,5,7. This proves the source's
whole-family even observation and provides the exact odd full-NS
comparison for its quantum conjecture. It does not assert that these
odd maxima are attained by quantum strategies.

## 1. Reduce full nonsignaling to a signed array with vanishing marginal sums

Given any full NS behavior, let P_+ and P_- be the averaged output
distributions over respectively even and odd input strings, each
uniformly averaged over 2^(N-1) strings. Their (N-1)-party marginals
are identical: for fixed omitted coordinate j, pair each even
input string with its bit flip at j (an odd string); every
joint output marginal of the remaining N-1 parties is equal by
full nonsignaling. Therefore their difference

    Delta(a_1,...,a_N) = P_+(a)-P_-(a)

has vanishing sum over each coordinate separately, for every fixed
choice of other coordinates. Its L1 norm is at most2. Put

    D = sum_{a in [k]} Delta(a,...,a).

Then F_N = 2^(N-1) D. It suffices to prove an upper bound for D>=0,
since a negative score is smaller.

Conversely any nonzero real signed array with vanishing coordinate
sums has total0, so its positive and negative parts have equal
positive total S=||Delta||_1/2. Normalize them to distributions
P_+=Delta^+/S, P_-=Delta^-/S. Their (N-1)-party marginals coincide.
The behavior taking distribution P_+ at every even input and P_-
at every odd input is fully nonsignaling, since summing over any
nonempty omitted set gives the same joint marginal for all inputs.
Its score is 2^(N-1) D/S. This is an actual normalized nonnegative
probability table, not only a single-party marginal or moment proxy.

## 2. Majority pattern argument: universal bound 2

For each fixed output label a and subset I of positions, aggregate
Delta over tuples whose positions equal a EXACTLY at I:

    M_a(I) = sum_{z : {i:z_i=a}=I} Delta(z).

Repeatedly summing over z_i != a at each omitted position, the
zero coordinate sums replace this sum by -Delta(z_i=a). Hence

    M_a(I) = (-1)^(N-|I|) Delta(a,...,a).

If N is odd, use every I with |I|>N/2, which gives exactly 2^(N-1)
patterns per a. For a fixed tuple at most one output label appears
strictly more than half the positions. By the triangle inequality,
summing these disjoint aggregates gives

    sum_{z with strict majority} |Delta(z)|
    >= 2^(N-1) sum_a |Delta(a,...,a)|.

If N is even, use the same strict-majority patterns and also the
patterns |I|=N/2 with weight1/2. There are exactly 2^(N-1) patterns
with these weights (pair each I with its complement). A tuple
has either one strict majority (no tie), one exact-half label,
two exact-half labels, or neither; its total assigned weight is
at most1. The same inequality with unrestricted L1 on the left
follows. Thus in all cases

    2^(N-1) D <= ||Delta||_1 <= 2,
    F_N <= 2.

For even N, the deterministic classical outputs a_i(x_i)=x_i
(using two output labels) are all equal only on the all-zero
and all-one inputs, both of even parity. Thus F_N=2, proving
the exact even value including the quantum value Q=2.

For binary outputs the only arrays with vanishing coordinate sums
are multiples of the tensor product (1,-1)^(tensor N): fixing
other bits, the two components must be negatives. If N odd,
the two diagonal entries cancel and D=0 identically, giving
the exact binary odd value0 (even outside NS averaging, the
functional is identically zero on every full NS behavior).

## 3. Odd N: sharp extra mass from the no-majority region

Let N=2m+1, m>=1. Write B for tuples with maximum output
multiplicity exactly m+1 and U for tuples with maximum
multiplicity at most m (no strict majority). From the exact
pattern aggregates in Section2,

    sum_{z in B} Delta(z) = (-1)^m binom(N,m+1) D.

Indeed choose the unique majority label and the m+1 positions
where it occurs. Now for each coordinate j, sum Delta's vanishing
j-marginal over the (N-1)-tuples whose maximum multiplicity is
at most m. Sum those zero results over j. Every full tuple in U
is counted N times; every tuple in B is counted m+1 times,
precisely for the deletion of a majority position; all tuples
with larger majority are counted zero times. Therefore

    0=N sum_U Delta + (m+1) sum_B Delta,

and

    sum_U Delta = (-1)^(m+1) binom(2m,m) D.

Since U is disjoint from the strict-majority tuples,

    ||Delta||_1 >= [2^(N-1)+binom(2m,m)] D.

This yields the theorem's odd upper bound.

## 4. Exact ternary signed construction for every odd N

Use only three output labels {0,1,2}. Define a real signed array
W on ternary tuples of length N=2m+1, symmetric under all position
permutations and all three label permutations. Thus all rules
below depend only on label counts.

Let epsilon=(-1)^(m+1). First assign the entire no-majority region
(max count<=m): W=epsilon when the sorted counts are (m,m,1),
and W=0 otherwise. For m=1 this is simply the all-distinct
partition (1,1,1).

Next assign every tuple with majority count r=m+1. Delete
one of its majority entries a, leaving a predecessor count
vector of total2m with maximum m. There are two possibilities:

* The predecessor has a tie at m, hence counts (m,m,0).
  Its two majority extensions must be assigned the same value,
  by label symmetry. Its only other extension has counts
  (m,m,1) with value epsilon. Define the value of either majority
  extension to be -epsilon/2.
* The predecessor has a unique maximum m belonging to a.
  Adding either other label creates a no-majority tuple, whose
  value has already been assigned. Define the extension that adds
  a to have value minus the sum of these two no-majority values.

The deletion of any one majority position gives the same
count vector, so the rule is well-defined. The only case with
two possible majority extensions (the tie) assigns them equally.
Every such threshold-majority value is either zero or has sign
(-1)^m.

For r=m+2,...,N, assign the entire layer of tuples with majority
count exactly r inductively. If a is its majority label, delete
one occurrence to give a predecessor v with exactly r-1 copies
of a. Both extensions adding a label b!=a have unique majority
a of count r-1, so their values are previously assigned. Set

    W(v + one a) = -sum_{b!=a} W(v + one b).

Again this depends only on counts, respects both symmetries,
and uniquely defines the layer. Inductively every nonzero
majority value has sign (-1)^(N-r).

**Every coordinate sum vanishes.** Fix any predecessor tuple of
length2m and sum its three extensions at a specified missing
coordinate. If its maximum count<m, no extension can be
majority. No extension can have counts (m,m,1) either, because
deleting any one entry from that boundary partition leaves
at least one count m. Thus all three values are zero.
If the maximum is m and tied, the tie rule makes their sum
2(-epsilon/2)+epsilon=0. If unique maximum m, the defining
threshold rule makes their sum0. If maximum>m, its unique
majority determines the inductive rule at the next r; their
sum0. These cases exhaust every coordinate marginal.

**Positive diagonal.** For r=m+1, the tuple with counts (m+1,m,0)
has nonzero value -epsilon/2. For each larger r, the recursion
contains the previous-layer tuple with counts (r-1,N-r+1,0):
replace one majority occurrence by the same fixed second label.
All summands have the same (possibly zero) sign; this particular
one is nonzero by induction. Thus at r=N the diagonal W(a^N)
is nonzero with sign +. By symmetry all three diagonal values
are equal, and their sum D_W>0.

**Exact L1 equality.** For a fixed majority pattern (label a,
positions I of size r>=m+1), every nonzero W entry in the
pattern has sign (-1)^(N-r), so the absolute sum equals its
sum of absolutes. Section2 applies to W, whose marginals vanish,
and these majority patterns partition the whole majority region.
Their L1 mass is exactly 2^(N-1) D_W. All nonzero no-majority
values have one common sign epsilon, so Section3 gives that
region's L1 mass exactly binom(2m,m) D_W. Hence

    ||W||_1 = [2^(N-1)+binom(2m,m)] D_W.

Normalize positive and negative parts to P_+,P_- as in Section1.
The resulting fully nonsignaling behavior yields exactly

    F_N = 2^(N-1) * 2D_W / ||W||_1
        = 2^N / [2^(N-1)+binom(2m,m)].

Padding additional output labels with zero probability preserves
all laws. This completes the theorem for all N and k.

## 5. Scope and possible next step

This is a closed all-N full nonsignaling computation, not a finite
numerical LP or an approximation. The proof uses only exact
coordinate marginal cancellation, counting subsets and an explicit
symmetric signed-array recursion. The accompanying standard-library
Python checker tests the symbolic construction by count vectors for
a range of N; its output is reproducibility evidence only. The proof
above covers all N.

The odd maximum leaves a narrower target for the genuinely quantum
dimension conjecture; for N3 the full NS ceiling4/3 agrees with the
earlier qutrit unitary Fourier bound and remains above the strict
qutrit witness 8 sqrt(2)/9. For general odd N the NS ceiling tends2,
whereas the prior qutrit construction has liminf sqrt2. No inference
about all-d quantum optimum or qutrit sufficiency is made.

A useful next question is whether equality in this full NS bound can
occur quantum mechanically, or whether the exact support-sign
structure implies a uniform positive quantum deficit. This would
require separate arguments in an actual quantum model.
