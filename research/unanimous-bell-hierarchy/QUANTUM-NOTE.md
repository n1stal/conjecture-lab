# Strict dimension-independent quantum hierarchy for the parity-unanimous family

Private companion proof, 4 December 2026. Not yet Lean verified.
Original family Faleiro et al., arXiv:2603.17030v2 Eq(11), DOI
10.1103/wccm-zgnl. See PROOF.md for the exact all-N full NS value.

**Theorem.** For odd N=2m+1>=3 and k>=3, the signed parity-unanimous
functional has a strict quantum-versus-local and quantum-versus-full-NS
gap uniformly over all finite local Hilbert dimensions, and even for
the supremum of all such correlations. More explicitly put

    M=2^(N-1), C=M+binom(2m,m), U=2M/C,
    K=(M-1) sqrt(2 N M).

Then its local value L=1 (prior Faleiro et al. Appendix F), quantum
supremum Q, and full nonsignaling value U satisfy

    1 < Q <= U [1 - ((U-1)/(U+K))^2] < U.

The lower witness uses genuine N-qutrit projective measurements.
For even N>=2 the previously known local 2 and the exact full-NS
result give L=Q=NS=2. For odd N and k=2 all full-NS scores are zero.

The odd-qutrit optimal-dimension conjecture remains open. These
bounds do not claim that the qutrit lower attains the quantum maximum.

## 1. Exact error expression for the NS functional

Let P_+ and P_- be averages of the actual output distribution over
even/odd input strings, and Delta=P_+-P_-. Here all (N-1)-party
marginals agree, since the behavior is fully nonsignaling. Let
D=sum_a Delta(a^N). For a tuple z, let r(z) be its largest output
multiplicity. Define the sign

    g(z) = (-1)^(N-r(z))   if r(z)>m,
           (-1)^(m+1)       otherwise.

For each strict majority pattern, the exact aggregate of Delta is
(-1)^(N-r) times its own diagonal label's Delta. Therefore the
sum of g*Delta across the majority region is M D, using the
2^(N-1) majority subsets. The exact deletion-marginal identity from
PROOF.md gives the no-majority sum (-1)^(m+1) binom(2m,m) D.
Hence the exact signed identity (no inequalities here) is

    sum_z g(z) Delta(z) = C D.

Set e_+=P_+(g=-1), e_-=P_-(g=+1), E=e_++e_-.
Because g takes only the two signs, its expectation difference is
2-2E. It follows that every full-NS behavior satisfies

    F = M D = U (1-E).

For the upper quantum argument it is enough to consider F>=0,
then 0<=E<=1. Even all-equal outputs have g=+1. Odd all-equal
outputs are forbidden, while even outputs with exactly one dissent
have majority N-1, so g=-1 and are forbidden. These are among the
events counted in E, for every N odd >=3.

## 2. Actual quantum projectors and near-orthogonality

For a finite-dimensional tensor-product pure normalized state psi
and local projective measurements P_i(x_i,a), let

    v_{s,a} = (product_i P_i(s_i,a)) psi

for even input strings s. The operators at distinct sites commute
and this product is an orthogonal projection, so
||v_{s,a}||^2 is the all-a joint probability and
<psi,v_{s,a}>=||v_{s,a}||^2.

For each i use the partial vector

    w = (product_{j!=i} P_j(s_j,a)) psi.

Let d_{s,a,i} denote the probability at even s that all parties
other than i output a and party i outputs something else; let
o_{t,a} denote the diagonal all-a probability at odd input t.
Orthogonality and completeness at site i give

    ||w-v_{s,a}||^2 = d_{s,a,i}.
    ||P_i(1-s_i,a) w||^2 = o_{s^i,a},

where s^i flips only input i. Since an orthogonal projection is
contractive,

    ||P_i(1-s_i,a) v_{s,a}||
       <= sqrt(d_{s,a,i}) + sqrt(o_{s^i,a}).

Any two vectors with distinct labels a!=b and two even strings
s,t are EXACTLY orthogonal: since N is odd, two even strings
cannot be complements, so there exists a site i with s_i=t_i,
at which the two vectors lie in distinct orthogonal outcome
subspaces. This also includes s=t.

For the same label a and distinct even strings s,t choose any
site i(s,t) with s_i!=t_i. The vector v_{t,a} is in the range of
P_i(1-s_i,a). Thus Cauchy--Schwarz and the last bound give

    |<v_{s,a},v_{t,a}>|
       <= (sqrt(d_{s,a,i(s,t)})+sqrt(o_{s^i,a})) ||v_{t,a}||.

These inequalities involve only actual product projections,
Born probabilities and Hilbert inner products, not relaxation
moments. Arbitrary mixed states are handled by purification;
arbitrary finite local POVMs by simultaneous local Naimark
dilation of both measurements (one common enlarged local space,
separate measurement unitary embeddings with a fixed ancilla).
The upper argument also holds for any commuting PVM model.

## 3. Quantitative dimension-independent deficit

Write

    S=sum_{s even,a} ||v_{s,a}||^2.

This is the total even diagonal probability, so F<=S. By the
unit normalization of psi and inner-product identity,

    S^2 = |<psi, sum v_{s,a}>|^2
        <= ||sum v_{s,a}||^2
        <= S + sum_{a,s!=t even} |<v_{s,a},v_{t,a}>|.

All different-label cross terms vanish exactly. Use the chosen
differing i(s,t) for each ORDERED pair of distinct even strings.
The sum of squared first factors in the overlap estimate is at
most

    2 sum_{a,s!=t} (d_{s,a,i(s,t)}+o_{s^i,a})
    <= 2(M-1) sum_{s,a,i} (d_{s,a,i}+o_{s^i,a})
    <= 2 N M (M-1) E.

Here, for N>=3, a one-dissent outcome tuple has a unique majority
label and unique dissent site. Thus sum_{s,a,i} d <= M e_+.
Each odd t is obtained as s^i from exactly N pairs (even s,i),
so sum_{s,a,i} o_{s^i,a}=N sum_{t odd,a}o_{t,a}<=NM e_-.
The sum of squared second factors ||v_{t,a}|| over ordered
distinct (s,t) is exactly (M-1)S.

Cauchy--Schwarz over these finitely many pairs yields

    S^2 <= S + (M-1) sqrt(2 N M E S).

If S>=1, divide by sqrt(S)>0 to get
sqrt(S)(S-1)<=K sqrt(E), so S<=1+K sqrt(E).
The same latter inequality is automatic if S<1.
Since 0<=E<=1 and F=U(1-E), we obtain

    U-1 <= K sqrt(E)+U E <= (K+U) sqrt(E),
    E >= ((U-1)/(K+U))^2.

The binomial coefficient C(2m,m) is strictly smaller than 2^(2m)
for m>=1, so U>1. This proves a strictly positive quantum
deficit, uniform over arbitrary local Hilbert dimensions and
all outcome counts k>=3, and excludes even a limiting quantum
strategy attaining the full-NS ceiling.

A qualitative proof is immediate at E=0: all even diagonal
vectors are pairwise orthogonal, so their probabilities sum<=1,
contradicting F=U>1. The quantitative argument is needed to
exclude the unrestricted-dimensional supremum.

## 4. Explicit qutrit lower greater than1 for all odd N

Use the genuine projective reflection strategy from the previous
UNANIMOUS-ODD-DIMENSION note. On each local real qutrit space
take a unit vector phi=sum_a sqrt(p_a)|a>, the standard rank-one
projectors P_a, and their conjugates Q_a=J P_a J with the
orthogonal reflection J=I-2|phi><phi|. Write
u_a=|a>-sqrt(p_a)phi, so u_a is perpendicular to phi and
<u_a,u_b>=delta_ab-sqrt(p_a p_b).

The local difference is
D_a=P_a-Q_a=2 sqrt(p_a)(|phi><u_a|+|u_a><phi|).
Expanding the signed parity input sum, the actual Bell operator
is B=sum_a tensor_i D_a. It exchanges the one-dimensional
sector spanned by Phi=phi^(tensor N) and the complementary
sector (phi-perp)^(tensor N). More precisely

    V=B Phi=2^N sum_a p_a^(N/2) u_a^(tensor N).

On that complementary sector B maps back into span(Phi), by
the displayed D_a. Thus B V=||V||^2 Phi, and whenever V!=0
the normalized state (Phi+V/||V||)/sqrt(2) is an actual
positive eigenvector of B of eigenvalue ||V||.

For odd N the squared eigenvalue is exactly

    ||V||^2 = 4^N [
      sum_a (p_a(1-p_a))^N
      - sum_{a!=b} (p_a p_b)^N
    ].

Set r=1/N and p=((1-r)/2,(1-r)/2,r). Then

    ||V||^2 =
      2(1-r^2)^N - 2(1-r)^(2N)
      +(2^N-4)[2r(1-r)]^N.

The final term is nonnegative. Bernoulli's inequality gives
(1-1/N^2)^N >= 1-1/N >=2/3. The elementary strict inequality
(1-1/N)^N < e^(-1), together with e^2>6 (e.g. from the first
four positive exponential-series terms), gives
(1-1/N)^(2N)<1/6. Therefore ||V||^2>2(2/3-1/6)=1.
The physical Q>=||V||>1 for every odd N>=3, already with
local Hilbert dimension3 and three reported outputs; zero effects
pad larger alphabets.

One can avoid the exponential in a formal arithmetic lower:
(1-1/N)^N=(1+1/(N-1))^(-N). By the binomial theorem
(1+1/(N-1))^N >= 1+N/(N-1)+N(N-1)/(2(N-1)^2)
=1+3N/(2(N-1))>5/2. Its inverse square is therefore<4/25<1/6.

This proves the full strict hierarchy for all odd N. It remains
a lower witness, NOT a proof of the conjecture that dimension3
attains every odd quantum optimum.
