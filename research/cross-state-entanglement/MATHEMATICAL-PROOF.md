# Exact PPT distillable entanglement, Rains regularization, and entanglement cost of cross states

3 December 2026 UTC. Complete mathematical candidate, self-audited.
No Lean endpoint or independent audit for the additional state theorem
yet. The separately sealed all-profile adaptive channel capacity theorem
is already fresh-kernel verified. Keep this new companion separate until
it has been independently audited and, if selected, formally verified.
No external publication or author outreach.

## 1. Actual mixed-state model and full statements

In finite bipartite systems with local bases {f,1,...,m} (m>=1), choose
nonnegative real arrays alpha_i,b_i satisfying sum_i(alpha_i+b_i)=1.
Put

    xi_i = sqrt(alpha_i)|f,i> + sqrt(b_i)|i,f>,
    omega = sum_i |xi_i><xi_i|.                         (1)

This is a normalized physical complex density matrix, possibly including
one-sided product branches or zero branches. Per-branch complex phases
can be removed by local diagonal unitaries. No cross-label coherent
superpositions in the density matrix are assumed here (the equal-ratio
balanced support is separately addressed below).

We use completely PPT-preserving operations: linear CPTP maps Lambda
whose conjugate by the Bob partial transpose of input/output is CP.
Arbitrary finite auxiliary PPT states and free steps are allowed;
without new channel uses their entire operation is a single PPT map
on the input resource (independent PPT auxiliaries can be absorbed).
LOCC maps are a subset. Distillation starts from N copies of omega
and aims at a normalized maximally entangled projector Phi_K on K x K.
Its fidelity is Tr(Phi_K Lambda(omega^tensorN)). Dilution starts from
Phi_K and aims at omega^tensorN in trace distance. Rates use natural
log units; divide by ln2 for ebits.

If no index has alpha_i b_i>0, omega is diagonal separable, so both
cost and distillable entanglement and its Rains quantity are zero.
Every PPT distillation output then remains PPT, with overlap at most
1/K, giving the above-zero strong converse directly. Otherwise, for each S>0
define s_i(S) to be the smaller nonnegative root of

    S s_i = (alpha_i-s_i)(b_i-s_i),   0<=s_i<=min(alpha_i,b_i).

Equivalently, if alpha_i b_i>0,

    s_i(S)=2 alpha_i b_i /
      [alpha_i+b_i+S
       +sqrt((alpha_i+b_i+S)^2-4 alpha_i b_i)],

and s_i(S)=0 on the other indices. For active i this is continuous
and strictly decreasing in S, from min(alpha_i,b_i) at S->0+ to
zero at infinity. Thus the equation

    S = sum_i s_i(S)                                      (2)

has a unique positive solution. Write s_i=s_i(S),
A_i=alpha_i-s_i and B_i=b_i-s_i, and define

    D = sum_i [alpha_i ln(alpha_i/A_i) + b_i ln(b_i/B_i)],
    C = sum_i J(alpha_i+b_i,b_i),
    J(n,k)=n ln n-k ln k-(n-k)ln(n-k)    (0 ln0=0).        (3)

Terms with zero numerator are zero (the corresponding denominator
is also zero). All other denominators are strictly positive:
on active labels 0<s_i<min(alpha_i,b_i), and on inactive labels
s_i=0. Hence the formulas are finite and exact.

**Theorem A.** E_D,PPT(omega)=D, with strong converse uniformly
over arbitrary completely PPT-preserving distillation maps. In fact
for each eta>0, at K>=exp(N(D+eta)) their overlap tends to zero
exponentially up to a fixed polynomial factor. At every rate strictly
below D the explicit local-type tests attain overlap tending
exponentially to one. The operational supremum is D.

**Theorem B.** The regularized Umegaki Rains quantity equals D:
    lim_N R(omega^tensorN)/N = D,
where R is the infimum of Tr rho(log rho-log sigma) over positive
sigma with ||sigma^Gamma||_1 <=1. On balanced states alpha_i=b_i
the stronger equality R(omega^tensorN)=N D holds for each N>=1.

**Theorem C.** The asymptotic vanishing-error entanglement cost of
omega under PPT maps AND under LOCC equals C. A strong converse holds:
for each eta>0, if K<=exp(N(C-eta)), every PPT dilution output has
trace distance from omega^tensorN tending to one. At every rate
above C, LOCC prepares omega^tensorN with vanishing trace distance.

Thus D<C precisely when at least two indices satisfy alpha_i b_i>0.
There is equality for zero or one such index, so the entire family
has an exact irreversibility classification for PPT manipulation.
This is not an LOCC-distillation formula or an exact zero-error
cost formula.

The main structural prior is Wang–Duan arXiv:1606.09421v3,
PRL119 180506 (2017): their Proposition 3 gives exactly the uniform
two-branch balanced state. Their Eq(11)/following discussion gives
irreversibility for arbitrary mixtures of two qutrit antisymmetric
vectors, and for the family rho^(a) of equal-weight two-branch
vectors with a common nonuniform Schmidt parameter (a in [0.42,0.5]).
They give upper/lower bounds, not the exact distillation and
approximate cost formulas for these mixed families. Equation (1)
includes those vectors up to local signs and label relabeling,
arbitrary numbers of branches, and arbitrary branch orientation
biases. No novelty claim for the known pure or uniform rank-two
cases. Specific prior searches are summarized in Section 7.

## 2. Exact tilted physical state

With the parameters of (2), define the positive generally
subnormalized operator

    xi'_i = sqrt(A_i)|f,i> + sqrt(B_i)|i,f>,
    omega' = sum_i |xi'_i><xi'_i|.                      (4)

Each summand is the outer product of the displayed vector. Since A_i B_i=S s_i, sum_i A_i B_i=S^2 and
sum_i(A_i+B_i)=1-2S. The Bob partial transpose is the disjoint sum
of its nonnegative cross diagonal and the off-diagonal star
between |ff> and sum_i sqrt(A_i B_i)|ii>. The latter has
eigenvalues +/-S (others zero). Consequently,

    ||(omega')^Gamma||_1 = 1-2S+2S=1.                    (5)

This exact normalization, not an asymptotic approximation, gives
the companion Rains comparator and distillation converse.

For any N, a local pair of type vectors t=(k,l) counts the
nonflag labels on Alice and Bob. Let P_t=P_A(k) tensor P_B(l)
be the product of the real diagonal local type projections.
These orthogonal projectors sum to identity, including all
possible local words. There are at most D_N=(N+1)^(2m) types.
Write X_t=P_t omega^tensorN P_t, p_t=Tr X_t, so sum p_t=1.

The state (4) is obtained from (1) by local positive diagonal
filters, with flag entries one, Alice label i factor
sqrt(B_i/b_i) if b_i>0, Bob label factor sqrt(A_i/alpha_i)
if alpha_i>0; use factor one when its original probability is
zero. Therefore, for every type t, exactly as arbitrary matrices,

    P_t omega'^tensorN P_t = g_t X_t,
    g_t=prod_i (B_i/b_i)^{k_i}(A_i/alpha_i)^{l_i}>0,       (6)

using factor one for zero-probability categories. Positive-mass
types have zero count in these categories. The type-projected
tilted PT norm is at most one: partial transpose commutes with
compression by the real local product projector, and projection
is trace-norm contractive on Hermitian matrices. From (5),(6),

    ||X_t^Gamma||_1 <= exp(sum_i k_i d_i^B+l_i d_i^A),
    d_i^A=ln(alpha_i/A_i), d_i^B=ln(b_i/B_i),              (7)

with zero terms defined as above. All d_i are nonnegative.

The actual diagonal of omega^tensorN is the independently
sampled word probability on the 2m cross categories of weights
alpha_i,b_i. The exact moment of each count is
(1+p(e^s-1))^N for category probability p. For |s|<=1,
ln(1+p(e^s-1))<=p s+s^2, by ln(1+u)<=u and the exponential
series remainder bound. Exponential Markov with h=min(delta/2,1/2)
on both signs proves

    sum_{t: any |k_i-N b_i|>delta N or
                  |l_i-N alpha_i|>delta N} p_t
      <= 4m exp(-h delta N/2).                           (8)

This is an ordinary product output distribution; no independence
is assumed about arbitrary operations subsequently performed.

## 3. Full proof of Theorem A

### Converse

The positive Gram-matrix Cauchy–Schwarz inequality gives
omega^tensorN <= D_N sum_t X_t (local pinching).
Let Lambda be any admissible completely PPT-preserving CPTP map.
It preserves positive order, and its transpose conjugate is CPTP,
so for every unnormalized positive X_t the output overlap obeys

    Tr(Phi_K Lambda(X_t))
        <= min(p_t, ||X_t^Gamma||_1 / K),                 (9)

by trace preservation and norm-one swap K Phi_K^Gamma.
Trace-norm contraction of the CP TP transpose conjugate on
Hermitian operators follows directly by decomposing a Hermitian
operator into its positive minus negative parts.

Write L=sum_i(d_i^A+d_i^B). Choose delta=eta/[2(1+L)], h as
in (8). Typical types satisfy, by (7),

    ln ||X_t^Gamma||_1 <= N(D+delta L) <= N(D+eta/2).

The zero block needs no logarithm. For K>=exp(N(D+eta)), each
typical block overlap in (9) is at most exp(-N eta/2);
the total bad block overlap is at most (8).
The pinching loss gives uniformly over all PPT maps

    F_N(K) <= D_N^2 exp(-N eta/2)
               +4m D_N exp(-h delta N/2).                (10)

This is the required exponential-up-to-polynomial strong
converse, including arbitrary finite free ancillary systems.

### Achievability

Set y_i=sqrt(s_i/S), so sum y_i^2=1 and 0<=y_i<=1.
On one-copy actual cross-pair supports, let

    W=sum_i [P_fi+P_if+y_i(|fi><if|+|if><fi|)].

Each block has eigenvalues 1+/-y_i, so W>=0.
W^Gamma is the cross projector plus
|ff><Y|+|Y><ff| with unit Y=sum_i y_i |ii>.
Therefore ||W^Gamma||_infty=1.

For type t=(k,l) put

    L_t=prod_i sum_{j=0}^{min(k_i,l_i)}
                    choose(k_i,j) choose(l_i,j) y_i^(2j),
    E_t=P_t W^tensorN P_t / L_t.                        (11)

The exact type-row argument proved for the adaptive channel
theorem applies without change to this arbitrary pair state:
fix the tuple of labels across the N positions. Orientations
with the given local type have k_i occurrences of label i on
Alice's side and l_i on Bob's. A neighbor differs by j flips
each way for label i. Thus its row count is precisely L_t,
independent of row and label tuple. The compression is positive
and real symmetric nonnegative. Its row bound gives
0<=E_t<=P_t; the uniform orientation vector has row eigenvalue.
Every actual amplitude in that tuple and local type is
prod_i (sqrt b_i)^k_i (sqrt alpha_i)^l_i, independent of
orientation, so exactly Tr(E_t X_t)=p_t.
Finally the type compression commutes with partial transpose
and hence -P_t/L_t<=E_t^Gamma<=P_t/L_t.

For any set good of types with L_t>=K, E=sum_{t in good} E_t
is a single physical effect satisfying 0<=E<=I and
-I/K<=E^Gamma<=I/K. This uses the mutually orthogonal product
type projectors, not triangle-inequality loss of their count.
For K>=2 the usual isotropic map

    Lambda_E(X)=Tr(EX) Phi_K
             +Tr((I-E)X)(I-Phi_K)/(K^2-1)

is CPTP and completely PPT-preserving: its transpose conjugate
is measure-prepare with prepared symmetric/antisymmetric
projectors (I+/-swap)/2 and PSD effects
(I+/-K E^Gamma)/(K(K+/-1)), respectively. This is the standard
Rains isotropic construction, not a new prior claim.
Its output overlap on omega^tensorN is exactly sum_{good}p_t.

For every active i, choose j_i=floor(N s_i) in (11).
The strict margins 0<s_i<min(alpha_i,b_i) make this feasible
on every sufficiently typical large-N type. Inactive i have
s_i=y_i=j_i=0. The elementary binomial inequality
choose(n,j)>=exp(J(n,j))/(n+1), proved by the maximum of
the binomial probability distribution at its mean integer j,
gives on each valid positive-mass type

    log L_t >= sum_i [J(k_i,j_i)+J(l_i,j_i)
                       +j_i ln(y_i^2)] -2m ln(N+1).

Continuity and positive homogeneity of J, finiteness of the
index set, and floors give a uniform lower limit on the
typical normalized logarithm of L_t:

    sum_i [J(alpha_i,s_i)+J(b_i,s_i)+s_i ln(s_i/S)].

Zero terms contribute zero. For an active index, A_i B_i=S s_i
implies (expand J and cancel)

    J(alpha_i,s_i)+J(b_i,s_i)+s_i ln(s_i/S)
      =alpha_i ln(alpha_i/A_i)+b_i ln(b_i/B_i).           (12)

Inactive labels satisfy the same equality with zero contributions.
Thus the typical log row/N is at least D-eta for sufficiently
small fixed tolerance and sufficiently large N. Take K<=exp(N(D-eta))
and good all these types. Their total mass tends to one exponentially
by (8), proving the matching achievability. Floors of target dimensions
do not affect asymptotic rates. No numerical optimization is needed.

## 4. Full proof of Theorem B: regularized ordinary Rains

Let rho_N=omega^tensorN, rhoBar_N=sum_t P_t rho_N P_t, and

    sigma_N=sum_t P_t omega'^tensorN P_t.

Then sigma_N>=0 and ||sigma_N^Gamma||_1<=1 because the local
projective pinching commutes with Gamma and is CPTP. It is a
valid Rains comparator. By (6) its type blocks are g_t times
the blocks of rhoBar_N, and all g_t>0. Hence their supports
agree, and the pinching order also shows supp rho_N lies
in this support. On the block diagonal matrices,

    D_Umegaki(rhoBar_N || sigma_N)
       = sum_t p_t (-ln g_t)= N D,                      (13)

using the exact iid first moments of k_i,l_i. Since ln sigma_N
is block diagonal, the unpinched relative entropy differs by
the entropy increase of rho_N under pinching:

    D_Umegaki(rho_N||sigma_N)
       =N D + S(rhoBar_N)-S(rho_N) <= N D+ln D_N.         (14)

The last bound follows, for example, from rho_N<=D_N rhoBar_N,
operator monotonicity of log on their support (or the unitary
mixture implementation of pinching), since
D_Umegaki(rho_N||rhoBar_N)=S(rhoBar_N)-S(rho_N).
Thus limsup R(rho_N)/N<=D.

A short lower argument is explicit. For every normalized rho_N
and any Rains comparator sigma, any PPT distillation map Lambda
takes sigma to another positive operator of PT norm<=1, since
its transpose conjugate is CP TP. The binary measurement
{Phi_K,I-Phi_K} applied to the image of sigma has first
probability <=1/K (norm-one swap), and second <=1 (trace<=1).
For the image of rho_N denote the overlap F. Data processing
of Umegaki relative entropy, retaining the comparator's
subnormalization (normalize first, then subtract ln Tr sigma),
proves

    D_Umegaki(rho_N||sigma)>=F ln K-h_2(F),

where h_2 is binary entropy in natural units. The achieving
protocols of Section 3 have F->1 and (ln K)/N arbitrarily
close below D, so liminf R(rho_N)/N>=D. This also gives a
self-contained proof of the needed regularized Rains converse
for these states. Convention agrees with Wang–Duan Eq(1).

If alpha_i=b_i, then A_i=B_i and omega' is diagonal in the
same orthogonal normalized vectors (|fi>+|if>)/sqrt2 as omega.
Consequently D_Umegaki(omega||omega')=D and the tensor-power
comparator has the exact upper R(omega^tensorN)<=N D for
every N. The newly established regularized equality and
subadditivity (tensor products of Rains comparators remain
feasible, and relative entropy is additive) imply the matching
lower at each N: any smaller value at one block length would
yield a smaller regularized value on its multiples. Therefore
the whole balanced family has additive Rains quantity, not
only the uniform rank-two case.

## 5. Full proof of Theorem C: cost under PPT and LOCC

### A support-projector obstruction for arbitrary PPT dilution

Let P=sum_i |v_i><v_i|, v_i=(|fi>+|if>)/sqrt2, and let
d=sum_i |ii> (unnormalized). Let Xcross be the projector onto
all cross pairs, and define

    Y=(Xcross+|ff><ff|+|d><d|)/2.                        (15)

This explicit all-m generalization of Wang–Duan's 2017 support
certificate satisfies
    Y-P^Gamma=|ff-d><ff-d|/2 >=0,
    Y+P^Gamma=Xcross+|ff+d><ff+d|/2 >=0.
Moreover
    Y^Gamma=(Xcross+|ff><ff|+F_labels)/2,
where F_labels is the swap on the nonflag label-label subspace.
The three operators have orthogonal supports, so
||Y^Gamma||_infty=1/2. Tensoring the two positive inequalities
gives +/- (P^Gamma)^tensorN <= Y^tensorN: expand the sum
of products of Y+P^Gamma and Y-P^Gamma with even or odd
numbers of minus factors.

Now fix a physically valid cross type t=(k,l), with n_i=k_i+l_i
and sum n_i=N. For a tuple of labels of counts n_i, exactly

    d_t=prod_i choose(n_i,k_i) >=1

orientations have type t. Let Q_t be the sum of orthogonal
projectors onto the normalized uniform orientation superpositions
for all label tuples with those counts. The different tuples
have disjoint basis support. Directly expanding the balanced
support projector on the cross words gives

    P_t P^tensorN P_t = d_t/2^N Q_t.                    (16)

If no cross word has the indicated type, set Q_t=0 and omit
the type; this causes no change to the actual state.
The actual compressed density P_t rho_N P_t is supported in
Q_t because its amplitude is constant within each fixed tuple
and type, even when some original probabilities vanish.

Define Y_t=(2^N/d_t) P_t Y^tensorN P_t. The product projection
is real diagonal, so it commutes with Gamma compression.
Equation (16) and the tensor inequalities prove

    -Y_t <= Q_t^Gamma <= Y_t,
    ||Y_t^Gamma||_infty <= 1/d_t.                        (17)

For every normalized PPT state sigma on the N-copy bipartition,
sigma^Gamma>=0, hence

    Tr(Q_t sigma)=Tr(Q_t^Gamma sigma^Gamma)
      <= Tr(Y_t sigma^Gamma)=Tr(Y_t^Gamma sigma)
      <= 1/d_t.                                         (18)

This crucial inequality uses a support projector on the actual
orientation superposition, not a diagonal occupation proxy.

On typical types in the iid sense of (8), the binomial lower
bound and continuity/homogeneity of J give
    (ln d_t)/N >= sum_i J((k_i+l_i)/N,k_i/N)
                       - m ln(N+1)/N >= C-eta
for sufficiently small fixed type tolerance and all sufficiently
large N. (For valid types n_i<=N; zero-probability categories
are harmless at the entropy boundary.) Let Q=sum_{typical}Q_t,
an actual projector because distinct local type supports are
orthogonal. Then

    Tr(Q rho_N)=sum_{typical}p_t -> 1,
    Tr(Q sigma)<=D_N exp(-N(C-eta)) for every PPT sigma.  (19)

Now take any PPT dilution map Lambda from Phi_K. There is
a separable state tau_K=(1/K)sum_{a=1}^K |aa><aa| with
Phi_K <= K tau_K. Since Lambda is CP and maps normalized
PPT states to normalized PPT states,

    Tr(Q Lambda(Phi_K))
      <= K Tr(Q Lambda(tau_K))
      <= K D_N exp(-N(C-eta)).                           (20)

If K<=exp(N(C-2 eta)), the right side tends to zero, while
the target acceptance in (19) tends to one. By the operational
trace-distance test inequality, the output's half trace norm
distance from rho_N tends to one. This proves the full strong
converse and lower bound on approximate PPT entanglement cost.
The all-zero-entanglement case C=0 cannot have strictly negative
cost because K>=1. No assumption about exact cost or additivity
of any proposed SDP cost measure is needed.

### Achievability by an explicit LOCC dilution

Let p_i=alpha_i+b_i. On p_i>0 let psi_i=xi_i/sqrt(p_i).
The target rho_N is the mixture over independently sampled
label words f=(i_1,...,i_N) with probabilities prod p_{i_j}
of the pure products psi_f=tensor_j psi_{i_j}.
Alice can sample the labels and send the sequence classically
to Bob; this is LOCC. For a fixed word f, psi_f has Schmidt
probabilities given by independent binary orientation probabilities
alpha_i/p_i and b_i/p_i at each position. Distinct orientations
of a fixed label tuple are distinct computational strings on
both local sides, so this really is a Schmidt decomposition.

Let Z_j be minus the log of the sampled nonzero orientation
probability at position j in this conditional Schmidt law.
Since the alphabet and the fixed nonzero probabilities are
finite, all Z_j are bounded uniformly over label words.
A deterministic category of probability one gives Z_j=0.
The conditional means are h_2(b_i/p_i). On every sufficiently
typical label word f, their average is within any prescribed
small tolerance of C=sum_i p_i h_2(b_i/p_i).
By independence of orientations within the pure Schmidt law
and Chebyshev (or Hoeffding), uniformly on typical label words,
the total probability of orientations satisfying

    -ln(probability) <= N(C+eta/2)

tends to one. The number of these orientations is at most
exp(N(C+eta/2)), as each has at least the reciprocal probability.
Truncate the pure state to these Schmidt vectors and renormalize.
Its Schmidt rank is at most this number and the squared pure
overlap with psi_f is the retained probability, tending to one
uniformly. Consequently its trace distance tends to zero.

From Phi_K with K=ceil(exp(N(C+eta))), any pure target Schmidt
rank <=K is reachable exactly by LOCC. For completeness, pad its
Schmidt probability vector lambda to length K. Alice performs
the diagonal measurement with K cyclic-shift Kraus operators
M_s=diag(sqrt(lambda_{j+s})); their squares sum to I.
Every outcome s has probability 1/K on Phi_K, and both parties
cyclically relabel their correlated basis indices to obtain
the desired Schmidt vector. Then map its occupied Schmidt support
isometrically into the target Schmidt bases; extend each local map
to a CPTP map by replacing its unused complementary subspace.
This gives a direct proof, not an
assumed rate formula for pure-state dilution.

On a typical label word use this exact conversion to the
truncated pure product, and otherwise prepare any local product.
Atypical label mass tends to zero, and the average trace-distance
error on typical words tends to zero. Convexity of trace distance
shows the resulting mixed output converges to rho_N. Thus the
LOCC cost is at most C, while (20) makes the PPT cost at least C.
Since every LOCC map is PPT-preserving, both equal C. The ceiling
does not affect the achievable rate. This proves Theorem C.

## 6. Exact irreversibility and known cases

For any active label, define s_i^0=alpha_i b_i/(alpha_i+b_i).
The summand D_i(s) in (3) is strictly increasing for
0<=s<min(alpha_i,b_i) and
    D_i(s_i^0)=J(alpha_i+b_i,b_i)=C_i.
If there is exactly one active label, S=s_i, so the equation
S s_i=(alpha_i-s_i)(b_i-s_i) reduces to s_i=s_i^0 and D=C.
With at least two active labels, every active s_i satisfies S>s_i,
hence
    s_i^2<(alpha_i-s_i)(b_i-s_i)
        =alpha_i b_i-(alpha_i+b_i)s_i+s_i^2,
so s_i<s_i^0, making its D_i<C_i. Inactive terms in both sums
are zero. Thus E_D,PPT < E_C,PPT = E_C,LOCC exactly when
at least two branches are entangled. No claim of LOCC distillation
equality with PPT distillation in the irreversible cases.

Balanced alpha_i=b_i=p_i/2 gives C=ln2 for every normalized p,
and the exact PPT-distillation/Rains rate determined by (2),(3).
In fact any density supported on the balanced span P (including
coherence between labels) can be diagonalized within that span
by applying the same unitary on the nonflag label subspace of both
parties. Indeed a vector |f,u>+|u,f> transforms by that common unitary.
Thus the balanced statement applies to arbitrary such density
operators, with p the nonzero eigenvalues, not only a chosen
diagonal mixture. The antisymmetric sign convention is local-unitary
equivalent. This includes every rank-two state supported on the
3x3 antisymmetric subspace: a common local unitary on two
qutrits induces the exterior-square action on its 3-dimensional
antisymmetric representation; up to a scalar this realizes all
unitaries there since exterior-square U is det(U) times conjugate U.
Any rank-two spectral basis can therefore be sent to the two
flag-sharing antisymmetric vectors in Wang–Duan Eq(11).
The case p=(1/2,1/2) recovers their exact Proposition 3.
For all-m uniform p, (2) gives D=ln(1+1/sqrt(m)).
For a single pure Schmidt-two state, the formula reduces to
the standard pure entropy.

Wang–Duan's asymmetric family rho^(a), equal weights on
sqrt(a)|01>-sqrt(1-a)|10> and
sqrt(a)|02>-sqrt(1-a)|20>, corresponds to
alpha_1=alpha_2=a/2, b_1=b_2=(1-a)/2.
Their proof of irreversibility on 0.42<=a<=0.5 used a
logarithmic-negativity upper and support lower. These exact
formulas determine D and C for every a in [0,1], and show
strict irreversibility over the entire nontrivial interval (0,1).
This is a mathematical candidate extending the older prior result,
not a claim to have resolved the general irreversibility question
already settled by those authors.

## 7. Source credit and priority limits

- X. Wang and R. Duan, Irreversibility of asymptotic entanglement
  manipulation under quantum operations completely preserving
  positivity of partial transpose, arXiv:1606.09421v3,
  https://arxiv.org/pdf/1606.09421v3, PRL119 180506 (2017),
  doi:10.1103/PhysRevLett.119.180506. Actual p.4 Proposition 3 /
  Eq(7)–(10) is the exact uniform rank-two result. Their p.4–5
  Eq(11) and rho^(a) paragraphs prove general irreversibility via
  an upper and a lower bound, not the exact nonuniform formulas.
  Eq(1)–(4) and Proposition 1 give the Rains and support definitions
  and lower bounds. Our cost proof uses the exact generalized
  support certificate (15), then local-type compression; the
  latter removes the worst-Schmidt-probability loss.
- E. M. Rains, A semidefinite program for distillable entanglement,
  quant-ph/0008047; D. Leung and W. Matthews, arXiv:1406.7142;
  L. Lami, On PPT entanglement distillation, arXiv:2610.12454v1,
  2026: prior PPT distillation model, isotropic test and recent
  regularized characterization and counterexample to general
  equality with regularized Rains. We show equality only for
  the specific cross state family by constructing actual comparator
  and achieving test, not a contradiction to Lami's Werner gap.
- F. Leditzky et al., arXiv:2202.08380v2, source family whose
  actual prepared outputs have form (1), and the separate
  full adaptive channel-capacity proof with fresh 38-module
  Lean replay. The state theorem's local-type row test is
  a direct reuse of that established mathematical mechanism.

Targeted searches of the prior rank-two antisymmetric literature
found the exact uniform case, bounds/irreversibility for the
asymmetric cases, and exact-cost literature, but did not locate
the specific general state formulas (2),(3), the regularized
Rains equality, or the general approximate-cost type witness.
This is not an exhaustive priority claim. In particular, no use
is made of purported general additivity of any exact-cost SDP.
No claim to solve the unrestricted spin alignment or unassisted
platypus capacity. Await independent audit and separate full
kernel verification before any public presentation.
