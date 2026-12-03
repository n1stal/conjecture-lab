# Independent mathematical and source audit — all-profile Platypus PPT-P capacity

UTC 2026-12-03. Exact candidate audited:
`PLATYPUS-ALL-PROFILE-PPT-CAPACITY-20261203.md`,
SHA-256 7ca09d0205566c42d1fe4339a4c30773d50efd0d0da5c08be8287153edc8cf4c.

**PASS mathematically.** I rederived the CP split, uniform coherent-count
postselection and exact tilted amplitudes, adaptive concentration,
row-sum effect, PPT conjugation, and rate-matching entropy identities.
I found no blocker. Scope is the adaptive *completely PPT-preserving*
assisted vanishing-error quantum capacity and strong-converse threshold;
it is not unassisted or LOCC-only capacity, ordinary PPT-preserving
assistance without complete positivity, exact nonuniform finite-use or
zero-error capacity, or source spin-alignment conjecture. No Lean
endpoint or human peer review is claimed by this audit.

## Primary source fidelity

I independently checked the original Leditzky–Leung–Siddhu–Smith–Smolin
arXiv:2202.08380v2, section 3.3, Eq.(30), at
https://arxiv.org/html/2202.08380v2#S3.SS3 .
Its actual general O isometry is obtained by independent relabelings
of input flag 0, output flag d-1 and labels i-1, along with removal of
the amplitudes' phases via output diagonal unitaries. Setting
m=d-1 and q_i=|mu_i|^2 gives precisely the manuscript's K_i, including
the qutrit and uniform source families and the m=1 unitary endpoint.
The separately parameterized W family in §10 is not included.

I independently checked Berta–Wilde arXiv:1709.04907v2,
https://arxiv.org/pdf/1709.04907v2 , Fig.1 p3 and §2 p6 (PDF pp3,6).
Their protocol interleaves every channel use with PPT-P channels to
produce approximate maximally entangled registers. Their PPT-P
condition is exactly that conjugating the CPTP map by input/output
Bob transposes gives another quantum channel. Thus the manuscript's
complete PPT-P model is the actual standard model, not a proxy.
The teleportation equivalence uses available classical communication,
not a hidden free entanglement source.

The manuscript properly distinguishes already known symmetric
m=2 resources and the actual unassisted original capacity question.
This is not an independent exhaustive novelty search.

## Scalar root and tilted completely-positive decomposition

For positive q_i and 0<lambda<qmax, T=sum(q_i-lambda)_+ is positive,
strictly decreasing and continuous. lambda/T strictly increases from
zero to infinity. The RHS sum q_i log(q_i/lambda) on q_i>lambda
strictly decreases continuously from infinity to zero. Unique root.
At this root, z_i=min(lambda/T,q_i/T), so
T(1+sum z_i)=T+sum min(lambda,q_i)=1.
c_i=log(q_i/(T z_i)) is nonnegative and vanishes precisely on
q_i<=lambda. Its q-weighted sum is the root value R, while
log(1+z_i)<=R with equality on every active q_i>lambda.

Direct evaluation of the tilted Kraus operators gives diagonal map
D and only flag-label cross entries after output transpose.
The difference (Ad_L-Ad_{ZL})/2 preserves exactly these cross terms
with coefficient sqrt(u_i v_i); every other entry cancels.
The sum P+Q is CPTP: sum u_i+tau=1 at the flag and
v_i+u_i v_i/tau=v_i(1+z_i)=1 at each label. Thus on arbitrary
tensor references an H=A-B positive decomposition is transformed
into two positive terms with no increased trace sum. This is a
complete contraction bound even though M_z itself is not TP.
Old Bob registers are already transposed; transferring a single
Alice input to Bob inserts precisely the new-output transpose.
Every interleaving's conjugated map is CP/TP and every final local
count projection gives a conjugated CP trace-nonincreasing map.
An initial PPT state starts with decomposition budget1. Therefore
all conditioned tilted output PT norms are bounded by1, with no
hidden assumptions on the reference dimensions or adaptive memory.

## Coherent local counters: exact proof, not a measured-input assumption

For any fixed sequence of free-map Kraus choices, expanding each
channel Kraus into its two matrix-unit terms gives a finite sum of
vector amplitudes. The controlled increments append a classical-
basis count string to each amplitude without affecting any of the
old-register operators, because the counters are retained and all
free interleavings ignore them. This remains true in the presence of
arbitrary feedback or outcomes represented in the original registers.
Discarding systems is covered by the ordinary Kraus representation;
no assumption of a pure initial PPT state is needed.

The uniform counter bra has constant amplitude D_N^(-1/2) on every
string, so it exactly recovers each original vector trajectory
with that scalar factor. Summing their projectors gives
rho=D_N <+|rho_tilde|+>. The PSD pinching bound with D_N blocks,
followed by this positive compression, gives exactly
rho<=D_N sum_t rho_t. I checked the factor by explicit calculation:
D_N from postselection times D_N from pinching times 1/D_N
from the diagonal block overlaps. Count outcomes partition all
history amplitudes and every send contributes exactly one count
at either Alice or Bob, so sum l_i=N-sum k_i holds on support.

The input filter scales only a label i->flag branch by sqrt(v_i),
and output filter only a flag->label i branch by sqrt(u_i/q_i).
Consequently every amplitude with fixed (k,l) has identical scalar
factor; its outer product inherits the product of the squared
factors, even when multiple histories in that branch interfere.
This proves (5) for arbitrary target operators and the PT norm
budget (6) by positive division.

Likewise the exponential q' tilt keeps all other branches unchanged
and contributes exp(h l_i) times normalization for each of the
k_f flag sends. The tilted channel is TP, so its complete final
counter measurement has mass1. This proves the exact moment identity
(7), with no stochastic conditional independence claim. The log
Bernoulli mgf has second derivative variance <=1/4, hence the
two-sided bound q_i h+h^2/8. At h=±4delta, the event exponent
is at least 4delta^2 N-(16delta^2/8)k_f>=2delta^2 N.
Finite union gives (8), uniformly in all original protocols.

At typical counts, log(6)≤N R+N delta sum c_i since
k_f+sum k_i=N and sum q_i c_i=R. For PSD target X,
maximally-entangled overlap≤Tr X and ≤||X^Gamma||_1/K
by the swap norm. For K>=exp(N(R+eta)), the given delta
makes typical overlap ≤exp(-N eta/2). Summing at most D_N
outcomes and multiplying the pinching loss yields D_N^2;
atypical overlap bounded by tail mass gives exactly (9).
D_N polynomial for fixed profile, so this is an actual uniform
strong converse.

## Achievability and rate matching

The chosen a, b_i, s_i, S, y_i are nonnegative, a>0, a+sum b=1,
S=aT>0 and sum y_i^2=1. On active indices s_i/b_i=x/(1+x)
and r_i=aq_i-s_i=aT z_i; strict margins 0<s_i<min(b_i,aq_i)
hold. On inactive indices b_i=s_i=y_i=0.

The actual output resource for one send is sum_i projectors of
xi_i=sqrt(aq_i)|f,i>+sqrt(b_i)|i,f>. For fixed local count pair
and label tuple, all compatible orientations have the very
same amplitude product. Their number is prod_i binom(n_i,k_i),
also independent of the order of the tuple, so conditional
output is the claimed uniform mixture over orthogonal normalized
orientation vectors. Its probability law is obtained from diagonal
entries of omega^tensor N, exactly the multinomial count law.
This use of classical concentration is legitimate for this explicit
iid scheme and distinct from the adaptive converse.

The one-copy B is PSD with eigenvalues 1±y_i on each cross block.
Its actual Bob transpose has identity on cross positions and
offdiagonal unit coefficient between ff and Y=sum_i y_i|ii>.
Those three supports are orthogonal and Y normalized, so ||B^Gamma||=1.
Real local type projectors preserve PT compression according to
(P_A⊗P_B X P_A⊗P_B)^Gamma=(P_A⊗P_B^T)X^Gamma(P_A⊗P_B^T).
Compressed B^tensor N has independent blocks for label tuples.
Each orientation with k_i of one type and l_i of the other has
exactly binom(k_i,j)binom(l_i,j) neighbors differing at j
positions each way, weighted y_i^(2j). Multiplication over labels
gives the same row sum L for every block and every row. Since the
matrix is Hermitian PSD with nonnegative entries, all eigenvalues
lie in [0,L], and uniform orientation vectors have eigenvalue L.
Thus W=compression/L is a genuine effect with acceptance1 and
||W^Gamma||≤1/L. No proxy for the full state space is used.

I explicitly expanded the proposed isotropic distillation map
after both partial transposes. On swap's + eigenspace the output
coefficient effect is (I+K E^Gamma)/(K(K+1)), and on its
- eigenspace it is (I-K E^Gamma)/(K(K-1)).
Both are PSD from the norm bound, so the conjugated map is CP,
not merely positive on no-reference inputs. Original map is CPTP.
For K≤L the accepted conditional state gives exact normalized
Phi_K; K=1 separately trivial.

The binomial lower type estimate is elementary (the mode at
parameter j/n has probability≥1/(n+1)); fixed positive active
margins permit j_i=floor(N s_i) on every sufficiently close
typical type. Inactive choices j_i=0 avoid log0. The contribution
2s_i log(y_i)=s_i log(s_i/S). I recalculated the entropy identity:
b_i log(1+z_i)=b_i h(s_i/b_i)+s_i log z_i for active, zero
otherwise; a log(1+sum z)=a H((r_i/a),S/a)+sum r_i log z_i.
Using r_i+s_i=aq_i, all log z_i terms cancel against
a sum q_i log(q_i/z_i). The surviving categorical expression
a H((r_i/a),S/a)+a sum q_i log q_i
equals -sum r_i log r_i-S log S+sum aq_i log(aq_i), namely
sum aq_i h(s_i/(aq_i))-S H((s_i/S)). This exactly matches
(11), not an uncontrolled saddle approximation. The finite number
of type errors vanish uniformly. For each desired rate <R, sufficiently
small fixed tolerances give L≥floor(exp(N rate)) on a set of
probability tending to1; the other outcomes use valid PPT maps.
Hence the lower capacity and upper strong-converse threshold
coincide for the actual unrestricted adaptive model.

## Zero profile and edge cases

Kraus terms for zero q_i contain only the label-to-flag component,
hence offdiagonals between inactive and other input labels vanish,
and the inactive diagonal block is mapped by its trace to P_f.
A local CPTP operation retaining the active+flag block and
replacing the inactive block by any active-label projector times
its trace gives the exact reduced channel after output embedding.
The reverse is just input restriction. Equality of linear maps
ensures both direction simulations also hold with every reference.

For uniform q=1/m, λ/(1-mλ)=x and root equation becomes
log(1+x)=log(1+1/(mx)), giving x=1/sqrt(m) and the stated
λ=1/[m(1+x)]. m=1 is unitary and gives 1 bit/use quantum.
No assertion of nonuniform zero-error capacity is required.

## Conclusion

All finite-dimensional, asymptotic and physical assumptions in
the exact all-profile manuscript are accounted for. It makes a
new exact assisted-capacity theorem distinct from the older
unassisted conjecture and prior symmetric/rate examples, conditional
only on the ordinary definitions of the standard model. No
mathematical flaw found. A separate strict all-profile formalization
and source/priority review remain required for public proof status.
