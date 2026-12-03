# Exact asymptotic adaptive PPT-preserving-assisted quantum capacity of the general platypus channel

3 December 2026 UTC. **Complete mathematical candidate**, self-audited,
awaiting independent mathematical and source audit; no Lean endpoint
for this all-profile extension yet. The strict all-m uniform finite-use
theorem is separate and preserved. This concerns complete PPT-preserving
assistance, not ordinary unassisted or LOCC-only capacity. For nonuniform
profiles the result below is the vanishing-error capacity and strong
converse threshold, **not** a zero-error capacity formula.

## 1. Exact source and statement

The general O channel (Leditzky, Leung, Siddhu, Smith, Smolin,
arXiv:2202.08380v2 §3.3 Eq(30), IEEE TIT 69 (2023), 3825–3849,
doi:10.1109/TIT.2023.3245985) has a flag f and labels i=1,...,m,
m≥1. The source isometry is, after relabeling input and output bases,
  V|f> = Σ_i √q_i |i>_B|i>_E,
  V|i> = |f>_B|i>_E,
where q_i≥0, Σq_i=1; phases of coefficients can be absorbed by local
basis and environment phase choices, as in the source. Thus the actual
Kraus operators are K_i=√q_i E_{if}+E_{fi}. The dimension is m+1 input
and output, environment m. Eq(20) is qutrit q=(s,1-s); Eq(120)
is the uniform symmetric subfamily.

Use the standard adaptive completely PPT-preserving model of
Berta–Wilde (arXiv:1709.04907v2, NJP 20 (2018) 053044). Start from
arbitrary finite PPT density matrices across Alice:Bob; each free
interleaving may be an arbitrary CPTP map Λ for which Γ_out Λ Γ_in
is completely positive (and hence TP). Each forward use moves one
Alice input through the actual channel to Bob. Arbitrary ancillas,
classical outcomes and feedback are allowed within these maps.
Let F_N(K) be the supremal overlap with normalized maximally entangled
Φ_K at the final K×K cut using exactly N sends.

Remove zero q_i for the scalar formula (see §6 for exact simulation).
For positive q, define for 0<λ<q_max
  T(λ)=Σ_i(q_i−λ)_+.
There is a unique λ satisfying
  ln(1+λ/T(λ)) = Σ_{q_i>λ} q_i ln(q_i/λ).                 (1)
Set T=T(λ), x=λ/T, R=ln(1+x). All log units in the proof are natural.
**Theorem.** For every R'<R, K_N=floor(exp(N R')) (or K_N=1 when
trivial) admits protocols with F_N(K_N)→1. For every R'>R, every
adaptive protocol with K_N≥exp(NR') has overlap tending to zero
exponentially up to a fixed polynomial factor. Thus the completely
PPT-preserving-assisted quantum capacity and its strong-converse
threshold are both R/ln2 qubits/use. In particular no adaptive
improvement over the optimal iid input plus joint PPT distillation is
needed. This uses the usual equivalence with entanglement transmission
via permitted classical communication and teleportation; the precise
fidelity model is above.

Existence and uniqueness: λ/T(λ) is continuous strictly increasing
from 0 to +∞, since T is positive strictly decreasing up to q_max.
The right side of (1) is continuous strictly decreasing from +∞ to 0.
At a threshold λ=q_i the term joins continuously. Thus exactly one
intersection. Define fixed positive
  z_i=min(x,q_i/T),    c_i=ln(q_i/(T z_i))≥0.
Then T+Σ_i min(q_i,λ)=1, so
  T=1/(1+Σ_i z_i),
  Σ_i q_i c_i=R,                 ln(1+z_i)≤R,
with equality for every index q_i>λ (also possible at equality).
These simple identities are the whole converse optimization; no
unproved minimax or numerical optimization is used.

## 2. A trace-budget contraction for a tilted *actual* channel

For arbitrary positive z_i let τ=1/(1+Σz_i),
  u_i=τ z_i,  v_i=1/(1+z_i).
Define the CP, generally non-TP map M_z with Kraus
  K_i^z=√u_i E_{if}+√v_i E_{fi}.
It is obtained from the actual M_q by local positive diagonal
filters D_in, D_out (on the input and output, respectively):
D_in has flag1 and label i entry √v_i;
D_out has flag1 and label i entry √(u_i/q_i).
Thus M_z=Ad_{D_out} ◦ M_q ◦ Ad_{D_in} as linear maps on all
complex matrices.

Let Z=diag(1,-1,...,-1) and
L=diag(√τ, √(u_i v_i/τ)) on the common label space. Let D_z be the
CP diagonal map
  D_z(X)= X_ff Σ_i u_i P_i + (Σ_i v_i X_ii) P_f.
Direct entry evaluation, including flag-label offdiagonals, gives
  T_B∘M_z = P_z−Q_z,
  P_z=D_z+(1/2)Ad_L,    Q_z=(1/2)Ad_{ZL}.                  (2)
Both summands are CP. Their sum is trace preserving: the flag trace
scale is Σu_i+τ=1 and label i trace scale is v_i+u_i v_i/τ=1.
Importantly this is an all-ancilla statement. For any positive
decomposition H=A−B across an arbitrary reference tensor the input,
the amplified (2) has positive parts
  (id⊗P_z)(A)+(id⊗Q_z)(B),
  (id⊗P_z)(B)+(id⊗Q_z)(A),
whose trace sum equals Tr(A+B). In an adaptive protocol, before a
send Bob's old registers are already transposed, and the physical
transfer of the output inserts precisely T_B after the channel.
Thus uses of M_z, despite their not being TP, never increase a
positive-decomposition trace budget for the current cut's partial
transpose. Every interleaved completely PPT-preserving CPTP map
also preserves this upper budget (its conjugate by the two Bob
transposes is CPTP). Initial PPT state has budget1. This remains
true with arbitrary additional local reference registers, including
the counters below. In particular the final tilted protocol output
has ||(ρ^z)^Γ||₁≤1. Local projection onto a counter value and
discarding the counters cannot increase this bound: the corresponding
conjugated map is CP trace-nonincreasing, applied to the same two
positive parts.

## 3. Coherent local counters: exact adaptive reduction and concentration

Fix any particular N-use adaptive protocol; its original final state
on the target cut is ρ. Attach to Alice and Bob independent local
integer counter registers for each nonflag label i, each of size N+1
and initialized at zero. Before each send, Alice applies a controlled
increment of her i counter if the actual input basis label is i
(the flag leaves all unchanged). After the send, Bob similarly
increments his i counter if the actual output label is i. These
are local unitaries (counter shift modulo N+1, no wrap in N uses).
All original free interleavings act on original registers alone,
tensored with identity on the counters; they remain completely
PPT-preserving. The counters are never read or used in adaptive
decisions.

At the end let the counter values k=(k_i) on Alice and l=(l_i)
on Bob be measured in their count bases. Let ρ_{k,l} denote the
unnormalized target density matrix for that outcome, p_{k,l}=Trρ_{k,l}.
There are at most D_N=(N+1)^(2m) outcomes, all positive, with total
mass1. Set k_f=N−Σk_i. For every nonzero outcome,
  Σ_i l_i=k_f,                                             (3)
since each nonzero Kraus component sends f→i or i→f, so exactly
one nonflag label is counted per send.

Two identities require care: the counts were recorded coherently,
not by measuring inputs at each send. They hold for arbitrary
adaptive free maps and all initial states.

**Postselection identity.** With the uniform superposition |+> over
each counter register and their product |+_C>, let ρ_tilde be the
joint final state before reading counters. Exactly
  ρ = D_N <+_C|ρ_tilde|+_C>.
Proof: expand any fixed Kraus trajectory of the initial state and
the free maps and each channel Kraus K_i into its two rank-one
flag/label terms. The added local controlled shifts append the
deterministic pair of cumulative count strings to each resulting
vector amplitude. They do not otherwise modify the amplitude since
all other operations ignore the counters. The uniform bra multiplies
every amplitude by D_N^(-1/2), and summing the amplitudes of each
fixed trajectory recovers the trajectory of the original protocol.
Sum its outer products over the original Kraus trajectories, including
a pure decomposition of an arbitrary mixed initial state. This
argument does not assume any particular entanglement of the initial
pure components; PPT is used only in §2. It also works if classical
adaptive outcomes are retained in an original register, since each
instrument/controlled operation is a linear CPTP map and the counters
do not control it.

Pinching in the D_N count basis satisfies ρ_tilde ≤ D_N Σ_t P_t ρ_tilde P_t
by Cauchy–Schwarz on the positive Gram quadratic form. Applying
the uniform bra to both sides of this PSD inequality gives
  ρ ≤ D_N Σ_{k,l} ρ_{k,l},
and hence for the overlap
  Tr(Φ_K ρ) ≤ D_N Σ_{k,l} Tr(Φ_K ρ_{k,l}).                  (4)
This is only a polynomial loss and is why the counter insertion
does not erroneously restrict an adaptive quantum protocol to
basis-measured inputs.

**Exact tilt identity.** If in the same coherent-counter protocol we
replace each channel use by M_z of §2, all history amplitudes with
the same final (k,l) are multiplied by the same positive scalar:
for each nonflag input i by √v_i, and for each nonflag output i by
√(u_i/q_i). These are exactly the local diagonal filters. Therefore
the unnormalized target state conditioned on the counters is
  ρ^z_{k,l}= [ Π_i v_i^{k_i}(u_i/q_i)^{l_i} ] ρ_{k,l}.      (5)
This follows at the amplitude level for every original Kraus
trajectory before summing, so no classical hidden-history assumption
is used. The free maps, including references and feedback, are
unchanged. Applying §2 to the tilted protocol and its final local
counter projection, then dividing (5), proves
  ||ρ_{k,l}^Γ||₁ ≤ Π_i (1+z_i)^{k_i}(q_i/u_i)^{l_i}.        (6)

**Uniform concentration in every adaptive protocol.** The statistics
of l conditional on k need not be classical multinomial, since
histories with the same counters interfere. Instead use exact
trace-preserving exponential tilts. For fixed label i and h∈R,
replace q by
  q'_j = q_j exp(h 1_{j=i}) / (1−q_i+q_i e^h),
and keep label→flag amplitudes unchanged. This is again an actual
CP/TP channel. By precisely the same amplitude/tilt argument,
on each outcome its mass is p_{k,l} multiplied by
  exp(h l_i−k_f ln(1−q_i+q_i e^h)).
The total probability of its complete final counter measurement
is one, so this moment identity is exact:
  Σ_{k,l} p_{k,l} exp(h l_i−k_f ln(1−q_i+q_i e^h))=1.       (7)
For a Bernoulli parameter q_i,
ln(1−q_i+q_i e^h)≤q_i h+h²/8: the second derivative is a
Bernoulli variance ≤1/4, integrate from zero (both signs).
If l_i−q_i k_f≥δN and h=4δ, the exponent in (7) is ≥2δ²N
using k_f≤N. Similarly h=−4δ proves the opposite tail. Thus
uniformly over all adaptive protocols,
  Σ_{t:some |l_i−q_i k_f|>δN} p_t ≤ 2m exp(−2δ²N).        (8)
No independence of adaptive choices or measurement of individual
channel branches is assumed.

## 4. Full adaptive strong converse

Now choose the fixed z_i from (1). With a=k_f/N and b_i=k_i/N,
a+Σb_i=1. At a typical outcome from (8), use (6) with
u_i=T z_i and c_i=ln(q_i/u_i)≥0:
  (1/N)ln ||ρ_{k,l}^Γ||₁
  ≤ Σ_i b_i ln(1+z_i)+Σ_i (l_i/N)c_i
  ≤ (Σ b_i)R+a Σ_i q_i c_i+δ Σ_i c_i
   = R+δ Σ_i c_i.
For an unnormalized PSD target matrix X,
0≤Tr Φ_K X≤min(Tr X, ||X^Γ||₁/K), since KΦ_K^Γ is the
norm-one swap. Thus if K≥exp(N(R+η)), choose
δ=η/[2(1+Σ c_i)]>0. At typical outcomes each overlap is at
most exp(−Nη/2); at atypical outcomes their sum is at most
the tail probability (8). Combining with the polynomial
pinching loss (4), we obtain the finite uniform converse
  F_N(K) ≤ D_N² exp(−Nη/2)+2m D_N exp(−2δ²N).              (9)
This is a genuine exponential strong converse for all finite
local register dimensions and arbitrary adaptive PPT-P assistance.

## 5. Achieving the exact rate by an iid input and type distillation

The maximizing scalar parameters can be constructed explicitly:
  a=[1+(1+x)T/x]^(−1),
  b_i=a(1+x)(q_i−λ)_+/x,
  s_i=a(q_i−λ)_+,
  S=Σs_i=aT,    y_i=√(s_i/S).
Here a>0, b_i≥0, a+Σb_i=1, ||y||₂=1. On active indices q_i>λ,
0<s_i<min(b_i,a q_i), with s_i/b_i=x/(1+x); on inactive indices
s_i=b_i=y_i=0. Also the residual r_i:=a q_i−s_i=aT z_i,
and Σ r_i=a−S.

Alice prepares the actual pure reference-input vector
  |χ>=√a |f,f>+Σ_i √b_i |i,i>
on each of N uses. The joint output per use is
  ω=Σ_i |ξ_i><ξ_i|,
  ξ_i=√(a q_i)|f,i>+√b_i|i,f>.
The ξ_i have orthogonal supports on the cross pairs. On ω^⊗N,
Alice and Bob now perform local total-label type measurements,
with outcomes k_i (Alice label i) and l_i (Bob label i).
The outcome law is exactly that of multinomial counts of the
2m basis categories of probabilities b_i and a q_i, because
the diagonal probabilities of a tensor product have this law.
Consequently k_i/N→b_i and l_i/N→a q_i in probability with
exponentially decaying fixed-tolerance tails.

For any outcome with positive mass let n_i=k_i+l_i. The normalized
conditional state is uniform mixture over all tuples of labels
(i_1,...,i_N) of type (n_i), each component the normalized uniform
superposition of all orientations in which exactly k_i of the
positions of label i have Alice holding i (Bob f), and l_i have
Bob holding i (Alice f). This is direct: within such a tuple, every
compatible orientation has amplitude
Π_i (√b_i)^{k_i}(√(a q_i))^{l_i}, independent of its order.
Different label tuples are orthogonal, and all have the same
orientation count D=Π_i binom(n_i,k_i), so their conditional weights
are uniform. If a b_i vanishes, positive-mass outcomes have k_i=0;
the conventions 0^0=1 for the empty power and all empty products=1
are used.

On the one-copy cross span define
  C_i= P_{|f,i>}+P_{|i,f>}+
         y_i(|f,i><i,f|+|i,f><f,i|),
  B=Σ_i C_i.
This is PSD since each block has eigenvalues 1±y_i.
Let Y=Σ_i y_i|i,i> be unit. Its actual Bob partial transpose is
  B^Γ=P_cross + |ff><Y|+|Y><ff|,
where the cross span, |ff>, Y are mutually orthogonal. Hence
||B^Γ||∞=1. For a type outcome let P=P_A(k)⊗P_B(l) be the local
product type projector, diagonal and real in the physical basis.
The compression P B^⊗N P is positive and block diagonal over the
label tuples. On each orientation block it is a symmetric
nonnegative-entry matrix whose row sum is
  L(k,l;y)=Π_i Σ_{j=0}^{min(k_i,l_i)}
               binom(k_i,j) binom(l_i,j) y_i^(2j).          (10)
Indeed another orientation with the same k_i must flip j positions
in each direction for label i, weighted by y_i per changed position.
The row sum is independent of the row and label tuple. Therefore
the uniform vector in each block is eigenvector L, and all eigenvalues
are ≤L by the maximum row sum bound. Outside these blocks the
compression is zero. Since L≥1,
  W=P B^⊗N P / L
is a physical effect (0≤W≤I), with acceptance1 on the conditional
state. Because the same local real product projector appears on both
sides, partial transpose of this compression is
  W^Γ=P (B^Γ)^⊗N P / L,
so ||W^Γ||∞≤1/L.

This implements a valid exact PPT distillation test. For target K≤L,
use W; for K>L, scale to E=min(1,L/K) W. The norm condition
||E^Γ||∞≤1/K and 0≤E≤I implements the standard isotropic map
  Λ_E(X)=Tr(EX)Φ_K+Tr((I−E)X)(I−Φ_K)/(K²−1)
for K≥2. It is CPTP and its PT conjugate is CP: expand into
positive-prepare P±=(I±swap)/2 with positive effects
(I±K E^Γ)/(K(K±1)), respectively. This exact prior construction
is Rains quant-ph/0008047 and e.g. Lami arXiv:2610.12454
Eqs(25)–(28). In particular K≤L yields deterministic exact Φ_K
on that outcome. K=1 trivial.

It remains to verify the rate. Write h(t)=−t ln t−(1−t)ln(1−t)
and H for categorical entropy. On typical observed types, use
j_i=floor(N s_i) as a term of each sum in (10). On active i the
strict margins s_i<b_i and s_i<a q_i ensure this term is feasible
for every sufficiently close typical type and large N; on inactive
i choose j_i=0. The elementary binomial method-of-types estimate
binom(n,k)≥exp(n h(k/n))/(n+1) yields, uniformly as the type
tolerances tend to zero and N grows,
  (1/N)ln L ≥ Σ_i [b_i h(s_i/b_i)+a q_i h(s_i/(a q_i))
                        +2s_i ln y_i] − o(1).             (11)
A zero b_i or s_i gives its zero contribution; only active indices
need continuous nonzero logarithms. All positive limits are fixed,
and the finitely many O(log N)/N errors vanish uniformly.

The right side without the o(1) is exactly R, not just a lower
approximation. Here is an algebraic proof:
  b_i ln(1+z_i)= b_i h(s_i/b_i)+s_i ln z_i.
For b_i>0 this is the standard binary log-sum identity at
s_i/b_i=z_i/(1+z_i) (active z_i=x); both sides vanish otherwise.
For the categorical probabilities (T z_1,...,T z_m,T),
  a ln(1+Σ z_i)=a H((r_i/a)_i,S/a)+Σ_i r_i ln z_i.
Use r_i+s_i=a q_i to cancel all ln z_i terms after adding
a Σ_i q_i ln(q_i/z_i). Since every nonzero b_i is active,
  R = Σ b_i ln(1+z_i)
       +a[ln(1+Σ z_i)+Σ q_i ln(q_i/z_i)]
    = Σ b_i h(s_i/b_i)+a H((r_i/a)_i,S/a)+a Σ q_i ln q_i.
Expanding the entropies gives precisely
  Σ[b_i h(s_i/b_i)+a q_i h(s_i/(a q_i))]−S H((s_i/S)_i).
Since y_i²=s_i/S, this is (11). The argument also proves exact
optimality in the scalar expression (1) by matching the
universal converse without any optimizer assumption.

Thus for any η∈(0,R), choose K_N=floor(exp(N(R−η))).
Choose sufficiently small type tolerances so (11) exceeds R−η/2
for all typical types at large N. On those outcomes L≥K_N,
the exact test attains Φ_{K_N}; on remaining outcomes use any
valid PPT map. Their probability tends to zero. This realizes
F_N(K_N)→1 with one iid input and type-dependent joint PPT
distillation. Along with (9) this proves the claimed capacity.

## 6. Zero probabilities, checks, and scope

The q_i=0 labels may be deleted without changing the adaptive
PPT-assisted capacity. Let I_+ be the positive support, nonempty.
The source channel annihilates all offdiagonals between the
inactive label subspace and active+flag, and maps the entire inactive
block to its trace times P_f. A local input CPTP map can keep the
active+flag block and replace the inactive block by its trace times
any fixed active-label projector; this is just projective
measurement followed by local prepare, ignoring the outcome.
Sending that replaced input through the active-support version
and locally embedding its output reproduces the original channel
on all complex matrices. Conversely restrict the original input
to active+flag to realize the smaller channel. Thus both can
simulate each other with one forward use and free local operations,
including arbitrary reference systems by complete equality of maps.

For uniform q=1/m, all active, (1) gives λ=1/[m(1+x)] and
x=1/√m. The source-only strict uniform theorem proved a much
stronger finite-block equality for every N,K and exact zero-error
dimension, consistent with this asymptotic argument. For m=1,
x=1, the actual channel is a unitary. In nonuniform cases the
type argument guarantees vanishing error, not zero error. Ordinary
unassisted quantum capacity, LOCC-only-assisted capacity, and full
spin alignment all remain open. The 3-parameter W family of source
§10 is not the O family Eq(30) and is not claimed.

Arithmetic self-checks (diagnostic only; proof above analytic): for
q=(.5,.5),(.1,.9),(.2,.8),(.3,.7),(.4,.6),(.6,.3,.1),
the scalar formula gives approx 0.7715533, 0.94827948,
0.89272121, 0.83259135, 0.78618140, 0.76964890 bits/use,
respectively. Each below or equal the simpler transpose upper
log₂(1+√max q_i); uniform equality. Direct substitution of the
displayed a,b,s into the entropy identity agrees to floating-point
roundoff. No numeric condition is used in the theorem.

## 7. Primary credit and prior-art caution

- Leditzky et al., arXiv:2202.08380v2 Eq(30), original general O
  channel; Eq(120) symmetric family; Theorems 3,4 transposition
  upper for symmetric and qutrit cases. Their Fig1's improved
  Fang–Fawzi geometric-Rains upper in nonuniform q is consistent
  with the present smaller assisted formula. Their original
  ordinary capacity problem is not this assisted problem.
- Berta–Wilde, arXiv:1709.04907, standard adaptive complete PPT-P
  assistance model and max-Rains converse.
- Rains, quant-ph/0008047, and Leung–Matthews, arXiv:1406.7142,
  PPT-distillation SDP/coding framework. Lami, arXiv:2610.12454
  Eqs(25)–(28), explicit isotropic CPTP/PPT-preserving test map,
  recent general regularized formula and converses; the present
  type and tilted-count proof is independent of any general
  conjectured equality with regularized Rains.
- Wang–Duan, arXiv:1606.09421v3, Prop.3 Eqs(7)–(10), PRL119
  180506 (2017), already proves exact PPT-distillation and
  regularized Rains log₂(1+1/√2) for the uniform rank-two qutrit
  antisymmetric state, which is locally equivalent to the
  uniform m=2 output resource. The earlier symmetric witness
  after local sign is exactly theirs. The m=2 assisted rate is
  a consequence of that and the later Leditzky bound; no
  novelty claim for it. The same 2017 paper discusses asymmetric
  superposition states around Eq(11) and beyond, giving
  irreversibility/bounds, not the exact adaptive O-channel
  all-profile formula (checked relevant text).
- Fang–Fawzi, arXiv:1909.05758, CMP384 (2021) 1615–1677,
  geometric-Rains bounds. Wang–Duan 1608.04508 and 1610.06381
  study the unitarily equivalent qutrit classical capacities
  and upper bounds.

Bounded targeted searches did not locate the all-profile exact
adaptive channel capacity root (1) or the coherent counting / tilt
argument. This is not a priority guarantee. Keep this candidate
private until independent mathematical/source audit and a strict
formalization of the actual adaptive model. Do not misrepresent it
as resolution of the original unassisted capacity problem.
