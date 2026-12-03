# No partially entangled pure qubit pair can be simulated with one PR box
**Candidate complete resolution, 2026-12-03, 21:24 UTC; pending independent and strict Lean audit.**
This resolves, if the proof passes, Nicolas Gisin's *Bell inequalities: many questions, a few answers*, arXiv:quant-ph/0702021v2 (2007), §III.3, question 2 (published chapter 2009, pp.125–138): whether every nonmaximally entangled, nonproduct pure two-qubit state is impossible to simulate using one Popescu–Rohrlich box and shared randomness. This is not his question 1 / N18 about one bit of communication, nor question 3 about two PR boxes. We derive a finite-setting linear witness for every Schmidt parameter, with exact local deterministic proof and an explicit physical probability table.

## 1. Exact statement and prior work
For any real 0<q<1, let
\[
  |\psi_q\rangle=(|00\rangle+q|11\rangle)/\sqrt{1+q^2}.
\]
There exist finitely many binary local projective measurements whose joint Born probabilities cannot be simulated using shared randomness, arbitrary local stochastic processing, at most one binary-input binary-output PR box, and no communication. A PR box outputs uniform bits U,V with U xor V=f g, given Alice and Bob input bits f,g. By Schmidt decomposition and absorbing local unitaries into the choice of projective measurements, this covers every partially entangled pure two-qubit state (strictly between product and maximally entangled); product states are local and the maximally entangled endpoint has a known one-PR simulation.

Primary references:
- Nicolas Gisin, *Bell inequalities: many questions, a few answers*, https://arxiv.org/html/quant-ph/0702021v2 (if the versioned HTML fails, https://arxiv.org/html/quant-ph/0702021), §III.3 question 2, expressly asks the all-partial-state result, identifies the high-entanglement gap. The chapter is in *Quantum Reality, Relativistic Causality, and Closing the Epistemic Circle*, Western Ontario Series in Philosophy of Science 73 (2009), pp.125–138.
- N. Brunner, N. Gisin, V. Scarani, *Entanglement and non-locality are different resources*, NJP 7 (2005), 88, https://arxiv.org/html/quant-ph/0412109v5 or https://arxiv.org/abs/quant-ph/0412109, §III–IV: one PR is insufficient for Schmidt angle 0<theta≲pi/7.8 (largely numerical endpoint). Our theorem covers all 0<theta<pi/4, not only that regime.
- N. Brunner, V. Scarani, N. Gisin, *Bell-type inequalities for non-local resources*, JMP 47 (2006), 112101, https://arxiv.org/html/quant-ph/0603094. Generalized input machines and inequalities, not a full all-angle one-box theorem.
- N. J. Cerf, N. Gisin, S. Massar, S. Popescu, PRL 94 (2005), 220403: one PR suffices at maximum entanglement.
- N. Brunner, N. Gisin, S. Popescu, V. Scarani, PRA 78 (2008), 052111, https://arxiv.org/abs/0803.2359, partial entanglement simulation using continuous comparison box, and the Hardy steering/boost relation.
- S. Portmann, C. Branciard, N. Gisin, PRA 86 (2012), 012104, https://arxiv.org/html/1204.2982, especially conclusion lines 163–165: maximum local weight cos(2theta), nonlocal remainder unbiased; one PR known impossible for weak entanglement but this is not itself a statement about general one-bit models. We do not assume a maximal local decomposition.
- B. G. Christensen et al., PRX 5 (2015), 041052, experimental lower bounds for selected measurements.
- Z. Tang, X. Wang, G. Bai, https://arxiv.org/html/2610.32319v1 (Oct23,2026), Theorem1 finite state-dependent PR budget; discussion still leaves optimal budget open. One-PR lower bound referenced BGS05; no full all-partial one-PR theorem found in targeted primary searches as of Dec3. QIQCOP Zoo op_452fc7d8cc44b728 states universal two-box remains open and cites only one-box lower bounds for selected states/settings.
More exhaustive final priority review is recommended. No claim about use of two PR boxes, classical one-bit simulation, mixed states, or a robust experimental threshold independent of q.

## 2. Finite one-PR strategies and a positive-correlation cycle
Fix a finite Bell scenario. Private coins can be sampled into shared randomness beforehand, so conditioned on the seed, each local setting has a deterministic PR input bit and a deterministic output map from its received PR bit to a sign. A local output map is constant -1, constant +1, or active of the form sigma*(-1)^U with sigma=±1. Bob's active map uses V. A party not querying the box can send a dummy input and ignore its output; at most one call is therefore covered. All behavior tables are mixtures of finitely many such deterministic wirings, even if original randomness was continuous. The PR resource is independent of the shared seed.

For every deterministic wiring each local plus probability m(v) belongs to {0,1/2,1}, regardless of the other party's setting. Each joint event probability lies in {0,1/2,1}, because the only remaining randomness is the fair PR U, with V=U xor (f g). If a pair of opposite-party settings u,v has
\[
   P(u=+,v=-)=0,
\]
then m(u)<=m(v) by subtracting the other directed mismatch probability. If both settings are active (m=1/2), the same zero implies perfect equality.

An active setting has type (f,sigma), with four types per party. For active Alice type (f,sigma) and Bob type (g,tau), the product of output signs is deterministically sigma tau (-1)^{fg}. Hence the graph of positive product (+1) among the eight distinct party-marked active types is exactly the eight-cycle in this order:
\[
 A(0,+),B(0,+),A(1,+),B(1,-),
 A(0,-),B(0,-),A(1,-),B(1,+).
\]
Every vertex has exactly two neighbors in the listed cycle. Sign reversal, preserving the input bit and party, sends each type to the opposite vertex (translation by four modulo eight).

For any path in this cycle define its integer displacement D as the sum of oriented steps +1/-1. For one replacement of an internal path vertex by another with the same two neighboring path vertices, D is unchanged: the two length-two subpaths form a closed walk of length four, and an integer displacement divisible by eight with absolute value at most four must be zero. For a path between opposite cycle vertices, D is congruent to four modulo eight and thus is not zero. Reversal negates D, and simultaneous sign reversal of all vertices preserves D.

## 3. An explicit finite one-PR Bell-like inequality
Let N be any positive even integer, J≥2 an integer. Create a grid of vertices v_{i,j}, for integer rows -N≤i≤N and j=0,...,J-1. Even rows are Alice settings and odd rows are Bob settings. Add Bob's north-pole setting z and its outcome-reversed copy -z. Impose only the following same-measurement label identifications:
- the setting v_{i,J-1} is the outcome reversal of v_{-i,0};
- -z is the outcome reversal of z.
These settings are not distinct free inputs; the reversed copy means use the original input and negate its reported outcome. There are no assumptions on other input labels. Because row parity is preserved by i↦-i, the identification is local to one party. Equivalently, all reversed probabilities in the inequality are just relabeled ordinary probability coordinates in the finite scenario of representative measurement directions.

For each consecutive row pair i,i+1:
- include all J same-column edges v_{i,j}→v_{i+1,j};
- include both diagonals v_{i,j}→v_{i+1,j+1}, v_{i,j+1}→v_{i+1,j}, j=0,...,J-2.
Every such edge is oriented upward, from lower to upper row, irrespective of which party owns its lower vertex. Also include end edges connecting Bob's -z to every v_{-N,j} and every v_{N,j} to Bob's z. The end edges are valid bipartite edges because N is even.

Let B be the sum of the directed probabilities P(lower=+,upper=-) over all upward grid edges, plus the sum of ordinary mismatch probabilities P(u≠v) over all end edges. Then **every arbitrary one-PR-box wiring plus shared randomness satisfies**
\[
  \boxed{\quad 1-P(B_z=+)\ \leq\ 2 B. \quad}\tag{*}
\]
Proof reduces by linearity to a deterministic wiring. If any of the events summed in B has positive conditional probability, B≥1/2 and (*) follows from 0≤m(z)≤1. Otherwise all events vanish. All end edges perfectly match pole outcomes; every upward edge has m(lower)≤m(upper). Along each column, these statements give
\[
  1-m(z)=m(-z)=m(v_{-N,j})\le\cdots\le m(v_{N,j})=m(z).
\]
Thus m(z)≥1/2. If m(z)=1, (*) holds. It remains to rule out m(z)=1/2 when B=0.

In that case every grid vertex has m=1/2 by its column chain, and both poles are active. All upward grid edges are positive correlations because active endpoints have equal marginals and one directed mismatch is zero; end edges are also positive. Thus every column forms a path P_j in the active eight-cycle, from the common south-pole type to the common north-pole type, through its consecutive row vertices. Each has displacement congruent to four modulo eight. For adjacent columns j,j+1, replace successive internal vertices of P_j by the corresponding vertices of P_{j+1}. At each replacement all edges still exist: any adjacent rows in these two columns are connected by the same-column or diagonal edges, and both end poles connect to every column. Each move preserves displacement by the closed four-walk argument. Hence D(P_0)=...=D(P_{J-1}). But local outcome reversal identifies P_{J-1} with sign reversal of the reversed P_0. Thus D(P_{J-1})=-D(P_0). The common displacement must be zero, contradicting its residue four. No deterministic good active case exists. This proves (*), with no continuity or measure assumption in the Bell bound.

The use of antipodal copies does not restrict the single-box simulation class: it merely writes a Bell functional on the actual representative finite settings more conveniently. A hypothetical exact simulator for all directions would also simulate these representative directions and their outcome reversals.

## 4. Physical Born table violating (*) for every 0<q<1
Set
\[
 s=(1-q^2)/(1+q^2),\qquad t=2q/(1+q^2),\qquad
 s^2+t^2=1.
\]
They are positive, s<1, t≤1. For Alice Bloch vector x=(x_1,x_2,x_3) and Bob vector y, direct Pauli evaluation on |psi_q> gives
\[
 P(a,b|x,y)=\tfrac14[1+a s x_3+b s y_3+ab(t x_1y_1-t x_2y_2+x_3y_3)].
\]
These are the actual binary normalized projective-measurement probabilities, since measurement operators are (I+a x·sigma)/2 and (I+b y·sigma)/2 for unit vectors. The correlator sign on the second Cartesian component is removed by using reflected Bob azimuths.

For integer i, define Q_i=q^i>0 (integer powers), and
\[
 h_i=(1-Q_i^2)/(1+Q_i^2),\quad
 u_i=2Q_i/(1+Q_i^2).
\]
Then h_i²+u_i²=1, h_-i=-h_i, u_-i=u_i. Since Q_{i+1}=q Q_i, direct rational algebra gives
\[
 h_{i+1}=(h_i+s)/(1+s h_i),\quad
 u_{i+1}=t u_i/(1+s h_i).
\]
All denominators positive. This is the Hardy steering step towards north.

Take unit circle vectors w_j∈R², j=0,...,J-1, with w_{J-1}=-w_0. At each even grid row use the Alice Bloch vector x_{i,j}=(u_i w_{j,1},u_i w_{j,2},h_i); at each odd row use Bob's reflected direction y_{i,j}=(u_i w_{j,1},-u_i w_{j,2},h_i). The antipodal identifications of §3 hold exactly by the h/u identities. Use Bob poles ±z=(0,0,±1).

For an upward grid edge with columns j,k, the directed Born probability of lower + and upper - (whichever party is lower) is
\[
 \tfrac14[1+s(h_i-h_{i+1})-h_i h_{i+1}-t u_i u_{i+1}(w_j\cdot w_k)].
\]
When j=k this vanishes. Indeed the Hardy recurrence and u_i²+h_i²=1 give
\[
 h_i h_{i+1}+t u_i u_{i+1}
 =1-s^2 u_i^2/(1+s h_i)
 =1+s(h_i-h_{i+1}).
\]
For adjacent unequal columns the directed probability is exactly
\[
  \frac{t}{4}u_i u_{i+1}(1-w_j\cdot w_k).
\]
Every end mismatch probability is (1-h_N)/2, since the pole correlator is h_N for the north and -h_{-N}=h_N for the south. The left side of (*) is
\[
 L=(1-s)/2=q²/(1+q²)>0.
\]
Consequently the right side of (*) at the quantum behavior is exactly
\[
 R=t\left(\sum_{i=-N}^{N-1}u_i u_{i+1}\right)
       \left(\sum_{j=0}^{J-2}(1-w_j\cdot w_{j+1})\right)
       +2J(1-h_N).\tag{**}
\]

Choose a positive integer m and J=2m+1. A fully rational azimuth grid is:
\[
 w_j=\left(\frac{1-(j/m)^2}{1+(j/m)^2},
           \frac{2(j/m)}{1+(j/m)^2}\right),\qquad 0\le j\le m,
\]
and for m≤j≤2m take the 90-degree rotation of the same formula at j-m. The two definitions agree at j=m, all vectors unit, w_0=(1,0), w_{2m}=(-1,0). For 0≤r,r'≤1 the stereographic chord squared is exactly 4(r-r')²/[(1+r²)(1+r'²)], so adjacent dot deficiency is at most 2/m². The rotated half obeys the same bound. Therefore the azimuth sum in (**) is at most 4/m.

The latitude sum is uniformly bounded in N. Since 0<q<1, u_i=u_-i≤2q^{|i|}. By 2uv≤u²+v²,
\[
 \sum_{i=-N}^{N-1} u_i u_{i+1}
 \le \sum_{i=-N}^{N}u_i^2
 \le 4\left(1+2\sum_{k\ge1}q^{2k}\right)
 =4(1+q^2)/(1-q^2)
 \le 8/(1-q^2).
\]
Also 1-h_N=2q^{2N}/(1+q^{2N})≤2q^{2N}. Since t≤1, we have the elementary exact bound
\[
 R\le 32/[m(1-q²)] +4(2m+1)q^{2N}.
\]
First choose m∈N positive so that 32/[m(1-q²)] < L/2 (e.g. m>64/[(1-q²)L]); then choose even N≥2 so large that 4(2m+1)q^{2N}<L/2. Such N exists by geometric convergence. This gives R<L, violating (*). It supplies finite settings for every q∈(0,1), without limiting/continuity assumptions on the simulator. It is a complete all-parameter result, not a numerical case or parameter scan.

## 5. Focus for adversarial and Lean audit
- Check the exact source question and modern status; do not conflate a PR box with a classical bit.
- Check arbitrary deterministic wiring reduction and antipodal copies as identical representative settings with output reversal, not a restriction on free distinct inputs.
- Check all probability factors, both directed mismatch orientations, and one-PR event quantization.
- Check eight-cycle adjacency and path replacement proof when neighboring vertices repeat.
- Check latitude endpoint parity and both grid diagonals; only half azimuth circle needed.
- Check strict witness bound and actual Born probability realization (not arbitrary relaxation).
- For Lean prefer finite rational operations in q, integer powers, stereographic grid, finite 8-cycle path displacement and finite convex mixtures. No Borel–Cantelli, spherical integration, trigonometry, numerical LP, or heavy certificate is needed in final finite proof.
