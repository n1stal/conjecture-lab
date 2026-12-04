# Complete classification of asymptotically lossless individual discrimination of finite pure-state ensembles

Private mathematical manuscript, 2026-12-04 UTC. This supersedes the connected-graph-only scope of CONNECTED-MAX-GRAPH-CRITERION.md, but retains its proved intra-component structure and the earlier all-prior collective bounds in PROOF.md. The new ingredient is a controlled component-concentration phase followed by an orthogonal-star sequential receiver. It is an actual one-copy-at-a-time protocol with no quantum memory, not an abstract likelihood model. This manuscript is mathematical, not yet a Lean proof, and awaits independent audit.

## 1. Complete statement

Let \(\psi_i\), \(1\le i\le m\), be distinct normalized pure-state rays in a finite-dimensional complex Hilbert space, \(m\ge2\), with uniform initial prior \(1/m\). Let \(\Gamma_{ij}=\langle\psi_i,\psi_j\rangle\) (conjugate-linear in the first variable). Let \(r=\max_{i\ne j}|\Gamma_{ij}|\). If \(r=0\), all signals are orthogonal, and either collective or individual measurements discriminate perfectly on one copy; the eventually \(0/0\) error ratio is not defined. Assume \(0<r<1\).

Let \(G\) be the undirected graph whose edges are pairs attaining overlap modulus \(r\), and let \(C_1,\ldots,C_q\) be its connected components, **including isolated vertices**. There are no hypotheses on the graph's connectedness or on the phases of inter-component overlaps. Let \(E_N,L_N\) be the optimal respective collective and fully sequential individual-copy minimum errors on \(N\) copies, with arbitrary POVMs and classical adaptation, no retained quantum system. Define
\[
 H(a,b)=ab/(a+b),\quad H(0,0)=0,\quad
 C_G(p)=\sum_{ij\in E(G)}H(p_i,p_j),\quad C_*={|E(G)|\over2m}>0.
\]

**Theorem.** The following are equivalent:
1. \(\liminf_{N\to\infty}L_N/E_N=1\).
2. \(\lim_{N\to\infty}L_N/E_N=1\).
3. For every finite depth \(n\) an actual adaptive local measurement policy has aggregate edge potential \(r^{2n}C_*\) exactly at that depth.
4. There is one infinite adaptive local policy with finite rank-one POVMs at its nodes and exact aggregate edge potential \(r^{2n}C_*\) at every finite depth.
5. The finite complex-PSD cone viability test of Section 3 accepts \(\Gamma\).

If the test rejects, the lower asymptotic ratio is **strictly bigger** than one. On each nontrivial component there is a phase gauge under which the entire intra-component Gram matrix is real positive, with
\[
 \Gamma_{ij}=r^{D_{ij}}
\]
for an integer metric \(D\) on that component, positive on distinct labels, bounded above by graph distance and of the same parity as graph distance. In particular the component is bipartite, and every graph-distance-two pair has overlap exactly \(r^2\). The criterion does not impose a real gauge on cross-component entries. For effectively given algebraic complex Gram entries, the test is a terminating exact decision algorithm, although no efficient complexity bound is claimed.

Thus this covers every equal-prior finite pure ensemble, including **all** finite cyclically geometrically uniform pure ensembles (not just the ones with connected maximal-overlap graph). This is a full classification of the ratio-one property, not a determination of every non-unit asymptotic prefactor, nor a first disproof of the already-resolved original Vienna Problem 31.

## 2. Necessary exact structure

The uniform collective expansion and prefix lower bound of PROOF.md §§2–3 apply unchanged:
\[
 E_N/r^{2N}\to C_*,\quad
 L_N\ge {r^{2(N-n)}\inf C_n\over1+\binom m2 r^{N-n}/2},\qquad
 \sum_y H(p_i(y),p_j(y))\ge r^2 H(p_i,p_j)\quad(ij\in E(G)).
\]
Here \(C_n\) is aggregate \(C_G\) over all histories of the chosen prefix policy, and \(p_i(y)=p_i|\langle \xi_y,\psi_i\rangle|^2\) for rank-one rows; arbitrary effects use their exact Born expectations. Hence 1 implies 3. The finite branching compactness proof of CONNECTED-MAX-GRAPH-CRITERION.md §2 does not use graph connectedness: the objective is a sum of continuous concave homogeneous edge functions, uniformly Lipschitz in unnormalized prior. Spectral rank-one refinement decreases continuation cost; trace-normalized Caratheodory in the signal-span Hermitian matrices plus one cost coordinate gives a uniform \(K\le d^2+2\) outcome cap; compact attainment and diagonal extraction of ordered rank-one-padded POVMs give 3 iff 4. General outcomes are covered by trace-density refinement in that argument. If 4 fails then some finite depth has strictly positive attainable normalized edge-potential gap, implying strict liminf by the displayed bounds.

Fix a policy in 4. Equality at every edge and nonzero node forces equality of the triangle and share-weighted Cauchy–Schwarz inequalities for that edge. In a positive component, all its labels have positive weights and the condition on every edge is
\[
 {\sqrt{p_i(y)p_j(y)}\over p_i(y)+p_j(y)}
   =r{\sqrt{p_i p_j}\over p_i+p_j}
\]
for every outcome with positive denominator, together with aligned edge phases of the rank-one amplitudes. Thus an outcome either keeps **every** label of a currently positive component positive or eliminates the entire component. Initial weights are uniform. Choose at the first measurement any nonzero row for a given component (exists by completeness), and rephase all its labels to make that row positive real. Edge alignment and connectedness then force every row on that component to be a nonnegative real vector times a common complex phase, at the first and every later node where it stays active. Completeness proves the entire intra-component Gram is strictly positive real. This gauge is fixed once and for all; singleton components are trivial.

Set
\[
 a_b=\operatorname{arcosh}(r^{-b}),\qquad t_b=e^{a_b}=r^{-b}+\sqrt{r^{-2b}-1}.
\]
On a component which is still positive at depth \(b\ge1\), equality gives a normalized integer height vector \(h\), minimum zero, such that
\[
 p_i=c\,t_b^{2h_i},\quad c>0;\qquad |h_i-h_j|=1\quad(ij\in E(G)\text{ of this component}). \tag{1}
\]
For each connected component, the max-height-gap argument of CONNECTED-MAX-GRAPH-CRITERION.md §3 applies to its own positive histories even if other components vanish. The sums over outcomes losing this component are zero for every one of its amplitudes. For clarity, for any pair \(i,j\) of distinct labels in a component the maximum absolute height difference over histories where that component is positive is in \(\{0,\ldots,m-1\}\), has the parity of graph distance, is positive initially (else the positive amplitude columns coincide), and remains positive by preservation of label weights. Choose a depth \(B\) depending only on \(m,r\) such that
\[
 d a_b>(d-1)a_{b+1}\quad(b\ge B,\ 1\le d\le m-1).
\]
At such depths the maximum gap cannot decrease: if all children reduced an oriented maximal gap from \(d\) to at most \(d-1\), sum their weights to contradict this inequality. It stabilizes at an integer \(D_{ij}>0\). At a history with oriented gap \(D\), all child gaps \(e\le D\); the ratios of physical amplitudes satisfy \(z_i/z_j=\exp(ea_{b+1}-Da_b)\) in the positive gauge. For \(e<D\) this is \(O(e^{-a_{b+1}})\) times the common ratio \(q_b=\exp(D(a_{b+1}-a_b))\); for \(e=D\) it equals \(q_b\to r^{-D}\). Summing the norm-square completeness for \(i\) and the positive inner-product completeness of \(i,j\) gives \(\Gamma_{ij}=r^D\), as in the earlier proof. Taking common-depth maxima shows the triangle inequality, with the claimed parity and graph-distance bound.

A useful **uniform consequence**, independent of the chosen infinite policy, is:
\[
 |h_i-h_j|\le D_{ij}\qquad(b\ge B) \tag{2}
\]
at every prefix admitting an infinite exact continuation. Indeed embed that prefix and continuation into an infinite exact component-only policy from the original uniform prior, retaining any exact histories needed outside this branch. Its eventually stabilized maximum has to be the uniquely determined \(\log_r\Gamma_{ij}=D_{ij}\). If the particular prefix had a larger gap at \(b\ge B\), monotonicity would contradict the stabilized value. This applies also after we drop constraints on other components: on every branch where a component is still active, that component has had an exact-saturating prefix, and the remaining continuation can be completed preserving only that component. For branches on which we have already stopped imposing its constraints, insert a hypothetical viable component-only continuation at the stop, solely to prove identities/bounds for pre-stop and stop histories. Branches in which that component is zero are irrelevant. No hypothetical data are used by the actual receiver.

One more identity for each intra-component pair will be essential:
\[
 \sum_{\text{histories at depth }b}\sqrt{p_i p_j}=\Gamma_{ij}^{\,b}/m=r^{D_{ij}b}/m\quad(i\ne j\text{ in one component}). \tag{3}
\]
It follows by nonnegative amplitude products within the component and exact Gram completeness at each node. It holds exactly in any such hypothetical full component policy, and yields upper bounds on any subset of its actual pre-stop/stop histories at a fixed depth. No analogous identity is assumed for inter-component pairs.

## 3. Finite semialgebraic viability, including arbitrary inter-component phases

Gauge each component's maximal edges to positive \(r\) by a spanning tree, and check all edges and positive-real intra-component entries; reject if this fails. Also reject non-bipartite components. These are necessary by Section 2. The remaining gauge freedom (one overall phase per component) does not affect the following test.

A state at depth \(b\ge1\) consists of a nonempty subset \(A\subseteq\{1,\ldots,q\}\) of active components and, for each \(c\in A\), a normalized height vector on that component meeting (1). In a singleton its height is zero. The possible heights range from zero to component diameter, so the full state space \(\mathcal S\) is finite. A state represents *all* possible strictly positive scaling constants \(c\) in (1), separately chosen for the components. The scale is not part of the state. A restriction deletes some components and retains the other heights. Consider allowable sets of states \(\mathcal B\subseteq\mathcal S\) which are closed under all nonempty restrictions.

For parent state \(s=(A,h)\), child state \(t=(A_t,g)\) with \(A_t\subseteq A\), and \(i\in C_c,\ c\in A_t\), put
\[
 v_{s,t,i}(b)=t_{b+1}^{g_i}/t_b^{h_i}.
\]
Test whether there are Hermitian positive semidefinite complex coefficient matrices \(Q^t\) on the components \(A_t\), one for each \(t\in\mathcal B\) of this kind, such that for every \(i\in C_c,j\in C_d,\ c,d\in A\),
\[
 \Gamma_{ij}=\sum_{\substack{t\in\mathcal B,\ A_t\subseteq A\\c,d\in A_t}}
       Q^t_{cd}\,v_{s,t,i}(b)v_{s,t,j}(b). \tag{4}
\]
This is a finite feasibility test, using *full complex Gram entries* including all cross-component ones.

To see exactness, a rank-one saturating physical measurement on the currently active labels has row amplitudes of the form \(z_{yi}=\lambda_{y,c}v_{s,t,i}\) for \(i\in C_c\) if the child state is \(t\), with arbitrary complex per-component scalars \(\lambda_{y,c}\) and zero on eliminated components. This follows by (1) and aligned phases within each component; the parent scaling constants cancel. Grouping rows by their child state gives \(Q^t_{cd}=\sum_{y\text{ in }t}\overline{\lambda_{y,c}}\lambda_{y,d}\), proving (4). Conversely factor each PSD \(Q^t\) as a finite amplitude Gram, and multiply by the displayed real positive \(v\)'s. Every resulting row has the proposed heights on the components with nonzero scalar; if some scalar vanishes its actual child is a restriction of \(t\), still in \(\mathcal B\). Discard rows vanishing on all active labels. The entire constructed family has the actual Gram \(\Gamma\) restricted to the active labels. Consequently its measurement is a physical isometry on their span, pulled back from the coordinate projectors; extend to the full signal space with an extra outcome supported on the orthogonal complement, zero for the active labels. Each nonzero child is viable by the assumed child set and every active edge is exactly saturated. This also proves independence of the constraints from the omitted positive scaling constants: any compatible parent scales yield the same valid measurement and normalized child heights.

Define \(f_b(\mathcal B)\) to be the parents passing (4). This is monotone. It takes restriction-closed sets to restriction-closed sets: restrict the equations to a smaller parent subset, use the principal submatrices of the PSD \(Q^t\) on the retained components of each child, and group terms with identical restricted child. Those restrictions are allowed and the same \(v\)'s apply. Thus \(\mathcal S\) itself and every viability iterate from it are restriction-closed.

The Boolean maps \(f_b\) eventually stabilize. Write \(s=r^{-b}\) and \(t(s)=s+\sqrt{s^2-1}\), so \(t_b=t(s)\), \(t_{b+1}=t(s/r)\). For each fixed parent, allowable child set, equation (4) is a semialgebraic existential predicate in the one real variable \(s\ge1\): use auxiliary \(t,t'\ge1\) satisfying \(t^2-2st+1=0,\ {t'}^2-2(s/r)t'+1=0\); express the complex PSD constraints as \(Q^t=W_t^*W_t\) using bounded-size complex matrices (real/imaginary coordinates), and clear the positive denominators in (4). By real quantifier elimination, a univariate semialgebraic truth set is a finite union of intervals and points, so its truth is eventually constant. There are only finitely many parents and allowable child sets. Choose \(b_0\) with \(f_b=f_{b_0}=:f_\infty\) for every \(b\ge b_0\).

Iterate \(f_\infty\) downwards from \(\mathcal S\) until a greatest fixed point is reached (at most \(|\mathcal S|\) strict reductions). This set is exactly the infinite viability set at every depth \(b\ge b_0\): necessity follows from all finite iterates, sufficiency by choosing actual witnesses to (4) with children in the fixed point recursively. Propagate backwards to depth one using the finitely many \(f_b\). The root test uses \(b=0\), all components active, all heights zero and \(t_0=1\), with the computed child set at depth one. It is the same feasibility equation (4). This proves equivalence of 4 and 5. For algebraic input all tests, stabilization threshold and finite fixed-point computations are effective exact real algebraic computations. This is a finite criterion also for arbitrary real inputs, with their real coefficients, not a claim of an oracle-free algorithm for uncomputable numbers.

## 4. Classification of posterior shapes at a large exact prefix

It remains to prove the difficult 4 implies 2 without assuming connectedness. We use only intra-component identities to begin.

A positive component profile at depth \(b\ge B\) is **canonical** if its top label \(w\) is unique and
\[
 h_w-h_j=D_{wj}\quad\text{for every other label }j\text{ of the component}. \tag{5}
\]
Singleton profiles are always canonical. For any noncanonical profile in a nontrivial component, choose one top \(w\). By (2), there is some other label \(j\) with \(h_w-h_j\le D_{wj}-1\) (this includes tied tops). Hence
\[
 p_w\le t_b^{D_{wj}-1}\sqrt{p_wp_j}.
\]
As \(t_b\le2r^{-b}\), summing over the finitely many possible \(w,j\) and then using (3) bounds the aggregate top weight of noncanonical profiles at depth \(b\) by \(O(r^b)\). Their entire component mass is at most \(m\) times top weight. All implicit constants below depend only on the fixed ensemble, never on depth, policy, or horizon.

For each positive profile classify its labels at that depth:
* If the top \(w\) is unique, it is the **top label**; its graph neighbors are the **leading low labels** (all sit exactly one height below \(w\)); every other label is **exceptional**.
* If several labels tie at the top, every tied label is a **top label**, no leading low labels are declared, and all lower labels are exceptional.
* For a zero-mass component choose its labels in any order, as their actual posterior weights all vanish and stay zero.

These definitions are useful even for noncanonical profiles. Tied tops are nonadjacent, so their mutual overlaps are at most \(r^2\). The total top mass of tied profiles at depth \(b\) is therefore \(O(r^{2b})\) by (3), as sum of their equal top weights is at most twice the sum of pair square-root products. Lower labels in a tied-top profile weigh at most \(t_b^{-2}\) times its top weight, so exceptional mass there is \(O(r^{4b})\). At a unique top, a label of height at least two below it weighs at most \(t_b^{-4}\) times top weight, giving aggregate \(O(r^{4b})\). An exceptional label \(j\) only one below \(w\) is not adjacent, so
\[
 p_j=t_b^{-1}\sqrt{p_wp_j},\qquad \Gamma_{wj}\le r^2;
\]
(3) gives aggregate \(O(r^{3b})\). Thus **all exceptional mass** is \(O(r^{3b})\). At a noncanonical unique-top profile, the leading low mass is at most \(m t_b^{-2}\) times top weight; its aggregate is \(O(r^{3b})\) by the preceding noncanonical mass bound. These estimates hold for any chosen subset of actual histories at depth \(b\) where the component's exact prefix is still valid and future viability exists, by the hypothetical completion in Section 2. They will be used at the depth where we freeze each component's profile, even if that stopping depth is different on different branches.

## 5. A physical star-first sequential receiver

Choose an arbitrary order of the components and, within each, the classification in Section 4 from some earlier time at which we froze it (later prior changes do not change the classification). Define
\[
 c_0=\max\{r^2,\ |\Gamma_{ij}|\text{ for labels in different components}\}<r
\]
(the second set may be empty). The following receiver consumes one fresh copy at each step and never keeps a post-measurement quantum state.

At the beginning of a component with unique top \(w\), let \(v\) run over its graph neighbors. The vectors
\[
 \eta_v=(\psi_v-r\psi_w)/\sqrt{1-r^2}
\]
are orthonormal and orthogonal to \(\psi_w\). Indeed within the fixed component gauge \(\langle\psi_w,\psi_v\rangle=r\); two distinct neighbors have graph distance two (the graph is bipartite) and inner product exactly \(r^2\) by Section 2. Measure the complete projective measurement consisting of \(P_w=|\psi_w\rangle\langle\psi_w|\), all \(P_{\eta_v}\), and the projector onto their joint orthogonal complement. Repeat this star measurement while its outcome is \(P_w\). On outcome \(P_{\eta_v}\) move to candidate \(v\): from the next copy onwards repeatedly test \(P_v\) versus its complement. If rejected, move to the as-yet untested labels of this component in a fixed order and then to subsequent components, using ordinary projector tests. On the star's complement outcome go directly to the remaining labels of this component (including neighbors not separately tested) in fixed order. Omit already tested labels when advancing. If the component has multiple top labels, simply test all those top labels first in fixed order, then the other labels one at a time by the ordinary projector tests. A singleton is immediate. Remain forever at the last available candidate if all remaining candidates have been eliminated (on branches that can actually occur for a true label, it cannot be eliminated by its own ordinary or top test). At any stopping horizon output the current candidate, with an advance/outcome determining the candidate for that copy's final readout. A true star top always produces \(P_w\); a true leading neighbor \(v\) produces either \(P_w\) with probability \(r^2\) or its own \(P_{\eta_v}\) with probability \(1-r^2\). Thus if its component is entered with \(K\) copies remaining, its probability of final error is exactly \(r^{2K}\) from that point; no residual ambiguity or delay between neighbors occurs.

We give uniform conditional error estimates for this receiver. There are finitely many candidates and finitely many advance branches, and there is a fixed bound \(T\) depending only on \(m\) (say \(3m+3\)) on the number of advances on any path with positive probability before the true label is reached. At any **wrong stay** (candidate not the true label), its probability under the true label is the squared overlap with the wrong tested pure state, at most \(r^2\). True-label ordinary/unique-top tests are absorbing and correct. If an ordinary/unique-top true label were skipped, its own rejection probability would be zero. A leading low label is not skipped by a star while true: it produces only \(P_w\) or its own identifying outcome. A true exceptional label cannot be skipped by a star because it is not the star center or any separately identified neighbor. Thus a failure path has at least \(K-T\) wrong stays, with at most \(T\) advances, each of finitely many types. Counting their positions and types gives a uniform bound
\[
 \Pr_i(\text{error after }K)\le A(1+K)^T r^{2K} \tag{6}
\]
for every label \(i\), with fixed \(A\). If \(i\) is a classified top label (unique or tied), before it is reached all wrong tested labels are in other components or are other tied tops of its component; overlaps are at most \(c_0\). Therefore its error bound improves to
\[
 A_0(1+K)^T c_0^{2K}. \tag{7}
\]
For a classified leading low label \(i\) in a component which is not first, define \(D\) to be the number of copies used before reaching its component in the infinite version of this receiver. Every wrong stay before entry has squared overlap at most \(c_0^2<r^2\), so the same finite-advance counting gives a tail \(\Pr_i(D>s)\le A_0(1+s)^T c_0^{2s}\). Consequently \(D<\infty\) almost surely and \(E_i r^{-2D}\) is bounded by a constant \(K_0<\infty\) uniform over all such classifications and orders. After entry the exact star error is \(r^{2(K-D)}\) if \(D<K\); if \(D\ge K\) bound it by one. Thus
\[
 \Pr_i(\text{error after }K)\le K_0 r^{2K}, \tag{8}
\]
and for a leading low label in the **first** component the exact constant is one. These are actual rank-one/projector measurements except for a harmless coarse orthogonal complement. The known sequential pure-state testing receiver is credited to Nair–Guha–Tan (2014); the orthogonal-star refinement and its use below are the new ingredients needed for the prefactor, not just the exponent.

## 6. A viable information step between active components

Even an infinite equality policy might not by itself identify the component fast enough. We do not assume it does. Instead we show that at large canonical-profile nodes a viable exact measurement can reveal a uniformly positive amount of component information, or some components are already statistically distinguishable in its outcomes.

Suppose a node has \(k\ge2\) active components, all positive and canonical, with an infinite exact-saturating continuation for those components. Their labeled top states \(w_c\) are given by (5). Restrict attention to the span of the active labels; arbitrary other true labels may still be present in the actual experiment. Every viable measurement on this span can be extended to the full Hilbert space, with extra effects zero on active labels. The viability equations in Section 3 depend only on the normalized heights and active support, so any viable prefix can be continued on any retained nonempty subset of its components.

Choose any **viable** rank-one first measurement (all positive child profiles have some infinite exact continuation). Let \(P_c\) be its full outcome probability law when the true label is \(w_c\). Let \(A_c\) be the set of outcomes where component \(c\) stays positive and its own normalized child height vector equals the current \(h^c\). We claim uniformly as \(b\to\infty\)
\[
 P_c(A_c)\ge1-O(r^{2b}). \tag{9}
\]
An outcome eliminating \(c\) has zero probability under \(w_c\). Otherwise all amplitudes in this component are nonzero. If the component height changes, by (2) and canonicality, there exists \(j\) with child difference \(e=h'_{w_c}-h'_j\le D_{w_cj}-1\). Indeed if all child oriented differences equal their old \(D\)'s, the normalized heights are unchanged. A larger oriented difference than \(D\) is forbidden by (2). In the changed outcomes witnessed by \(j\), the magnitude of the physical amplitude ratio is
\[
 |z_j/z_{w_c}|=t_b^{D_{w_cj}}/t_{b+1}^{e}
 \ \ge\ t_b^{D_{w_cj}}/t_{b+1}^{D_{w_cj}-1}
 \ \ge\ 2^{-(m-2)} r^{m-2}\, r^{-b}.
\]
Use \(t_b\ge r^{-b}\), \(t_{b+1}\le2r^{-(b+1)}\), \(1\le D\le m-1\). Under \(P_c\) the expectation of \(|z_j/z_{w_c}|^2\) on outcomes of its nonzero component is \(\sum |z_j|^2=1\): the omitted outcomes eliminate the whole component and have both amplitudes zero. The probability of these changed outcomes is therefore \(O(r^{2b})\), uniformly; sum over at most \(m-1\) labels to get (9). A singleton has \(P_c(A_c)=1\).

Set \(c_*=\max_{i,j \text{ in different components}}|\Gamma_{ij}|<r\). Fix \(0<\epsilon_0<1\) sufficiently small that
\[
 1-\epsilon_0-(c_*+\epsilon_0)^2/(1-\epsilon_0)> (1-c_*^2)/2>0.
\]
Let \(\kappa>0\) be no more than \(\epsilon_0/(2q)\) and \((1-c_*^2)/4\). At large enough \(b\), the error in (9) is at most \(\epsilon_0/(2q)\) for all components and viable nodes.

If some pair \(P_c,P_d\) already has total variation at least \(\kappa\), the required measurement is available. If not, \(P_c(A_d)\ge P_d(A_d)-\kappa\) for every pair. Hence
\[
 P_c(A):=P_c\!\left(\bigcap_{d\text{ active}}A_d\right)\ge1-\epsilon_0
\]
for every active \(c\). **All outcomes of \(A\) have the exact same complete active-child state**: all the current active components survive and each retains its normalized height. Let \(u,v\) be the two top amplitude columns on just these outcomes, for any two distinct active components \(c,d\). Their squared norms are at least \(1-\epsilon_0\); the absolute inner product is at most \(c_*+\epsilon_0\), because the contribution from the complement has absolute value at most \(\sqrt{P_c(A^c)P_d(A^c)}\le\epsilon_0\) by Cauchy–Schwarz and the full physical inner product is \(\Gamma_{w_cw_d}\).

Rotate the outcome-coordinate space of this one group \(A\) by a unitary so that \(u\) is supported on a single new outcome coordinate. All other outcome groups remain untouched. This preserves the full measurement Gram on the active signal span. Within this group each component's label columns are fixed real multiples of its own top column, so the rotation preserves all required component height shapes on any nonzero resulting columns. It can eliminate components on some rows; those children are restrictions of the old viable state and remain viable by Section 3. The full adapted measurement is a genuine rank-one measurement on the active span, with a trivial complement extension, not a hypothetical conditional query. The selected coordinate has probability at least \(1-\epsilon_0\) under \(w_c\), and at most \((c_*+\epsilon_0)^2/(1-\epsilon_0)\) under \(w_d\). Thus the refined measurement has a pair of top laws separated by at least \(\kappa\). In all cases an exact viable first measurement exists with such a pair.

For the actual conditional law of outcomes under an active component (mixing all its label hypotheses according to their **current normalized weights within that component**), its distance in total variation from its top-law \(P_c\) is at most \((m-1)t_b^{-2}\), because all other heights are at least one below the unique top. Hence, for sufficiently large \(b\) the same chosen measurement has a pair of **actual component mixture laws** separated by at least \(\kappa/2\). This uses no assumption about the components' relative total weights.

## 7. Bounded-length concentration phase with selective stopping of constraints

Fix any desired tolerance \(\delta>0\). Take \(n=\lfloor\sqrt N\rfloor\); for all sufficiently large \(N\) it exceeds the fixed depth bounds in Sections 2 and 6. First follow any infinite exact policy in 4 through depth \(n\). We next run a bounded-length, horizon-dependent local phase. Components on which exact constraints are still imposed will be called active; the others have their profile classification frozen at the moment of deactivation. Even after deactivation the physical measurement posterior for **every** label is updated by the actual measurement. In particular no label is discarded from the ultimate decision problem.

We define the phase caps inductively. Put \(B_0=B_1=0\). Choose a common timeout tolerance \(\xi>0\) so small that \(qmK_0\xi<\delta/4\), where \(K_0\ge1\) is the fixed receiver constant. For \(k=2,\ldots,q\), after \(B_{k-1}\) has been chosen, choose
\[
 0<\tau_k<1/k,\qquad qmK_0\tau_k r^{-2 B_{k-1}}<\delta/4.
\]
Take a finite integer \(L_k\) larger than \(16/(\xi\,\tau_k^2\kappa^2)\), and put \(B_k=L_k+B_{k-1}\). All these numbers are constants for this tolerance and ensemble, independent of \(N\). They may be very large. The important direction of the induction is that the cap **after** a component is dropped is already bounded when its small-weight threshold is chosen.

At any phase history immediately freeze/deactivate any zero-weight component and any positive noncanonical component (if several, do so all at that same time). Initially after the exact prefix do this as well. If no active components remain, stop the phase with arbitrary component order. If one remains, freeze it there and make it the first component in the final receiver; call this component optimized. If \(k\ge2\) active components remain, each canonical and positive, start a stage with this count. Let \(M=\sum_{c\text{ active}}\sum_{i\in C_c}p_i\) be their total actual posterior mass, and \(q_c=(\sum_{i\in C_c}p_i)/M\) their normalized component weights. If any \(q_c<\tau_k\), freeze that component immediately as a small-weight drop and proceed to a stage with fewer components. Otherwise take a viable information measurement as in Section 6. Continue taking these exact active-component measurements, recalculating actual weights, until a component is deactivated (zero, noncanonical, or small weight on its updated posterior). At that instant start a stage with a strictly smaller active set, preserving future viability by restriction. Run at most \(L_k\) measurements in the stage. If none has required deactivation by that cap, stop the whole phase, freeze all its remaining components there and call this a timeout, choosing any order. The full phase length is at most \(B_q\). Its choices use only the known state list, exact posterior from classical history, and viable measurements; no true label or external signal is queried.

We verify the timeout mass bound. At a fixed stage-start history, condition on the true label belonging to the fixed active set at that stage. This gives an ordinary probability distribution on subsequent outcomes until the stage stops. Its component posterior weights \(q_c\) are a martingale in that distribution. Stop the posterior process once any component is deactivated, holding its last value for accounting. At every node that continues, all \(q_c\ge\tau_k\) and a pair of conditional component laws \(R_c,R_d\) is separated in total variation by at least \(\kappa/2\). For the mixture law \(R=\sum q_c R_c\), at least one of those two laws has distance at least \(\kappa/4\) from \(R\). For that component \(c\) the conditional posterior satisfies
\[
 {\mathbb E}_R|q'_c-q_c|=q_c\sum_y|R_c(y)-R(y)|\ge\tau_k\kappa/2.
\]
Terms with \(R(y)=0\) vanish. By Cauchy–Schwarz and the martingale property the expected increase of \(U(q)=\sum q_c^2\) at that step is
\[
 {\mathbb E}U(q')-U(q)=\sum_c{\mathbb E}(q'_c-q_c)^2\ge\tau_k^2\kappa^2/4.
\]
This holds also if the next outcome ends a stage; posterior weights for the *old* fixed active set are used at that moment. Since \(0\le U\le1\), the expected number of continued steps until the cap (or earlier exit) is at most \(4/(\tau_k^2\kappa^2)\). A timeout implies \(L_k\) such steps, so its conditional probability is at most \(\xi\). The stage-start histories of a fixed count \(k\) form a prefix-free family, since the active count decreases on every restarting branch. Their summed actual active masses are at most one. Thus the summed **actual active mass** at timeout histories of that count is at most \(\xi\), even allowing true labels outside the active set. Summing all counts gives at most \(q\xi\).

Freeze a component just once on every branch, when deactivated, optimized, or at timeout. Each classification uses precisely the weights and normalized heights then present, and at that time accommodates its current tied or unique top. Previously deactivated components never re-enter the concentration stage, but all labels remain in the final receiver. Every component's pre-freeze history has exact equality on its edges and, when positive, viability for its own future continuation. Consequently all fixed-depth intra-component mass estimates from Section 4 apply to each subset of freeze histories. Exact normalization of its edge potential is also conserved at this stopping forest: summing \(r^{-2b}C_{G|C}(p)\) over its freeze histories (with their possibly different depths \(b\)) equals its initial \(C_{G|C}(p_{\rm unif})\). To justify the identity, at a branching node before freeze the child's summed potential equals \(r^2\) times parent's potential by exact saturation; apply this finite sum recursively down the bounded tree, with zero-mass nodes zero. All terms are nonnegative. It follows in particular that the sum over any subset of these freeze histories, then over all components, is at most \(C_*\).

## 8. Exact leading-coefficient estimate

After the concentration phase, apply the receiver of Section 5 using the frozen classifications of **all** components. If there is an optimized component, put it first. The other components may be in any fixed order. At every terminal phase history the number \(K\) of remaining copies is at least \(N-n-B_q\). We bound the actual total final error by summing label weights and their conditional error probabilities. For an earlier freeze history, the total of each label's weights across its continuation descendants equals the weight at freeze, by POVM completeness. Thus when needed we can charge a bound uniform over those descendants back to the earlier freeze weight. This accounting does not assume anything about posterior ratios in a component after its constraints have been dropped.

**All classified top labels.** Their error bound is (7), regardless of later prior changes or component choice. Sum their actual terminal-phase weights over histories and labels (at most one in total), then divide by \(r^{2N}\). The contribution is at most
\[
 A_0(1+N)^T c_0^{2(N-n-B_q)}/r^{2N}=o(1)
\]
since \(c_0<r,\ n=o(N)\), and \(B_q\) is fixed.

**All exceptional labels.** If a component freezes at depth \(b\in[n,n+B_q]\), its aggregated exceptional mass over such freeze histories is \(O(r^{3b})\) by Section 4. There are at most \(B_q+1\) possible depths, and fixed finitely many components. Charge (6) at any descendant with at most \(B_q\) further phase copies after freeze, using \(K\ge N-b-B_q\). After dividing by \(r^{2N}\) the summed error contribution is bounded by
\[
 O\big((1+N)^T r^{-2 B_q}\sum_{b=n}^{n+B_q}r^{-2b}r^{3b}\big)=o(1)
\]
since \(n=\lfloor\sqrt N\rfloor\). This covers ties, zero components, and noncanonical profiles without ever conditioning the true label away.

**Leading low labels of noncanonical deactivations.** Such freeze histories had aggregate leading low mass \(O(r^{3b})\) by Section 4. Use (8) and the identical bounded-length charge, giving \(o(1)\) normalized error.

**Leading low labels of small-weight drops.** At the freeze history of a drop in a stage of count \(k\), its component mass is less than \(\tau_k M\), and its total leading low mass is at most \(m t_b^{-2}\) times its component mass, hence at most \(m r^{2b}\tau_k M\). At most \(B_{k-1}\) further phase copies will be used because at least one active component has been dropped. Apply (8) with \(K\ge N-b-B_{k-1}\). The normalized error charge at this freeze history is at most \(m K_0\tau_k r^{-2B_{k-1}} M\). Drop histories of a fixed stage count are prefix-free (there is at most one small-weight drop causing departure from that stage on any branch), so their summed \(M\)'s are at most one. By the threshold choice, sum over all stage counts to get total \(<\delta/4\).

**Leading low labels on timeouts.** At the terminal phase history \(b\), their mass in all the remaining active components is at most \(m r^{2b}M\). There are no further phase copies before the receiver. Use (8) with \(K=N-b\). The normalized error charge is at most \(mK_0 M\). The total active timeout mass is at most \(q\xi\); the contribution is \(<\delta/4\).

**Leading low labels of the optimized component.** This component is canonical with unique top (or singleton); it is frozen *when the phase ends* and put first. No additional measurement precedes its star. For its leading neighbor \(v\), \(p_v=t_b^{-2}p_w\); each edge harmonic is exactly \(\gamma_b p_v\), \(\gamma_b=t_b^2/(1+t_b^2)\). Its conditional error is exactly \(r^{2(N-b)}\), including success on a last-copy identifying star outcome. Thus its normalized charge across all such terminal histories is at most
\[
 \sum_{\rm optimized\ freezes} r^{-2b}\sum_{v\sim w}p_v
 \le\gamma_n^{-1}\sum_{\rm optimized\ freezes} r^{-2b}C_{G|C}(p)
 \le\gamma_n^{-1}C_*.
\]
The last inequality is the stopped normalized potential identity in Section 7. The factor tends to one.

These categories exhaust all label-weight contributions on every actual phase terminal history. If no components survive, only nonoptimized categories occur. Combining them proves
\[
 \limsup_{N\to\infty} L_N/r^{2N}\le C_*+\delta/2.
\]
The actual strategy depends on the desired fixed tolerance through only finitely many concentration-phase caps, and on \(N\) through the initial exact-prefix length. No limit interchange with unbounded stopping on any finite experiment is asserted. As \(\delta>0\) was arbitrary, the lower bound \(L_N\ge E_N\) and the collective coefficient give 2. This completes the general theorem.

## 9. Priority and relation to the original problem

The original Vienna/OQP31 asks asymptotic attainment of the collective optimum by individual measurements for finite cyclically geometrically uniform pure-state ensembles; the ratio formulation appears explicitly in the March 2026 Formal Conjectures issue #3448. Yuxuan Zhang's November 5 2026 author manuscript, The error prefactor for sequential discrimination of trine states (https://yuxuanzhang1995.github.io/assets/pdf/agentic/trine-error-prefactor-v1.1.pdf), already disproves the universal ratio-one assertion, with exact trine ratio two. We do **not** claim a new disproof of OQP31 or the trine result. Instead the theorem above classifies, for every equal-prior finite pure ensemble, exactly when the ratio is one and proves a strict asymptotic gap in every rejected case. This includes the whole original cyclically geometrically uniform class, with disconnected maximum graphs as well as connected ones, and nonsymmetric ensembles.

Known exact binary adaptive measurements: Acin et al., PRA 71, 032338 (2005). The sequential testing receiver and common pure-state asymptotic **exponent** are due to Nair, Guha and Tan, PRA 89, 032318 (2014), arXiv:1212.2048. These are credited; the exponent alone cannot imply the ratio-one classification. The earlier manuscript PROOF.md established the uniform all-prior collective expansion and pair harmonic inequalities used here, and the connected companion supplies the detailed compactness and component-internal metric proof. Their exact mathematical audits are retained.

Bounded primary search under adaptive pure-state individual/collective error prefactor equality, maximum-overlap graph, and geometrically uniform asymptotic coefficient located the prior trine theorem, known binary and exponent results, multiple-copy local/global two-state investigations, two-copy trine results, and asymptotic attainability/error-exponent tables, but no exact general ratio-one decision criterion. This is not an exhaustive priority claim. We make no claim yet for arbitrary nonuniform priors, mixed-state signals, or exact prefactors of all negative cases. Independent audit and strict source verification are needed before external publication.
