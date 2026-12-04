# A finite criterion for asymptotically lossless individual discrimination of pure states

Private mathematical companion, 2026-12-04 UTC. The previous two pinned notes in this directory give the uniform collective prefactor, first-separated-copy characterization, and the exact negative-equi-overlap prefactor. The original Vienna/OQP31 universal ratio-one conjecture for geometrically uniform states was already disproved by Yuxuan Zhang's November 5, 2026 trine theorem; **we do not claim that disproof anew**. Here we go beyond the equi-overlap case and give a necessary and sufficient finite criterion for the full ratio-one property whenever the maximum-overlap graph is connected. This is a mathematical theorem, not yet formally verified.

## 1. Statement and definitions

Fix \(m\ge2\) distinct normalized pure-state rays \(\psi_1,\ldots,\psi_m\) in a finite-dimensional complex Hilbert space, with uniform prior \(p_i=1/m\). Set
\[
\Gamma_{ij}=\langle\psi_i,\psi_j\rangle,\qquad
r=\max_{i\ne j}|\Gamma_{ij}|\in(0,1),
\]
and let \(G\) be the graph with an edge \(ij\) exactly when \(|\Gamma_{ij}|=r\). Assume throughout that \(G\) is connected. The inner product is conjugate-linear in the first variable. Restrict all local effects to the span of the signal states; effects on its orthogonal complement are irrelevant.

The actual collective error \(E_N\) and the fully sequential error \(L_N\) have the same meanings as in PROOF.md: arbitrary POVMs on \(N\) copies or arbitrary adaptive one-copy-at-a-time POVMs and final classical decision, respectively; no retained quantum memory. Priors after a local outcome are unnormalized, with update \(p_i(y)=p_i\langle\psi_i,M_y\psi_i\rangle\). Put
\[
h(a,b)=\frac{ab}{a+b},\qquad
C(p)=C_G(p)=\sum_{ij\in E(G)}h(p_i,p_j),
\]
with zero-denominator convention. Aggregate over all histories at any depth \(n\) to get \(C_n\). The pinned PROOF.md §§2–3 proves
\[
 E_N/r^{2N}\longrightarrow C_0:=C((1/m)_i)=|E(G)|/(2m)>0, \tag{C1}
\]
and the lower bound for any finite prefix of length \(n\), granting an arbitrary collective remainder of length \(N-n\),
\[
 L_N\ge
 \frac{r^{2(N-n)}\inf_{\text{all }n\text{ actual local steps}}C_n}
      {1+\binom m2 r^{N-n}/2}. \tag{C2}
\]
The same note proves for every actual single-copy measurement and every nonnegative vector \(p\),
\[
\sum_y h(p_i(y),p_j(y))\ge |\Gamma_{ij}|^2h(p_i,p_j). \tag{C3}
\]
In particular the prefix cost \(r^{-2n}C_n\) is nondecreasing under any actual policy.

**Theorem.** Under the connectedness and uniform-prior assumptions, the following are equivalent:
1. \(\liminf_{N\to\infty}L_N/E_N=1\).
2. \(\lim_{N\to\infty}L_N/E_N=1\).
3. For every finite depth \(n\) there is an actual \(n\)-step policy with aggregate \(C_n=r^{2n}C_0\).
4. There is a single infinite adaptive local policy (each node a finite rank-one POVM) whose every finite prefix has exact aggregate \(C_n=r^{2n}C_0\).
5. The finite cone-viability test of Section 5 below accepts the Gram matrix.

Whenever these conditions hold, a phase choice of the state vectors makes all offdiagonal Gram entries strictly positive real, and there is a metric \(D\) on the labels with positive integer values on distinct labels such that
\[
\boxed{\Gamma_{ij}=r^{D_{ij}}\quad(i\ne j),\quad
D_{ij}\le \operatorname{dist}_G(i,j),\quad
D_{ij}\equiv\operatorname{dist}_G(i,j)\pmod2.} \tag{C4}
\]
In particular the maximum graph is bipartite; each nonedge has overlap at most \(r^2\); every distance-two pair has **exactly** overlap \(r^2\). Otherwise, if the finite test rejects, some finite prefix has a strictly positive normalized cost gap, and \(\liminf L_N/E_N>1\).

For algebraic complex Gram entries (hence algebraic \(r\)), the test is an exact terminating decision algorithm in principle, using finite cone feasibility and univariate semialgebraic quantifier elimination. For arbitrary real parameters it is a mathematical finite reduction with those real coefficients, not a claim of effective computation without a representation of the coefficients.

This theorem includes all connected geometrically uniform ensembles and many nonsymmetric ensembles. It does not require quantum measurements on two copies at once. It does not address disconnected maximum-overlap graphs, nonuniform initial priors, or mixed states.

## 2. From asymptotic error to exact infinite prefix saturation

By (C2) and (C1), condition 1 implies
\[
\inf C_n=r^{2n}C_0
\]
for each fixed \(n\), since (C3) supplies the opposite lower bound. We justify that every such infimum is attained by finite rank-one measurement trees with a common branching cap independent of \(n\).

For any remaining number \(s\) of local steps, the value function \(V_s(p)=\inf C_s\) from initial weights \(p\) is concave and continuous. Indeed, for each fixed adaptive tree, the terminal unnormalized posterior vectors depend linearly on \(p\) (with the tree's choices fixed at each outcome), and \(C\) is concave and homogeneous of degree one. The aggregate cost is concave; the infimum over trees remains concave. Moreover \(h(a,b)\) is \(1\)-Lipschitz in each coordinate on the nonnegative quadrant (its positive-denominator partial derivatives are in \([0,1]\); extend by continuity at zero). The sum over edges has a finite Lipschitz constant in the \(\ell^1\) norm. Aggregation over histories preserves the summed \(\ell^1\) bound, since each true label has total conditional history probability one. Thus all tree costs, and their infimum, have a common finite Lipschitz constant.

Induct on \(s\), using dynamic programming with continuation value \(V_{s-1}\). At one node a spectral refinement of any effect into rank-one effects cannot increase the continuation value by concavity and homogeneity. This also holds for general outcome spaces: take the trace-dominated positive matrix-valued density as in PROOF.md §3, then a measurable spectral refinement, obtainable by sorting eigenvalues and applying a fixed pivot order to choose bases in repeated eigenspaces. The zero effect contributes zero.

Let \(d\) be the signal span dimension. A rank-one effect is a nonnegative weight times a unit-ray projector \(P_\xi\). Its continuation cost per unit trace is \(V_{s-1}((p_i|\langle \xi,\psi_i\rangle|^2)_i)\), a continuous function of the unit ray. Thus the set of pairs consisting of the Hermitian matrix \(P_\xi\) and this scalar is compact. Its convex hull is compact by finite-dimensional Carathéodory. Completing a POVM fixes the first coordinate after division by total trace \(d\). The minimum scalar on this compact fiber is attained by at most \(K=d^2+2\) such pairs (a conservative Carathéodory bound). This finite measurement and the inductively attaining continuations attain \(V_s(p)\). Every genuine continuous-outcome measurement has a refined integral in the same convex hull, so it cannot give a lower infimum. The rank-one refinement is physical and admits zero padding to exactly \(K\) effects.

The set of ordered \(K\)-tuples of rank-at-most-one positive semidefinite matrices summing to the identity is compact. At a finite tree of depth \(n\), choose one such tuple at each of its finitely many nodes; the terminal aggregate \(C_n\) is continuous in these tuples because the probabilities are finite products of actual effect expectations. For every \(N\), choose an attaining depth-\(N\) tree. Every prefix of this tree attains exact saturation: by (C3) its normalized cost cannot decrease, so a larger prefix cost would force a larger terminal cost. Extend each tree arbitrarily beyond depth \(N\) by rank-one measurements. A diagonal compactness subsequence over the countably many nodes of the common \(K\)-ary tree gives one infinite policy. For each fixed finite depth, its cost is the limit of the exact-saturating prefixes, hence exact. This proves 1⇒3⇒4; 2⇒1 and 4⇒3 are immediate.

In particular if condition 4 fails, some finite \(n\) has a strictly positive gap by compact attainment, so (C1)–(C2) show a strict lower asymptotic ratio, rather than merely failure to exhibit a strategy.

## 3. Structure forced by exact infinite saturation

Fix an infinite rank-one saturating policy. For a single edge \(ij\), exact equality in (C3) at a positive-posterior node is equivalent to equality in both the effect-wise fidelity bound and the weighted Cauchy–Schwarz bound in PROOF.md §3. In detail put
\[
u=\frac{\sqrt{p_i p_j}}{p_i+p_j},\quad
A_y=p_i(y)+p_j(y),\quad
u_y=\frac{\sqrt{p_i(y)p_j(y)}}{A_y}
\]
when the denominators are positive. Equality requires \(u_y=ru\) at every outcome with \(A_y>0\) and aligned phase in the rank-one effect-wise Gram factorization. Nonnegativity of every edge deficit and every history deficit means exact aggregate saturation forces each such individual equality at every nonzero node. Because \(G\) is connected, every nonzero first outcome has positive entries on every label; the same holds inductively at all nonzero histories. With the span restriction, an effect row whose amplitudes all vanish is the zero effect and may be discarded.

Write the amplitude row of any rank-one POVM effect as \(z_y=(z_{yi})\), so that its probabilities on the pure states are \(|z_{yi}|^2\) and the physical completeness relation is
\[
 \Gamma_{ij}=\sum_y\overline{z_{yi}}z_{yj}. \tag{C5}
\]
At the first measurement, choose any nonzero row and rephase each \(\psi_i\) so that this row is positive real. Equality of the fidelity triangle inequality on maximal edges then forces all their Gram entries to equal the positive real \(r\). For every other nonzero first row, each maximal edge has aligned phases, and connectedness forces a common row phase; remove it to make the whole row positive. Relation (C5) now makes **every** offdiagonal Gram entry positive real. They are strictly less than one by distinctness of rays. The same argument with the same fixed gauge applies to every nonzero row of every later saturating measurement.

Define
\[
 a_n=\operatorname{arcosh}(r^{-n}),\qquad
 t_n=e^{a_n}=r^{-n}+\sqrt{r^{-2n}-1}.
\]
Uniform prior means \(u=1/2\) initially. By edge-wise equality, at each depth \(n\) and every positive history the edge pair's \(u_n=r^n/2\). Hence, for \(n\ge1\), the logarithms of prior square-root ratios satisfy
\[
 \left|\log\sqrt{p_i/p_j}\right|=a_n\qquad(ij\in E(G)).
\]
Connectedness therefore gives a uniquely normalized integer height vector \(h\), with \(\min_i h_i=0\), such that
\[
 p_i=c\,t_n^{2h_i}\quad(c>0),\qquad |h_i-h_j|=1\quad(ij\in E(G)). \tag{C6}
\]
In particular the graph is bipartite. The set of such normalized heights is finite because their entries are bounded by the graph diameter. All pair differences have parity equal to the length of any path between the labels.

For each pair of distinct labels define
\[
 D^{(n)}_{ij}=\max_{\text{positive histories at depth }n}|h_i-h_j|.
\]
It lies between zero and the graph distance, and has the parity of that distance. It is positive at depth 1: otherwise the two labels have equal posterior weights in every outcome of the first uniform-prior measurement, so their positive amplitude columns coincide, contradicting \(\Gamma_{ij}<1\). A nonzero height difference propagates to some positive child, since the sum of child weights on each label equals its parent weight. Thus all \(D^{(n)}_{ij}\) remain positive.

These integer maxima eventually become nondecreasing. In fact
\[
a_n=n\log(1/r)+\log(1+\sqrt{1-r^{2n}}),\qquad
a_{n+1}-a_n\longrightarrow\log(1/r).
\]
For all sufficiently large \(n\), uniformly for integers \(1\le d\le\operatorname{diam}G\), one has \(d a_n>(d-1)a_{n+1}\). Choose a positive history with \(|h_i-h_j|=D^{(n)}_{ij}=d\) and orient so \(h_i>h_j\). If all children had \(h'_i-h'_j\le d-1\), then
\[
 p_i=\sum_y p_i(y)\le t_{n+1}^{2(d-1)}\sum_y p_j(y)
      < t_n^{2d}p_j=p_i,
\]
a contradiction. Hence \(D^{(n+1)}_{ij}\ge d\). Each bounded sequence stabilizes; use a common sufficiently large depth for all pairs, and denote the limiting positive integers by \(D_{ij}\).

Now take any arbitrarily large \(n\) after stabilization and a history realizing this maximum, oriented as \(h_i-h_j=D_{ij}=D>0\). Each nonzero child has edge-height representation (C6); set \(e=h'_i-h'_j\le D\). The corresponding positive single-copy amplitude ratio is
\[
 z_{yi}/z_{yj}=\exp(e a_{n+1}-D a_n).
\]
For \(e=D\) it equals \(q_n=\exp(D(a_{n+1}-a_n))\to r^{-D}\). For all \(e\le D-1\) it is at most \(\epsilon_n=q_n e^{-a_{n+1}}\to0\). In the latter outcomes
\[
 \sum z_{yi}^2\le \epsilon_n^2\sum z_{yj}^2\le\epsilon_n^2,\qquad
 \sum z_{yi}z_{yj}\le\epsilon_n\sum z_{yj}^2\le\epsilon_n.
\]
In the former outcomes their product equals \(q_n^{-1}z_{yi}^2\). Since \(\sum_y z_{yi}^2=1\), (C5) gives
\[
 |\Gamma_{ij}-q_n^{-1}|\le \epsilon_n+q_n^{-1}\epsilon_n^2.
\]
Letting \(n\) grow proves \(\Gamma_{ij}=r^{D_{ij}}\). Although the oriented realizing history may differ with \(n\), the real Gram entry is symmetric and fixed, so the estimate applies unchanged.

Symmetry and positivity of \(D\) are immediate; the triangle inequality holds by taking the maximum of the height pseudometrics at a common stabilized depth, with \(D_{ii}=0\). The distance and parity constraints follow from (C6). This proves (C4). A nonedge has \(D_{ij}\ge2\) because otherwise its overlap would be the maximal \(r\), and a pair at graph distance two has \(D_{ij}=2\). These consequences are important for the sufficiency proof: an arbitrary first-copy height-gram cone alone does not imply them.

A further exact identity for **all** pairs under the infinite saturation policy is
\[
 \sum_{\text{histories at depth }n}\sqrt{p_i p_j}
   = r_{ij}^{\,n}/m,\qquad r_{ij}=\Gamma_{ij}>0. \tag{C7}
\]
Indeed at every node the positive amplitude rows obey (C5), so conditional aggregation of the square-root product multiplies it by \(r_{ij}\); iterate.

## 4. The nontrivial converse: rescue rare tied maxima

We prove that the infinite policy in condition 4 implies full asymptotic error ratio one. In general it is **not** enough simply to use its terminal MAP decision: ties at local maxima can carry leading-order error. The argument below modifies only rare terminal-prefix tie branches, using a vanishing relative number of remaining copies.

At a positive history of depth \(N\) under the unmodified equality policy, (C6) gives
\[
 C(p)=\gamma_N\sum_v d_+(v)p_v,\qquad
 \gamma_N=\frac{t_N^2}{1+t_N^2}\longrightarrow1, \tag{C8}
\]
where \(d_+(v)\) is the number of graph neighbors of \(v\) with larger height. Indeed each edge joins heights differing by one and contributes \(\gamma_N\) times the lower vertex weight. Choose one MAP winner \(w\). The actual MAP error \(\sum_{v\ne w}p_v\) is bounded by \(C(p)/\gamma_N\), plus the mass of lower-height vertices having no higher neighbor, plus the nonchosen tied global maxima.

A vertex \(v\) with lower height than \(w\) and no higher neighbor cannot be adjacent to \(w\). Since its height is at least one smaller, 
\[
 p_v\le t_N^{-1}\sqrt{p_vp_w}.
\]
By (C4), \(r_{vw}\le r^2\), and by (C7) and \(t_N^{-1}\le r^N\) its aggregate contribution over all histories, summing the finitely many possible pairs, is \(O(r^{3N})\). This also bounds the same contribution restricted to any subset of paths.

Let \(J=\lfloor\sqrt N\rfloor\) and \(n=N-J\), and use the unmodified exact-equality policy through depth \(n\). Thereafter:

* If the posterior at depth \(n\) has two or more tied highest labels \(S\), ignore the other labels and apply the sequential testing receiver to the set \(S\) on the remaining \(J\) copies.
* If the posterior has a unique highest label, continue the original equality policy for the remaining \(J\) copies and make a MAP decision.

Both are genuine local adaptive choices on fresh copies. No quantum state is carried between copies.

### 4.1. Error on the rescued prefix histories

Every pair of tied highest labels is a nonedge (adjacent heights differ by one), and hence has overlap at most \(r^2\). At a history with \(s\ge2\) top labels of common weight \(p_*\), their sum \(s p_*\) is at most \(2\sum_{i<j\in S}\sqrt{p_ip_j}\). By (C7) the total top mass across all tie-prefix histories is \(O(r^{2n})\). Every lower label has weight at most \(t_n^{-2}p_*\), so the aggregate mass of all ignored labels is \(O(r^{4n})\).

For completeness the sequential testing receiver is the known local Chernoff-exponent scheme of Nair, Guha and Tan, *Realizable receivers for discriminating coherent and multicopy quantum states near the quantum limit*, PRA 89, 032318 (2014), arXiv:1212.2048 §Sequential Testing receiver, Eq. (17). Order the candidate labels of \(S\), repeatedly measure the projector onto the currently tested pure state versus its complement, advance to the next label whenever the complement is obtained, and output the current label at the end. A true tested state is never rejected. Before reaching the true label, each acceptance outcome for a wrong candidate has probability at most \(r^4\). A failure path contains at most \(|S|-2\le m-2\) rejection outcomes, hence at least \(J-m+2\) wrong acceptance outcomes, which bounds its probability by \(r^{4(J-m+2)}\). The number of such binary paths is at most \(\sum_{\ell=0}^{m-2}\binom J\ell\). Thus, for fixed \(m,r\), the conditional failure probability on any true top label is \(O(J^m r^{4J})\).

The total modified-policy error on all rescued histories is therefore
\[
 O(r^{4n})+O(r^{2n} J^m r^{4J})=o(r^{2N}), \tag{C9}
\]
since \(N=n+J\), \(J\to\infty\) and \(J=o(n)\).

### 4.2. New terminal ties on the nonrescued histories

It remains to bound tied global maxima at terminal depth \(N\) which arise from a **unique** global maximum at the prefix depth \(n\). Fix two possible distinct tied terminal labels \(i,k\); they are nonadjacent, so \(r_{ik}\le r^2\). On any prefix branch, the sum of terminal weights \(p_i^N\) over its descendants where the two labels tie is at most \(\min(p_i^n,p_k^n)\), since each label's total weight across descendants is preserved. (Here superscripts denote depth, not powers.)

There are three cases.

**Case 1: unequal heights of \(i,k\) at the prefix.** Then
\[
 \min(p_i^n,p_k^n)\le t_n^{-1}\sqrt{p_i^n p_k^n}.
\]
Aggregation by (C7) is \(O(r^{3n})=o(r^{2N})\) because \(n-2J\to\infty\).

**Case 2: equal prefix heights below the unique prefix top \(w\), with at least one of \(i,k\) nonadjacent to \(w\).** Apply the same bound with that label and \(w\), since its height is at least one below \(w\); the weight of the equal lower pair is bounded by this quantity. Summing the finitely many possible \(w\) and all histories again gives \(O(r^{3n})\).

**Case 3: both \(i,k\) are adjacent to the unique prefix top \(w\).** They have height \(h_w-1\) initially at depth \(n\), and since they are globally highest at the terminal tie, \(w\) has height one below both at depth \(N\). Also the pair \(i,k\) is at graph distance exactly two, so \(r_{ik}=r^2\) by (C4). We use this exact equality rather than just the upper bound.

Condition on any full positive history at depth \(b\ge n\), with true label \(w\). For \(j=i,k\), the current edge sign is \(\sigma_j=h_j-h_w\in\{-1,1\}\). At the next outcome its sign is \(\sigma'_j\in\{-1,1\}\). The two possible positive amplitude ratios are
\[
 R_j=z_j/z_w=t_{b+1}^{\sigma'_j}t_b^{-\sigma_j}.
\]
Under the true-\(w\) conditional outcome law the weights are the squared amplitude \(z_w^2\), summing to one. Equation (C5) gives
\[
 \mathbb E_w R_i=\mathbb E_w R_k=r,\quad
 \mathbb E_w R_i^2=\mathbb E_w R_k^2=1,\quad
 \mathbb E_w R_iR_k=\Gamma_{ik}=r^2. \tag{C10}
\]
Each \(\sigma'_j\) is a two-valued variable whose law is uniquely determined by the mean \(r\) of its two distinct possible \(R_j\) values, so its transition probabilities depend only on \(b\) and the current sign \(\sigma_j\), not the rest of the history. The last equality in (C10) is zero covariance of \(R_i,R_k\). For two-valued variables with distinct possible values, this is precisely independence (expand \(R_j\) as a constant plus a nonzero multiple of its high-value indicator). Hence the conditional two-sign transition law is the product of their separate laws for every full history. Iterating this fact, even though the measurement choices may depend on the entire history, shows that the two terminal signs are independent under true \(w\), conditional on the fixed prefix history. Explicitly, the induced two-sign process has the product transition kernels because those kernels do not depend on any other history information.

Both signs start low at depth \(n\). Preservation of label weights gives the exact conditional likelihood martingale relation
\[
 \mathbb E_w(p_j^N/p_w^N)=p_j^n/p_w^n=t_n^{-2}.
\]
Indeed the conditional probability of any descendant under true \(w\) is \(p_w^N/p_w^n\), and summing its ratio gives \(p_j^n/p_w^n\). All weights are positive on every nonzero outcome. If the final sign is high, the ratio is \(t_N^2\); positivity therefore bounds each low-to-high probability by \(t_n^{-2}t_N^{-2}\). By independence the probability of both final signs being high is at most \(t_n^{-4}t_N^{-4}\).

At every tied terminal history for \(i,k\), both final signs relative to \(w\) are high, and \(p_i^N=t_N^2p_w^N\). Thus the total tie mass on descendants of this prefix is at most
\[
 p_w^n\,t_n^{-4}t_N^{-2}.
\]
Summing over prefix histories and possible \(w\) bounds it by \(O(r^{4n+2N})=o(r^{2N})\).

These three cases exhaust all positive prefix histories with unique top. Summing over finitely many possible terminal pairs bounds the total mass of their nonchosen tied maxima by \(o(r^{2N})\); if \(s\ge2\) labels tie at a terminal history, the \((s-1)p_*\) nonchosen mass is at most its sum of pair tie masses \(\binom{s}{2}p_*\). This avoids any unjustified neglect of ties.

### 4.3. Completion

On the nonrescued terminal histories, the first term of the MAP upper bound (C8) is at most the *entire* unmodified equality policy cost \(r^{2N}C_0/\gamma_N\), by nonnegativity, since the continuation on those branches has not changed. Lower local maxima add \(O(r^{3N})\), and terminal tied maxima add \(o(r^{2N})\) by the preceding cases. Add (C9). The actual modified individual strategy has error
\[
 L_N\le r^{2N}C_0/\gamma_N+o(r^{2N}).
\]
By (C1) and the trivial \(L_N\ge E_N\), this proves condition 2. The equivalence is now established except for the finite test.

## 5. Finite cone-viability decision

A phase gauge making the maximal-edge Gram entries positive must exist, and then all Gram entries must be positive real by Section 3. Test these conditions first. The gauge, if it exists, can be constructed by propagating phases along a fixed spanning tree, checking every edge; a common overall phase does not affect the Gram. If this test fails or the graph is not bipartite, reject. Let
\[
 \mathcal H=\{h\in\mathbb Z_{\ge0}^m:\min h=0,\ |h_i-h_j|=1
      \text{ for every }ij\in E(G)\}
\]
be the finite set of normalized heights. For each \(n\ge1,\ h\in\mathcal H\), and \(B\subseteq\mathcal H\), define the finite cone feasibility predicate
\[
 \mathcal F_n(h,B):
 \quad
 \Gamma\in\operatorname{cone}
 \left\{v_{n,h,g}v_{n,h,g}^{T}:g\in B\right\},
 \quad
 (v_{n,h,g})_i=\frac{t_{n+1}^{g_i}}{t_n^{h_i}}. \tag{C11}
\]
Coefficients of the cone are nonnegative reals. This is an exact linear feasibility test on the full real Gram entries, not just on the graph edges.

For a parent prior \(p_i=c t_n^{2h_i}\), every child of a zero-loss rank-one measurement has actual posterior \(p'_i=c' t_{n+1}^{2g_i}\). Its positive amplitude row is therefore \(\sqrt{c'/c}\,v_{n,h,g}\). Grouping rows with the same \(g\) yields (C11), via physical completeness (C5). Conversely a conic representation in (C11) gives positive amplitude rows by multiplying each listed \(v\) by the square root of its nonnegative coefficient. Their full Gram equals that of the signal states, so as in PROOF.md §4 they arise by pulling coordinate projections back along the Gram isometry, giving an actual finite rank-one local POVM. Nonzero children have their listed \(g\), hence exactly the required \(u_{ij}'=ru_{ij}\) on each edge. Its positive rows also saturate the fidelity triangle equality. Thus (C11) is equivalent to one exact zero-loss actual step with all nonzero children in the allowable set \(B\). There is no arbitrary posterior transition assumption.

The same initial test, at \(n=0\), has \(t_0=1\) and all priors equal; use \(v_{0,0,g}=t_1^{g}\) with the zero height vector, even though the zero height is not in \(\mathcal H\). Let \(f_n(B)=\{h\in\mathcal H:\mathcal F_n(h,B)\}\).

We next show that the infinite tail of the Boolean maps \(f_n\) is eventually constant. Write \(s=r^{-n}\) and \(t(s)=s+\sqrt{s^2-1}\) for \(s\ge1\). In (C11) replace \(t_n,t_{n+1}\) by \(t(s),t(s/r)\). For fixed \(h,B\), feasibility is expressible as existence of finitely many nonnegative coefficients and real \(t,t'\ge1\) with
\[
 t^2-2st+1=0,\qquad {t'}^2-2(s/r)t'+1=0,
\]
and the finitely many full Gram equations. Multiplication by positive powers of \(t\) clears all negative exponents, leaving polynomial equations and inequalities with the given real coefficients. The roots selected by \(t,t'\ge1\) are exactly the desired larger roots (the double root at \(s=1\) is harmless). By the Tarski–Seidenberg theorem the set of \(s\ge1\) where this predicate is true is a univariate semialgebraic set, hence a finite union of intervals and points. Its truth value is therefore constant for all sufficiently large \(s\). There are only finitely many \((h,B)\), so choose a common threshold and \(n_0\ge1\) with \(r^{-n_0}\) larger than it. Then \(f_n=f_\infty\) for every \(n\ge n_0\). This uses no extrapolation from numerical tests.

The finite monotone Boolean map \(f_\infty\) has a greatest fixed point \(B_\infty\), found by iterating it from \(\mathcal H\) downward until stabilization (at most \(|\mathcal H|\) strict decreases). A state \(h\) at any depth \(n\ge n_0\) supports an infinite zero-loss continuation exactly when \(h\in B_\infty\): necessity follows by membership in every finite-horizon viability iterate \(f_\infty^k(\mathcal H)\); sufficiency follows by choosing one physical conic witness to children in the fixed set at each actual step. Work finitely backwards to depth 1 with \(B_b=f_b(B_{b+1})\) for \(b=n_0-1,\ldots,1\), taking \(B_{n_0}=B_\infty\).

Finally accept exactly when
\[
 \Gamma\in\operatorname{cone}\{t_1^g(t_1^g)^T:g\in B_1\}. \tag{C12}
\]
By (C11) and its initial counterpart, this is equivalent to an actual finite-branching infinite saturating policy. It proves 4⇔5. If all Gram components are algebraic, exact real algebraic arithmetic and quantifier elimination give the semialgebraic intervals/points and a usable threshold; iterating \(r^{-n}\) eventually exceeds it. Every other step is finite exact testing. No useful complexity bound for this very large theoretical decision procedure is asserted.

## 6. Examples and distinction from first-copy attainability

First, a useful positive class consists of any connected maximum-graph subset of a binary product code with a common overlap \(r\). More precisely take two normalized pure states \(\phi_0,\phi_1\) with positive overlap \(r\), and signals \(\psi_i=\bigotimes_{l=1}^d\phi_{\sigma_{il}}\) for distinct binary words. Suppose the maximum overlap is \(r\) (there are Hamming-one pairs) and the graph of these Hamming-one pairs on the selected codewords is connected. Each fresh copy can be measured by the product of binary adaptive POVMs on its internal factors, using only each factor's own previous outcomes and an auxiliary uniform binary prior for that factor. The measurements preserve its binary harmonic cost exactly: for positive prior weights \(a,b\), choose \(t>1\) with \(t+t^{-1}=(a+b)/(r\sqrt{ab})\); the two amplitude-ratio candidates are \(R_\pm=\sqrt{b/a}\,t^{\pm1}\). They bracket \(r\) strictly, since their quadratic is \(\lambda^2-(1+b/a)\lambda/r+b/a\), whose value at \(r\) is \(r^2-1<0\). Weights summing to one with mean \(r\) then have second moment one by that equation. The two positive amplitude rows of these ratios give the actual binary Gram factorization, hence a binary POVM whose posterior ratios satisfy the desired equality. Iterating from uniform gives factor posterior amplitude ratios \(t_n^{\pm1}\). For two codewords on a maximal edge, all other factors' likelihoods cancel identically, and the differing factor has exactly this ratio and positive Gram phase. The product measurements therefore saturate every maximal-edge cost. Condition 4 holds, so the full local error ratio is one by the theorem, even if some words of the full hypercube are missing. A direct independent final bit-readout followed by a codeword decision need not attain the correct prefactor on such incomplete codes; Section 4 is what repairs the rare tied cases.

Second, there are actual **cyclically geometrically uniform** states for which the first-separated-copy ratio is one, yet the full individual ratio is strictly larger than one. Set \(m=4,r=4/5,t_1=2\). Use two vectors \(v=(1,2,1,2)\), \(w=(1,2,4,2)\), and their four cyclic shifts as positive amplitude row prototypes. For each prototype \(u\), let
\[
 G_u=\frac1{\|u\|^2}\sum_{\tau\in C_4}(\tau u)(\tau u)^T.
\]
Both matrices have all diagonal entries one and nearest cyclic neighbor entries \(4/5\): the respective adjacent cyclic dot sums are \(8\) with norm squared \(10\), and \(20\) with norm squared \(25\). Opposite vertex entries are \(1\) and \(16/25\), respectively. Let \(\Gamma=\tfrac14G_v+\tfrac34G_w\). This is a positive semidefinite Gram with diagonal one, adjacent overlap \(4/5\), opposite overlap \(73/100<4/5\). Thus actual distinct normalized pure columns realize it, and cyclic invariance supplies a unitary cyclic orbit by the Gram isometry. Every prototype has adjacent ratios \(2\) or \(1/2\), so its displayed positive row decomposition is precisely the first-step cone condition from PROOF.md §4. The first-separated-copy ratio equals one. But its connected maximum graph is the four-cycle, and the opposite graph-distance-two overlaps equal \(73/100\ne (4/5)^2=16/25\). Necessary condition (C4) fails; therefore the full adaptive individual-to-collective asymptotic error ratio has liminf strictly larger than one. This shows that checking only the first local measurement is insufficient, even on the original cyclic unitary class.

## 7. Prior work, exact scope and audit status

The original IQOQI Problem 31 asks about asymptotic individual-copy attainment of a collective optimum for cyclically geometrically uniform states; the natural ratio interpretation is explicit in the March 2026 Formal Conjectures issue #3448, and already refuted by Yuxuan Zhang's November 5, 2026 trine theorem (see the prior pinned notes). Our new theorem is instead a complete exact decision criterion for all equal-prior pure ensembles with connected maximum-overlap graph. It accommodates both positive and negative cases and proves a full necessity/sufficiency for that broad class. We explicitly do not claim a complete classification of disconnected maximum-overlap graphs. The known fact that arbitrary pure ensembles attain the collective error **exponent** by a local testing receiver is credited to Nair, Guha and Tan, arXiv:1212.2048, PRA 89, 032318 (2014); their Eq. (17) bound is used only in the rare-tie rescue step, not claimed as new. The binary exact finite-\(N\) result is due to Acín et al., PRA 71, 032338 (2005).

A bounded primary-literature search for maximum-overlap-graph criteria, cyclic GU asymptotic prefactors, and adaptive pure-state discrimination found the foregoing known exponent and binary results, the prior trine ratio-two disproof and one/two-copy studies, but no matching connected-graph full-prefactor necessity/sufficiency and finite cone decision procedure. This is not an exhaustive claim of publication priority. Actual arbitrary one-copy measurements are treated by the compact rank-one refinement argument; the construction never assumes arbitrary independent binary likelihoods except when their physical joint Gram identity forces them in (C10). All mathematical statements remain private pending independent adversarial audit and strict formalization. 

