# Complete ratio-one classification for arbitrary positive prior weights

Private mathematical extension, 2026-12-04 UTC, to ALL-MAX-GRAPH-CLASSIFICATION.md (exact SHA de46dc874c16eb30febd1495673bd738638f9ab2967aadc6cac92817d77b893e, independently mathematically audited PASS). This removes the uniform-prior hypothesis as well as the connectedness hypothesis. It is a complete mathematical proof via finite edge-sign states and an offset-extremal Gram argument, not a Lean proof yet.

## 1. Statement and scope

Let \(\psi_i\in\mathbb C^d\), \(1\le i\le m\), be any finite family of distinct normalized pure-state rays with strictly positive priors \(p_i^0>0,\ \sum_i p_i^0=1\). Put \(\Gamma_{ij}=\langle\psi_i,\psi_j\rangle\) (conjugate-linear first variable), and \(r=\max_{i\ne j}|\Gamma_{ij}|\). Assume \(0<r<1\). As before the sequential receiver may make arbitrary adaptive one-copy POVMs, maintaining arbitrary classical history but no quantum memory; the collective receiver may use any POVM on all copies. Let \(L_N,E_N\) be their optimal error probabilities. Let \(G\) have maximal-overlap edges (\(|\Gamma_{ij}|=r\)), arbitrary components including isolated vertices, and
\[
 C(p)=\sum_{ij\in E(G)}\frac{p_ip_j}{p_i+p_j}
\]
with zero convention. Put \(C_*=C(p^0)>0\).

**The full theorem of ALL-MAX-GRAPH-CLASSIFICATION.md holds with these arbitrary priors**, replacing its finite height-state PSD criterion by the finite edge-sign-state PSD criterion in Section 4 below. Thus the following are equivalent:
- \(\liminf L_N/E_N=1\);
- \(\lim L_N/E_N=1\);
- every finite depth admits an exact saturating actual policy, aggregate \(C_n=r^{2n}C_*\);
- one infinite finite-rank-one-outcome adaptive policy has exact saturation at every finite depth;
- the finite complex-PSD edge-sign viability test accepts.

If the test rejects then \(\liminf L_N/E_N>1\). For algebraic Gram entries **and algebraic priors** it is a terminating exact decision algorithm. In every accepted case, the intra-component Gram, after rephasing each maximal edge positive, is of the form \(\Gamma_{ij}=r^{D_{ij}}\) for a positive integer metric on each nontrivial component, bounded above by graph distance and of its parity. In particular every distance-two pair has overlap exactly \(r^2\), independent of priors. No positivity constraint is imposed on phases across components.

Zero-prior labels can simply be omitted before defining \(r\). If there are identical positive-prior rays, the limiting ratio is trivially one whenever the resulting irreducible decision error is positive: in each identical-ray class only the largest-prior label can ever be optimal, and the error baseline \(1-\sum_{\rm classes}\max p_i^0>0\) is approached by both receivers because a finite family of distinct rays is asymptotically distinguishable by the known sequential testing receiver. The remaining distinct-ray discrimination term is computed with those subnormalized largest weights, and tends to zero. With one surviving ray or mutually orthogonal distinct surviving rays and no nonzero irreducible error, exact minimum error is zero after one copy, so the literal ratio is undefined. The substantive nonzero-error classification is the case \(0<r<1\) above.

## 2. Necessity, finite policies and fixed component phases

The uniform all-prior collective expansion of PROOF.md §§2–3 gives \(E_N/r^{2N}\to C_*\) and the same finite-prefix lower bound as in the equal-prior manuscript:
\[
 L_N\ge {r^{2(N-b)}\inf C_b\over1+\binom m2 r^{N-b}/2}.
\]
Every local step increases the normalized harmonic potential by the same pair inequality on the maximal edges. Concave homogeneous continuation cost, common Lipschitz constant in prior weights and rank-one compact attainment with a common finite branching cap hold unchanged for general initial priors. Hence ratio-one along any subsequence implies every finite prefix is exactly saturable, equivalent by diagonal compactness to an infinite exact rank-one policy. Failure of such infinite exact feasibility forces strict liminf as before.

Under equality every positive component's labels either all survive or all vanish at an outcome. On each surviving component the maximal-edge square-root ratios have exact magnitudes determined by their evolving harmonic parameter. For a fixed maximal edge \(e=ij\), set
\[
 c_e=\frac{p_i^0+p_j^0}{2\sqrt{p_i^0p_j^0}}\ge1,\qquad
 a_e(b)=\operatorname{arcosh}(c_e r^{-b}),\qquad
 T_e(b)=e^{a_e(b)}.
\]
Indeed at depth \(b\) every positive history has
\[
 \frac{\sqrt{p_i p_j}}{p_i+p_j}=\frac{r^b}{2c_e},\qquad
 \log\sqrt{p_i/p_j}=\sigma_{ij}a_e(b),\quad \sigma_{ij}\in\{-1,+1\},\quad \sigma_{ji}=-\sigma_{ij}. \tag{P1}
\]
For \(b\ge1\) the log ratio is nonzero. The initial phase-gauge proof is independent of initial weights: at the root choose one row nonzero on each respective component, and gauge each label to its phase in that row. Equality of the fidelity triangle inequality makes all edge Gram entries positive \(r\) and forces every nonzero row on a component to have label amplitudes equal to positive reals times one common row phase. Consequently every intra-component Gram entry is strictly positive real, and the common gauge remains valid on every later exact row. For any pair within a component, exact overlap completeness gives
\[
 \sum_{\text{histories at depth }b}\sqrt{p_i p_j}
       =\sqrt{p_i^0p_j^0}\,\Gamma_{ij}^{\,b}. \tag{P2}
\]
This includes outcomes losing the component, where both weights are zero. It also applies in any hypothetical complete component-only exact policy filling out stopped histories of a partial actual policy, as in the equal-prior manuscript.

## 3. Integer leading heights and the offset-extremal Gram theorem

Let \(\alpha=\log(1/r)>0\). Uniformly over finitely many maximal edges,
\[
 a_e(b)=b\alpha+\log(2c_e)+O(r^{2b}). \tag{P3}
\]
For example \(\operatorname{arcosh}x=\log(2x)+O(x^{-2})\) as \(x\to+\infty\), and each \(c_e\) is fixed positive. There are only finitely many oriented sign assignments \(\sigma\) on a component's edges. At any positive history, the oriented log ratios sum to zero around every cycle. At all sufficiently large depths, every sign assignment which occurs has sign sums zero around every cycle: for each possible sign assignment and each simple cycle, a nonzero integer sum of signs would make the leading term \(b\alpha\) in its signed sum of (P3) nonzero, dominating the uniformly bounded offsets. There are finitely many of both. It follows that all occurring sign assignments at those depths have a uniquely normalized integer leading height vector \(h^\sigma\) with minimum zero, and \(h_i^\sigma-h_j^\sigma=\sigma_{ij}\) on maximal edges. In particular successful components are bipartite. (An isolated component has its constant-zero leading height.)

Fix a spanning tree of each component. For any intra-component pair, along its tree path sum (P3). There are fixed real offsets \(B_{\sigma,ij}\) such that at every sufficiently large occurring history in sign state \(\sigma\),
\[
 \log\sqrt{p_i/p_j}
    =(h_i^\sigma-h_j^\sigma)b\alpha+B_{\sigma,ij}+O(r^{2b}). \tag{P4}
\]
The errors and offsets are bounded uniformly over all labels and all sign assignments. The leading differences are integers bounded in modulus by graph distance, with parity of path length. In particular there is a fixed \(K\ge1\) such that whenever the leading difference at a large-depth positive history is \(d\),
\[
 K^{-1}r^{-db}\le\sqrt{p_i/p_j}\le K r^{-db}. \tag{P5}
\]
The sign assignment is determined by its leading heights, because its edge signs are their differences. This last fact is important: the finite state has no residual continuum of shapes after the component's overall positive scale is removed.

Fix an infinite exact component policy and a pair of distinct labels in its component. Let \(D_b\) be the maximum absolute leading-height gap over all its positive histories at depth \(b\). These integers are eventually nondecreasing. Indeed, take a history realizing an oriented gap \(d=D_b\ge1\). If every positive child had oriented gap at most \(d-1\), (P5) and label-weight preservation give
\[
 \sqrt{p_i/p_j}\le K r^{-(d-1)(b+1)}
\]
at the parent. But its actual lower bound is \(K^{-1}r^{-db}\). For all sufficiently large \(b\) this is a contradiction uniformly over \(1\le d\le m-1\). Children killing the whole component contribute zero and do not affect the weight-sum argument. If \(D_b=0\), nondecrease is automatic. Thus the sequence stabilizes at \(D\). This stabilization monotonicity threshold depends only on the fixed graph, \(r\) and prior weights, not on the policy.

We now identify the physical Gram entry, taking care of unequal offsets rather than pretending they cancel. The uniform bound \(D_b\le D\) on all sufficiently large histories implies
\(\sqrt{p_ip_j}\ge K^{-1}r^{Db}p_i\) by (P5), including zero-mass histories. Sum and use (P2), then take \(b\)th roots. This gives \(\Gamma_{ij}\ge r^D\). In particular \(D\ne0\), since distinct rays have \(\Gamma_{ij}<1\).

For the reverse inequality, orient the pair so the leading gap \(+D\) occurs at arbitrarily large depths. This is possible because every sufficiently large depth realizes one of the two orientations. Consider the finitely many sign assignments with this oriented gap which occur at infinitely many depths in the fixed policy. Discard the assignments occurring at only finitely many depths by choosing a large enough common depth. Among the infinitely recurring \(+D\) assignments, choose one \(\sigma_{\min}\) minimizing the **offset** \(B_{\sigma,ij}\) in (P4). At arbitrarily large \(b\) there is a positive history with this chosen pattern. Take such a history. In any positive child of it with oriented gap \(+D\), the child's offset is at least the parent's \(B_{\sigma_{\min},ij}\). The amplitude ratio for the actual next measurement is the quotient of the child and parent square-root posterior ratios by Bayes' rule. Consequently for a child with gap \(+D\),
\[
 |z_j/z_i|\le r^D\exp(O(r^{2b}))=r^D+o(1).
\]
For any child with oriented gap \(e<D\), where \(e\le D-1\), (P5) gives instead
\[
 |z_i/z_j|\le K^2 r^{Db-e(b+1)}\le K' r^b.
\]
Component-eliminating children have both amplitudes zero. In the fixed positive intra-component gauge, completeness therefore implies
\[
 \Gamma_{ij}=\sum_y|z_i z_j|
 \le (r^D+o(1))\sum_{e=D}|z_i|^2+K'r^b\sum_{e<D}|z_j|^2
 \le r^D+o(1).
\]
Here every label's total one-step squared amplitudes sum to one. Taking the arbitrarily large occurrences of the minimum-offset pattern proves
\[
 \boxed{\Gamma_{ij}=r^D.} \tag{P6}
\]
The choice of a minimum offset among recurring patterns, rather than a largest offset or a continuously varying posterior factor, is what supplies the reverse inequality.

This proves the same integer metric \(D_{ij}\) as in the uniform-prior theorem. It is unique from (P6) since \(0<r<1\), positive for distinct labels, symmetric, and has the triangle inequality by taking maxima of the integer height pseudometrics at a common fully stabilized depth. It is bounded above by graph distance and of its parity from the signed-path formula. Edges have \(D=1\); nonedges have \(D\ge2\), and graph-distance-two pairs have \(D=2\). An additional uniform conclusion, again independent of policy, is
\[
 |h_i-h_j|\le D_{ij} \tag{P7}
\]
for every viable prefix at all sufficiently large depths (beyond the common monotonicity threshold). Indeed any larger gap would propagate to the stabilized distance in an infinite exact component-only continuation of that prefix, contradicting (P6). The hypothetical completion argument when other components have stopped imposing constraints is exactly the one in ALL-MAX-GRAPH-CLASSIFICATION.md §2. Thus (P2), (P5) and (P7) cover all pre-stop actual histories used in the following construction.

## 4. Exact finite edge-sign-state PSD viability

Gauge maximal edges positive by a spanning tree in each component and check the remaining edges. Check positivity of all intra-component entries and bipartiteness; reject if these necessary conditions fail. Now use a finite state space \(\mathcal S\) consisting of nonempty active-component sets and an oriented edge sign assignment \(\sigma\) on each active component (a singleton has no signs). All edge assignments may provisionally be included; actual validity will be tested at each depth, so no unproved cycle extension is assumed.

For each component select a fixed root and spanning tree. At depth \(b\ge1\), given signs \(\sigma\), define positive relative amplitudes \(v_{b,\sigma,i}\) on the component by root value 1 and the tree equations \(v_i/v_j=T_e(b)^{\sigma_{ij}}\) on tree edges, with
\[
 T_e(b)=c_e r^{-b}+\sqrt{c_e^2 r^{-2b}-1}.
\]
They are the indicated finite products of edge factors or their inverses. A sign pattern is valid at \(b\) exactly when these same equations hold on every non-tree edge. Every exact posterior shape of a living component has \(p_i=M_C v_{b,\sigma,i}^2\) for one positive scale \(M_C\), and conversely such a valid shape has the correct edge harmonic ratios (P1). At root depth zero use the actual \(v_{0,i}=\sqrt{p_i^0/p_{\text{root in its component}}^0}\), not a sign assignment when zero log ratios allow ambiguity.

For parent state \(s\) at \(b\) and child state \(t\) at \(b+1\) whose active set is contained in the parent active set, require validity of both states at their depths. In the equation (4) of ALL-MAX-GRAPH-CLASSIFICATION.md §3 replace its scalar row factors by
\[
 w_{s,t,i}(b)=v_{b+1,\sigma(t),i}/v_{b,\sigma(s),i}.
\]
Require finite Hermitian PSD coefficient matrices \(Q^t\) on the retained component sets satisfying **all** complex Gram-coordinate equations
\[
 \Gamma_{ij}=\sum_t Q^t_{cd}\,w_{s,t,i}(b)w_{s,t,j}(b)
\]
with the same containment and restriction-closed-child convention, for every pair of active labels \(i\in C_c,j\in C_d\); omitted terms are zero. Exactness of this test follows as before: physical amplitudes in one child pattern are one arbitrary complex scalar per surviving component times its fixed positive relative shape ratios; group their Gram, or factor the PSD matrices to realize them. Factoring may eliminate some components on a row, but state restrictions are allowed. Inactive child patterns contribute nothing on the absent components. No omitted scale affects equality or viability.

For each fixed parent and allowed child family this test is a univariate semialgebraic predicate in \(s=r^{-b}\ge1\). Introduce variables \(t_e,t'_e\ge1\) with polynomial equations
\[
 t_e^2-2c_e s\,t_e+1=0,\qquad
 {t'_e}^2-2c_e(s/r)t'_e+1=0
\]
to select the positive large roots \(T_e(b),T_e(b+1)\). Cycle validity and every Gram equation are polynomial after clearing positive denominators, and PSD coefficient constraints use real and imaginary parts of finite Gram factors. The finite Boolean viability maps therefore stabilize eventually by semialgebraicity. They are monotone and preserve restriction-closed state families by principal submatrices and grouping, exactly as in the equal-prior proof, and invalid parent/child patterns are rejected in the step tests. Starting at all states, the eventual map's largest fixed point, followed by the finite backward recursion then actual root test, is equivalent to an infinite exact physical saturating policy. With algebraic \(p_i^0\) and \(\Gamma\) all \(c_e\), \(r\), and coefficients are real algebraic, so effective quantifier elimination supplies the eventual threshold and all finite tests. With arbitrary real input these are exact finite mathematical predicates.

This establishes the finite criterion with all unequal prior shapes, including prior choices for which some sign cycles are consistent only at early depths.

## 5. General-prior profile estimates and canonical retention

At all sufficiently large viable depths, define **top labels** by highest *leading integer height*, not by exact ties of actual posterior weights. Call a component profile canonical when its leading height has a unique top \(w\) and \(h_w-h_j=D_{wj}\) for every other label of the component; singleton canonical. Leading-low labels and exceptional labels are exactly as in ALL-MAX-GRAPH-CLASSIFICATION.md §4, using leading tops. At large depths a unique leading top is also an actual unique top, by (P5); several leading tops may have unequal weights, but those weights are comparable by a fixed multiplicative constant, not unbounded.

All earlier mass estimates hold with constants depending on \(K,m,p^0\). Here are explicit arguments:
- If not canonical, for a chosen highest leading label \(w\) some \(j\ne w\) has gap \(d\le D_{wj}-1\) by (P7). By (P5),
\[
 p_w\le K r^{-(D_{wj}-1)b}\sqrt{p_wp_j}.
\]
Every weight of the component is \(\le K^2p_w\) since its leading height is at most \(h_w\). Sum over the finite possible \(w,j\) and apply (P2) to get total noncanonical mass \(O(r^b)\).
- If several leading tops, every pair of them is a nonedge and has \(\Gamma_{ij}\le r^2\). Their weights are comparable by at most \(K^2\), so total top mass is bounded by a fixed constant times the sum of their square-root pair products. Its aggregate over such profiles is \(O(r^{2b})\) by (P2). Each lower label has leading gap at least one, hence weighs at most \(K^2r^{2b}\) times a leading top. Exceptional mass in tied-leading profiles is \(O(r^{4b})\).
- At a unique leading top \(w\), any exceptional label gap at least two has weight \(\le K^2r^{4b}p_w\). An exceptional label \(j\) of gap one is nonadjacent, so \(p_j\le K r^b\sqrt{p_j p_w}\) and has overlap at most \(r^2\). Aggregate exceptional mass is \(O(r^{3b})\).
- Every direct neighbor of the unique leading top has gap exactly one. Thus total leading-low mass is bounded by \(C_1 r^{2b}\) times component mass, with fixed \(C_1\) (say \(mK^2\)). Noncanonical unique-top profiles contribute aggregate leading-low mass \(O(r^{3b})\) by the first bullet. These statements apply to any subset of stopping histories by (P2).

We also require canonical **sign-state** retention, uniformly under every viable exact first measurement at a canonical parent, given the true top label \(w\). A child killing the component has zero probability under \(w\). For a positive child with a different sign state, its leading profile differs (edge signs are determined by integer heights). Therefore by (P7) some label \(j\) has child oriented gap \(e=h'_w-h'_j\le D_{wj}-1\). Its one-step amplitude ratio, using child and parent square-root odds, obeys by (P5)
\[
 |z_j/z_w|\ge K^{-2}r^{e(b+1)-D_{wj}b}\ge K_2 r^{-b}
\]
for a fixed \(K_2>0\), since \(e\le D_{wj}-1\le m-2\). The last inequality uses \(0<r<1\) and the largest possible \(e\), which gives the smallest lower bound. Under the true \(w\) probability law the expectation of the squared ratio on all surviving rows is exactly 1, by completeness for \(j\) and elimination of the whole component on omitted rows. Sum the Markov inequality over the finitely many possible \(j\). Thus the probability that a given component loses its old **sign pattern** when its true label is its canonical top is \(O(r^{2b})\), uniformly over all viable nodes and measurements. This is exactly the information-step premise of ALL-MAX-GRAPH-CLASSIFICATION.md §6. Also the actual normalized component mixture law is at distance \(O(r^{2b})\) in total variation from its top law, by (P5).

## 6. Full physical converse for arbitrary priors

The star receiver constructed in ALL-MAX-GRAPH-CLASSIFICATION.md §5 requires only \(\Gamma_{wv}=r\) and \(\Gamma_{vv'}=r^2\) for distinct neighbors of \(w\). These are proved in (P6) for every exact component regardless of priors. Hence the same actual orthogonal star measurement, component-by-component sequential tests, bounds (6)–(8) of that manuscript, and finite exponential cross-component delay moment \(K_0\) apply without modification. Its classification now uses leading tops. Tied-leading tops are still nonedges, so the strictly smaller overlap bound \(c_0=\max(r^2,\max_{\text{different comp}}|\Gamma_{ij}|)<r\) holds. This yields the same three kinds of error estimates, for top, exceptional, and leading-low labels, for any frozen classifications and any actual true label.

The viable-information-step proof in its §6 applies with the retention estimate just proved: events where each active component's old **sign state** is retained have high probability under its own top. If the top distributions are not already separated in total variation, their common all-retained group has probability near one under all active tops. All rows in that group have the *same complete child sign-state tuple*, so each component's label columns are common fixed shape multiples of its own top column. Arbitrary unitary rotation of that one outcome group preserves the literal physical Gram, each surviving component's sign state, and child viability; it may eliminate a component, which is allowed and viable by restriction. A rotation aligning one top column gives the same total variation separation from another distinct top column, using full inter-component Gram and the small outside contribution. Conditional mixture laws differ by \(O(r^{2b})\) from top laws, so the uniform separation constant \(\kappa/2>0\) remains valid. There is no additional assumption of phase alignment between components or of equal priors.

The bounded concentration phase is identical to §§7–8 of that manuscript. For completeness, after \(n=\lfloor\sqrt N\rfloor\) exact copies, immediately freeze noncanonical or zero components; if one canonical remains, make it first. With \(k\ge2\) active canonical components, condition on their actual normalized total prior and use the viable information step while each normalized component weight \(q_c\ge\tau_k\). Its posterior purity \(\sum q_c^2\) increases in conditional expectation by at least \(\tau_k^2\kappa^2/4\) as shown there, since at least one law is \(\kappa/4\) from the mixture. Cap this stage after \(L_k>16/(\xi\tau_k^2\kappa^2)\) measurements. Timeout conditional mass \(\le\xi\), summed across a fixed count's prefix-free stage-start histories; freeze all if timeout. On a zero/noncanonical/small-weight component drop, its frozen classification remains in ultimate receiver but its exact constraints need not be maintained. Decrease active count and retain viability by restriction. Predetermine \(B_0=B_1=0\); recursively choose the small-weight threshold \(\tau_k<1/k\) so that
\[
 q C_1 K_0\tau_k r^{-2 B_{k-1}}<\delta/4,\qquad B_k=L_k+B_{k-1}.
\]
Choose \(\xi\) so \(q C_1 K_0\xi<\delta/4\). The only change from the equal-prior constants is the uniform \(C_1\) in the leading-low mass bound. This gives a total finite phase cap \(B_q\) for the fixed desired tolerance \(\delta>0\), independent of \(N\).

At a component freeze depth \(b\in[n,n+B_q]\), all retained and already-stopped actual label weights are tracked, and summing descendants preserves every label's weight. Exactly normalized harmonic potential is conserved at each component's bounded stopping forest by the branch sums before freeze; initial total \(C_*\). The profile estimates above and the receiver's error bounds give verbatim:
* top-label normalized errors \(o(1)\) because \(c_0<r\), \(n=o(N)\), and \(B_q\) fixed;
* all exceptional and noncanonical-drop leading-low normalized errors \(o(1)\) since their aggregate freeze mass is \(O(r^{3b})\), at most \(B_q\) phase copies are lost, and any polynomial in \(N\) times \(r^{n}\) vanishes;
* small-weight dropped leading errors \(<\delta/4\) by the ordered cap/threshold choice and prefix-free summed active masses;
* timeout leading errors \(<\delta/4\) by the conditional martingale cap and summed active timeout mass.

The optimized retained component, if any, is frozen precisely when phase ends and placed **first** in the actual star receiver. Its unique top \(w\) and neighbor \(v\) have
\[
 p_v/p_w=T_e(b)^{-2}=O(r^{2b}),\qquad
 H(p_v,p_w)=\gamma_{e,b}p_v,\quad
 \gamma_{e,b}=\frac{1}{1+T_e(b)^{-2}}.
\]
Uniformly over edges and \(b\ge n\), \(\gamma_{e,b}\ge\gamma_n\to1\). The exact error under a true leading neighbor in the first star component with \(N-b\) remaining copies is \(r^{2(N-b)}\). Their normalized aggregate is at most
\[
 \gamma_n^{-1}\sum_{\rm optimized\ freeze}r^{-2b}C_{G|C}(p)\le\gamma_n^{-1}C_*.
\]
All label contributions have been counted. Consequently \(\limsup L_N/r^{2N}\le C_*+\delta/2\). Arbitrary fixed \(\delta\downarrow0\), the collective coefficient and \(E_N\le L_N\) establish the full ratio-one converse. No nonuniform-prior compactness or asymptotic comparison is being inferred merely from the equal-prior case; (P1)–(P7) and the mass/retention computations explicitly supply every changed hypothesis.

## 7. Significance, priority and exact claims

Together with ALL-MAX-GRAPH-CLASSIFICATION.md, this is a full equality-versus-strict-gap classification for **every finite positive-prior distinct pure-state ensemble**, with arbitrary graph components and complex cross phases, by a finite semidefinite/semialgebraic viability criterion. It also supplies the necessary integer-power overlap geometry and constructive horizon-dependent adaptive receiver for every positive case. It settles a broader *classification question* than the already-false universal ratio-one reading of Vienna Problem31 (J. Bae, 2005), and includes its entire equal-prior cyclically geometrically uniform class. The earlier Zhang 5 Nov2026 trine exact ratio-two result is prior and explicitly credited; we do not claim the first counterexample to that original universal question. Known binary exact measurements and pure-state Chernoff exponent receiver are also prior, as cited in PROOF.md and the equal-prior manuscript. Bounded primary search did not locate an existing finite necessary/sufficient ratio-one classification, including arbitrary unequal priors. No exhaustive publication-priority assertion. No determination of all non-unit limiting coefficients, no mixed-state claim, and no formal Lean verification of this classification yet.
