# Collective error prefactors and the unavoidable sequential loss for equi-overlap pure ensembles

Private mathematical research note, 2026-12-04 UTC. **No new solution claim for the original geometrically-uniform individual-vs-collective question**: Yuxuan Zhang's 5 November 2026 trine manuscript already gives a ratio-two counterexample. The new targets below are universal all-prior/equi-overlap results, an exact first-separated-copy characterization for general pure ensembles, and an unbounded-dimensional simplex-family gap. Mathematical proof, pending independent audit and formalization.

## 1. Setting, scope and prior literature

Let \(\psi_i\) (\(i=1,\ldots,m\)) be a finite family of distinct normalized pure-state rays in a finite-dimensional complex Hilbert space, with Gram matrix
\[
\Gamma_{ij}=\langle\psi_i,\psi_j\rangle,\quad r_{ij}=|\Gamma_{ij}|,\quad r=\max_{i\ne j}r_{ij}\in(0,1).
\]
We use the inner product conjugate-linear in its first entry. Fix possibly unnormalized nonnegative priors \(p=(p_i)\). A collective receiver may measure \(n\) copies jointly by an arbitrary POVM with decision labels \(i\). An individual receiver measures one fresh copy at a time, with arbitrary local POVMs and dependence on all previous classical outcomes, then discards that copy and retains no quantum memory. The measurements may depend on the total horizon. Its final classical decision may be randomized; MAP is optimal. Write \(E_n(p)\), \(L_n(p)\) for the minimum/infimum of the corresponding weighted error. A sequential prefix updates the unnormalized weights by \(p_i(y)=p_i\langle\psi_i,M_y\psi_i\rangle\); the sum of their masses over all paths is \(\sum_i p_i\). This follows from the actual tensor-product input: conditional on label and earlier classical outcomes, the remaining copies are unaltered pure tensor powers.

For \(a,b\ge0\) set
\[
 h(a,b)=\begin{cases}ab/(a+b),&a+b>0,\\0,&a+b=0.\end{cases}
\]
This continuous homogeneous function is concave (for \(a+b>0\), its Hessian is \(-2(b,-a)^{\mathsf T}(b,-a)/(a+b)^3\); extend by continuity). Let \(G\) be the graph with an edge \(ij\) exactly when \(r_{ij}=r\), and put \(C_G(p)=\sum_{ij\in E(G)}h(p_i,p_j)\). When all pair overlaps have magnitude \(r\), write \(C(p)\) for the complete-graph cost.

The main statements proven here are:

1. **Uniform all-prior collective asymptotics.** For fixed \(m\) and fixed pure ensemble,
\[
 E_n(p)=\sum_{i<j}h(p_i,p_j)r_{ij}^{2n}+O_m\big((\sum_i p_i)r^{3n}\big),
\tag{1}
\]
uniformly over all nonnegative \(p\), including \(n\)-dependent priors and zeros.
2. **Exact asymptotic price of one separated copy.** For any fixed \(p\) with \(C_G(p)>0\), let \(\mathcal C_1(p)=\inf_M\sum_y C_G(p(y))\), over every actual first-copy POVM. Then the minimum weighted error \(L_{1\mid\mathrm{coll},N}(p)\) with the first copy separated and arbitrary collective measurement of the remaining \(N-1\) obeys
\[
 \lim_{N\to\infty}\frac{L_{1\mid\mathrm{coll},N}(p)}{E_N(p)}
 =\frac{\mathcal C_1(p)}{r^2 C_G(p)}\ge1.
\tag{2}
\]
The infimum is attained by a finite rank-one first POVM. For equal positive priors, equality is characterized exactly by a Gram-factorization criterion (Section 4); in particular an odd cycle of maximal-overlap edges forces strict loss. For any positive priors on three or more equi-overlap states, strict loss always occurs (Section 5).
3. **Exact full-sequential prefactor limit for equi-overlap ensembles.** Assume \(r_{ij}=r\in(0,1)\) for every \(i\ne j\). Let
\[
 F_k(p)=r^{-2k}\inf_{\text{all }k\text{ local steps}}\sum_{\text{paths }y}C(p(y)).
\]
Then \(F_k\) is nondecreasing and
\[
 \lim_{N\to\infty}\frac{L_N(p)}{r^{2N}}=\sup_{k\ge0}F_k(p)\in[0,\infty].
\tag{3}
\]
In particular, if \(p\) is strictly positive on at least three labels, the asymptotic multiplicative error gap from the collective optimum is strictly larger than one, even if the normalized limit is infinite; if its support consists of two labels, the known binary adaptive receiver attains the collective error exactly. This is a classification of equi-overlap ensembles, not of every ensemble with nonconstant overlaps.
4. **Unbounded loss for regular-simplex geometrically uniform ensembles.** For each integer \(d\ge2\), take \(m=d+1\) real simplex rays in \(\mathbb C^d\), with inner products \(-1/d\) for unequal labels and uniform prior. This is a single cyclic unitary orbit, hence an original geometrically uniform ensemble. Its full optimal sequential limit ratio exists and lies in
\[
 \boxed{\,d/H_d\ \le\ \lim_{N\to\infty} L_N/E_N\ \le\ d\,},
\tag{4}
\]
where \(H_d=\sum_{j=1}^d1/j\). The lower bound already holds after separating only the first copy. In fact the one-separated-copy ratio is of exact order \(d/H_d\). No exponent separation is claimed, and no exact value for the full local ratio for \(d>2\) is asserted.

### Source and priority

- J. Bae's IQOQI/Vienna **Problem 31**, first posted 6 October 2005, https://oqp.iqoqi.oeaw.ac.at/individual-measurement-strategies-on-geometrically-uniform-states, asks whether separate adaptive measurements of geometrically uniform pure tensor powers asymptotically attain the minimum collective error. See also Google DeepMind formal-conjectures issue #3448, posted March 6, 2026, https://github.com/google-deepmind/formal-conjectures/issues/3448, where the strong error-ratio limit one is stated explicitly and distinguished from the error exponent. The issue is a secondary formulation, not the source of the physics.
- Y. C. Eldar and G. D. Forney Jr., IEEE TIT 47, 858 (2001), arXiv:quant-ph/0005132, optimal square-root measurement for equiprobable geometrically uniform pure states.
- A. Acín, E. Bagan, M. Baig, Ll. Masanes, R. Muñoz-Tapia, PRA 71, 032338 (2005), arXiv:quant-ph/0410097, exact adaptive individual-copy binary discrimination. Used for the two-state equality and upper simplex construction, not a new result here.
- R. Nair, S. Guha, and S.-H. Tan, PRA 89, 032318 (2014), *Realizable receivers for discriminating arbitrary coherent-state waveforms and multi-copy quantum states near the quantum limit*, arXiv:1212.2048, sequential testing attains the full pure-state multiple Chernoff error exponent. It does not assert equality of the error prefactors.
- A. Montanaro, arXiv:0711.2012 (2007), pairwise-fidelity lower bound on arbitrary discrimination errors. The sharper uniform harmonic-prior expansion here uses a direct related pairwise argument and an explicit rotated square-root measurement.
- **Yuxuan Zhang, *The error prefactor for sequential discrimination of trine states*, version 1.1, dated 5 November 2026**, https://yuxuanzhang1995.github.io/assets/pdf/agentic/trine-error-prefactor-v1.1.pdf, Theorem 1 proves the strong-ratio trine counterexample (limiting ratio 2), including an exact finite lower bound after separating the first copy. We independently rediscovered that example but it is prior; do not claim it or the first disproof of the original ratio question. The statements (1)–(4) above concern general classes and unbounded gaps, not another trine computation.
- Li–Wang–Zheng, arXiv:2609.07233v1 (2026), concerns different spatially multipartite discrimination constraints on orthogonal states; not a result on this fixed pure-state error prefactor.

Targeted primary-source searches on 4 December 2026 for the full harmonic-prefactor expansion, maximal-overlap-graph obstruction, regular-simplex unbounded ratio, and full adaptive equi-overlap limit did not find exact matches apart from Zhang on trine. This is a bounded priority check, not an absolute novelty guarantee. The actual source question is no longer open in its ratio-one reading because of Zhang; the present results are extensions.

## 2. Exact collective leading error uniformly over posterior priors

Given arbitrary joint decision POVM \(D_k\) on \(n\) copies, let
\(e_{ik}=p_i\langle\psi_i^{\otimes n},D_k\psi_i^{\otimes n}\rangle\) for all labels including \(i=k\), and \(e=\sum_{i\ne k}e_{ik}\). By completeness and the Cauchy–Schwarz inequality in each positive effect,
\[
\begin{aligned}
 \sqrt{p_i p_j}\,r_{ij}^n
 &\le \sum_k\sqrt{e_{ik}e_{jk}}\\
 &\le \sqrt{p_i e_{ji}}+\sqrt{p_j e_{ij}}+e/2\\
 &\le \sqrt{(p_i+p_j)(e_{ij}+e_{ji})}+e/2.
\end{aligned}
\tag{5}
\]
For the middle line, each \(k\ne i,j\) contributes at most \((e_{ik}+e_{jk})/2\), all counted in the total error. If \(p_i+p_j=0\), the pair bound below is trivial. Otherwise squaring the positive part and using \((a-b)_+^2\ge a^2-2ab\) for \(a,b\ge0\), and \(\sqrt{p_i p_j}/(p_i+p_j)\le1/2\), gives
\[
 e_{ij}+e_{ji}\ \ge h(p_i,p_j)r_{ij}^{2n}-\tfrac12 e\,r_{ij}^n.
\tag{6}
\]
Sum over pairs (or just any selected subset), each misclassification counted at most once:
\[
 E_n(p)\ge
 \frac{\sum_{i<j}h(p_i,p_j)r_{ij}^{2n}}{1+\frac12\sum_{i<j}r_{ij}^n}.
\tag{7}
\]
Since \(h(a,b)\le(a+b)/4\), this implies the lower half of (1) with uniform \(O_m((\sum p_i)r^{3n})\). Nothing about the minimizing measurement or priors is assumed.

For the upper half, write the actual tensor-power Gram matrix \(\Gamma^{[n]}=I+R\), with diagonal of \(R\) zero and \(R_{ij}=\Gamma_{ij}^n\) for \(i\ne j\). Its operator norm is at most \((m-1)r^n\), so for all sufficiently large \(n\) the states are linearly independent and the Gram matrix is positive definite. Let \(\Psi\) have these tensor states as its columns and take the orthonormal basis given by the columns of \(\Psi(\Gamma^{[n]})^{-1/2}\). The amplitudes of the states in this basis form the matrix \((\Gamma^{[n]})^{1/2}\). Rotate this actual orthonormal measurement by \(U=e^K\) with \(K^*=-K\), diagonal zero, and
\[
 K_{ji}=\frac{p_i-p_j}{2(p_i+p_j)}R_{ji}\qquad(i\ne j),
\]
setting the coefficient zero if the denominator vanishes. The amplitude matrix becomes
\[
 U^*(\Gamma^{[n]})^{1/2}=I+R/2-K+O_m(r^{2n}).
\tag{8}
\]
This estimate is in operator norm and uniform in \(p\), since every coefficient of \(K\) has magnitude at most \(r^n/2\). To see the remainder explicitly, for \(\|R\|\le1/2\), scalar Taylor on \([-1/2,1/2]\) and the Hermitian spectral theorem bound \(\|(\Gamma^{[n]})^{1/2}-I-R/2\|\le C\|R\|^2\). The norm-convergent matrix exponential series bounds \(\|e^{-K}-I+K\|\le\frac12\|K\|^2e^{\|K\|}\). Multiplication yields (8), with constants depending only on \(m\). The measurement on the orthogonal complement of the tensor-state span is arbitrary and never occurs.

For true \(i\), wrong outcome \(j\), the leading amplitude is \(p_j R_{ji}/(p_i+p_j)\). The pair's leading weighted squared error is
\[
 p_i\left|\frac{p_j R_{ji}}{p_i+p_j}\right|^2+
 p_j\left|\frac{p_i R_{ij}}{p_i+p_j}\right|^2
 =h(p_i,p_j)r_{ij}^{2n}.
\]
The zero-prior case contributes zero. Squaring the uniform remainder adds at most \(O_m((\sum p_i)r^{3n})\) to the total. This proves (1). In particular for every fixed prior with \(C_G(p)>0\),
\[
 E_n(p)/r^{2n}\longrightarrow C_G(p).
\tag{9}
\]
The convergence error is uniform over bounded prior mass: nonmaximal overlaps contribute at most \(O_m((\sum p_i)(r_2/r)^{2n})\) after dividing by \(r^{2n}\), where \(r_2<r\) is the largest nonmaximal overlap, or zero if there are none.

## 3. Pairwise preservation under an arbitrary local measurement

For a first-copy POVM, let \(u_i(y)=\langle\psi_i,M_y\psi_i\rangle\). For each pair with unnormalized priors \(a=p_i,b=p_j\), set \(A=a+b\), and when \(A>0\), \(u=\sqrt{ab}/A\). For outcomes define \(A_y=au_i(y)+bu_j(y)\) and \(u_y=\sqrt{ab\,u_i(y)u_j(y)}/A_y\), with zero when \(A_y=0\). Then
\[
 \sum_y A_y=A,\qquad \sum_y A_yu_y\ge\sqrt{ab}\,r_{ij}=A u r_{ij}.
\]
The second inequality follows from the same effect-wise Cauchy–Schwarz and completeness as (5), but without decision errors. Hence
\[
 \sum_y h(au_i(y),bu_j(y))\ge r_{ij}^2 h(a,b),
\tag{10}
\]
and the nonnegative deficit \(D_{ij}\) on its two sides satisfies
\[
 D_{ij}\ge\sum_y A_y(u_y-r_{ij}u)^2.
\tag{11}
\]
Indeed the right side expands to the left side minus \(2r_{ij}u(\sum A_yu_y-A r_{ij}u)\). If \(A=0\) or one prior is zero the statements remain true, with the evident zero convention.

All these expressions are homogeneous in the prior mass. They apply to a general outcome space as integrals: dominate an operator-valued POVM in finite dimension by its trace measure, take matrix entries' Radon–Nikodym derivatives, and obtain positive semidefinite operator densities with integral \(I\). Subsequent conditional outcome kernels are ordinary classical conditional laws. Positivity, Cauchy–Schwarz and nonnegative integrals give (5)–(11) equally for these densities. For finite outcomes all displayed sums are literal.

Summing (10) over maximal-overlap edges gives \(\mathcal C_1(p)\ge r^2 C_G(p)\). By uniform (1), any first-copy measurement followed by optimal remainder has error \(r^{2(N-1)}\sum_y C_G(p(y))+o(r^{2(N-1)})\), with the remainder uniform over first measurements by \(\sum_y\sum_i p_i(y)=\sum_i p_i\). The upper construction (8) has measurable dependence on the posterior: the coefficient is a continuous rational function off the all-zero pair and a chosen Borel value there; finite-dimensional matrix operations are continuous. Thus we may optimize over first measurements without interchanging nonuniform limits, obtaining (2).

For completeness the minimum of this first-step functional is attained by a finite rank-one POVM. Spectral refinement of each positive effect into rank-one effects cannot increase the cost, by concavity and homogeneity of \(h\). In dimension \(D\) (restrict to the pure-state span), normalize each rank-one effect to a unit ray \(\xi\) of trace one. Its cost is the continuous function \(F(\xi)=C_G((p_i|\langle\xi,\psi_i\rangle|^2)_i)\). The compact set
\(\{(|\xi\rangle\langle\xi|,F(\xi)):\|\xi\|=1\}\)
has compact convex hull in the finite-dimensional real space of Hermitian matrices plus a scalar, by Carathéodory. Completeness fixes the first coordinate \(I/D\) after dividing total trace by \(D\); minimize the last coordinate in this compact fiber. The minimizing convex combination yields a finite POVM after multiplying its coefficients by \(D\). Arbitrarily many or continuous original outcomes cannot beat it: their positive trace-one densities can be spectrally refined to rank-one measures, and the integral of the above compact set lies in its closed convex hull. One may choose the finite-dimensional spectral projections and a basis of each repeated eigenspace measurably by ordering eigenvalues and ordinary Gram–Schmidt of the fixed coordinate basis, using a fixed pivot order. Thus the refinement here does not assume finite original outcomes.

## 4. Exact zero-loss criterion for one separated copy (equal priors)

Assume the priors are all equal and positive. For a maximal edge \(ij\), equality in (10) holds exactly when every outcome with \(u_i(y)+u_j(y)>0\) has both probabilities positive, and their square-root ratio is either \(t\) or \(t^{-1}\), where \(t>1\) is the unique solution
\[
 t+t^{-1}=2/r.
\tag{12}
\]
In addition the effect-wise matrix elements \(\langle\psi_i,M_y\psi_j\rangle\) must attain the positive-effect Cauchy–Schwarz bound with the phase of \(\Gamma_{ij}\). These assertions follow from equality in both Jensen/Cauchy–Schwarz steps: \(\sum A_yu_y=A u r\) and \(u_y=ru=r/2\) whenever \(A_y>0\); conversely these conditions give equality.

Using the finite rank-one minimizing POVM, let \(z_{\alpha i}\) be the amplitude of \(\psi_i\) in outcome \(\alpha\) (including the square root of the effect weight). Completeness means
\[
 \Gamma_{ij}=\sum_\alpha\overline{z_{\alpha i}}z_{\alpha j}.
\tag{13}
\]
Consequently the ratio in (2) equals one **if and only if** there is such a finite Gram factorization in which, on every maximal-overlap edge for each row, either both entries vanish, or both are nonzero, the ratio of magnitudes is \(t^{\pm1}\), and
\[
 \frac{\overline{z_{\alpha i}}z_{\alpha j}}{|z_{\alpha i}z_{\alpha j}|}
 =\Gamma_{ij}/r.
\tag{14}
\]
Sufficiency is physical: a matrix with columns of this Gram is related to the given signal columns by an isometry of their span (any linear relation has zero norm on one side iff on the other). Pulling the coordinate projections back along this isometry gives the required rank-one local POVM. There is no unrestricted-sign or matrix positivity surrogate.

On any connected component, a nonzero row is nonzero everywhere in that component, and the relative phases of maximal edges determine a common phase gauge. Taking logarithms base \(t\) of its positive magnitudes gives an integer height function whose neighbors differ by exactly \(1\). The component graph must be bipartite, and the product of maximal-edge phases around every closed path must be \(1\). If such a phase gauge exists, choose it so every maximal-edge phase is positive. For a **connected** maximal-edge graph the entire Gram in this gauge must lie in the finite conic hull of
\[
 v_h v_h^{\mathsf T},\qquad (v_h)_i=t^{h(i)},\quad h:V\to\mathbb Z,\quad
 \min_i h(i)=0,\quad |h(i)-h(j)|=1\ \text{on each edge}.
\tag{15}
\]
There are finitely many height functions because each is bounded by graph diameter. Conversely this cone criterion supplies (13)–(14). Thus no loss is characterized by an exact finite feasibility test in the connected case. For a disconnected graph, the global criterion (13)–(14) is the exact condition; separate component cone tests are only necessary in general because the nonmaximal cross-component Gram entries still matter.

Every odd cycle defeats the height equations and therefore forces strict loss by compact attainment. A phase-frustrated cycle also forces strict loss. In the connected case even if all maximal-edge phases can be made positive, every nonedge inner product in that gauge has to be positive real under (15), often a further obstruction. This is not asserted to be a full-sequential sufficiency criterion in arbitrary non-equi-overlap ensembles.

## 5. Equi-overlap equality is impossible for every positive triple, even unequal priors

For three strictly positive priors \(p_i,p_j,p_k\) on equi-overlap states, each equality in (10) requires every used row to have all three posterior entries positive, unless all three vanish. Some row has positive entries since the POVM is complete. Let \(x_i=\log\sqrt{p_i}\) and let \(x'_i\) denote the corresponding posterior log-amplitudes in such a row, omitting the common normalization. Since
\[
 u_{ij}=\frac1{2\cosh|x_i-x_j|},\quad u'_{ij}=r u_{ij},
\]
the required posterior distances are
\[
 |x'_i-x'_j|=f(|x_i-x_j|),\quad
 f(a)=\operatorname{arcosh}(\cosh(a)/r),\ a\ge0.
\]
Sort the original three logs, whose distances are \(a,b,a+b\) for nonnegative \(a,b\). The function \(f\) is increasing and strictly subadditive on these pairs: \(\cosh f(a)=\cosh a/r\) and \(\sinh f(a)\ge\sinh a/r\), so
\[
 \cosh(f(a)+f(b))\ \ge\ \cosh(a+b)/r^2\ >\ \cosh(a+b)/r=\cosh f(a+b).
\]
Thus \(f(a+b)<f(a)+f(b)\). The largest of the three required distances would be strictly less than the other two's sum, whereas for three real numbers the largest pairwise distance exactly equals that sum. This contradiction applies even if some original logs coincide. So no first POVM can simultaneously attain pair equality. Compact attainment proves \(\mathcal C_1(p)>r^2 C(p)\) for every fixed prior with at least three positive coordinates (zero labels may simply be omitted). Consequently any actual full individual strategy suffers strict asymptotic prefactor loss. Binary adaptive equality is the known Acín et al. theorem.

## 6. Exact full-sequential limit for every equi-overlap ensemble

Here all unequal overlaps have magnitude \(r\in(0,1)\). For a history of \(k\) actual local measurements, let \(C_k\) denote the sum/integral over its unnormalized posteriors of the complete-pair cost \(C\). By (10), \(C_{k+1}\ge r^2 C_k\), so \(F_k=\inf r^{-2k} C_k\) is nondecreasing. Fixing any prefix length \(k\) and granting a collective remainder, (7) gives
\[
 L_N(p)/r^{2N}\ \ge\ F_k(p)/(1+\tfrac12 {m\choose2}r^{N-k})
\qquad(N>k).
\tag{16}
\]
Thus \(\liminf L_N/r^{2N}\ge F_\infty:=\sup_k F_k\). If this supremum is infinite the theorem follows already.

Suppose \(F_\infty<\infty\). Define a second continuous homogeneous potential
\[
 G(p)=\sum_{i<j} (p_i+p_j)
     \left(\frac{\sqrt{p_i p_j}}{p_i+p_j}\right)^4,
\]
zero when the denominator vanishes. For any fixed \(\lambda\in(r^4,r^2)\), there is a finite constant \(c=c(r,\lambda)\) so that for \(0\le u,v\le1/2\),
\[
 v^4\le \lambda u^4+c(v-r u)^2.
\tag{17}
\]
For proof, choose \(a>0\) with \((1+a)^4 r^4\le\lambda\). If \(|v-r u|\le a r u\), the first term suffices. Otherwise \(u<|v-r u|/(a r)\), so \(v\le(1+1/a)|v-r u|\). Since \(|v-r u|\le1/2\), the second term with \(c=(1+1/a)^4\) suffices. This uses only boundedness, and \(u=0\) included.

By (11),(17), measurement and summation over all histories give
\[
 G_{k+1}\le \lambda G_k+c(C_{k+1}-r^2 C_k).
\tag{18}
\]
For each horizon \(N\), choose an actual \(N\)-step local policy whose normalized terminal cost \(c_N=C_N/r^{2N}\) is at most \(F_N+1/N\). Along this policy put \(c_j=C_j/r^{2j}\), \(g_j=G_j/r^{2j}\) for all prefixes \(0\le j\le N\), and \(a_0=\lambda/r^2<1\). These numbers depend on the selected horizon policy. They satisfy \(c_{j+1}\ge c_j\ge F_j\), and
\[
 g_{j+1}\le a_0 g_j+c(c_{j+1}-c_j).
\]
Consequently for any fixed \(J<N\), after iterating,
\[
 g_N\le a_0^N g_0+c\,a_0^{N-J}(F_\infty+1/N-c_0)
       +c(F_\infty+1/N-F_J).
\tag{19}
\]
Indeed gaps before \(J\) get weight at most \(a_0^{N-J}\); later gaps sum to at most \(c_N-c_J\). Let \(N\to\infty\), then \(J\to\infty\). This proves terminal normalized \(g_N\to0\), despite horizon-dependent policies.

At a terminal posterior choose MAP label \(w\). Its error \(V_0(p)=\sum_{i\ne w}p_i\). If \(p_w=0\), all priors vanish. Otherwise using only the pairs \(wi\),
\[
 V_0(p)-C(p)\le \sum_{i\ne w}\frac{p_i^2}{p_w+p_i}
 \le4G(p).
\tag{20}
\]
The last inequality termwise uses \(p_i\le p_w\) and
\(G_{wi}=p_w^2p_i^2/(p_w+p_i)^3\). The final decision under our near-minimizing terminal-\(C\) policy therefore has normalized error at most \(c_N+4g_N\). Taking limsup gives at most \(F_\infty\), which with (16) proves (3). This proof quantifies over actual measurements at every prefix, not abstract Bayesian transition laws or a finite-horizon numerical fit.

If \(p\) has at least three positive labels, \(F_1>F_0=C(p)\) by Section 5. Dividing by the collective leading coefficient (9) proves the strict full-sequential classification. The value of the supremum in (3) need not be declared finite unless a suitable bounded-prefix policy is established. Formula (3) also does not rule out equality of error exponents, which is a different known result.

## 7. The regular-simplex family: unbounded dimension gap

Let \(d\ge2,m=d+1\), and realize real unit vectors \(\psi_i\) by the normalized projections of the \(m\) coordinate vectors onto the hyperplane perpendicular to all-ones in \(\mathbb R^m\):
\[
 \psi_i=\sqrt{m/d}\,(e_i-\mathbf1/m).
\]
They satisfy \(\sum_i\psi_i=0\), \(\Gamma_{ii}=1,\Gamma_{ij}=-1/d\) for \(i\ne j\), and \(\sum_i|\psi_i\rangle\langle\psi_i|=(m/d)I\). The cyclic coordinate shift restricts to a unitary on the hyperplane (also on its complexification) taking each state vector exactly to the next. Thus these are genuine geometrically uniform states in the source's sense.

For any rank-one effect with amplitude vector \(z=(\langle\xi,\psi_i\rangle)_i\) we have \(\sum_i z_i=0\), even for complex \(\xi\). Write its squared magnitudes in decreasing order \(a_1\ge a_2\ge\cdots\ge a_m\ge0\), \(S=\sum a_i\), and \(B=\sum_{i<j}h(a_i,a_j)\). Because each pair contributes at least half its smaller entry,
\[
 B\ge\tfrac12\sum_{j=2}^m(j-1)a_j.
\]
If \(a_1\ge S/2\), the zero sum gives \(\sqrt{a_1}\le\sum_{j=2}^m\sqrt{a_j}\); weighted Cauchy–Schwarz gives
\[
 a_1\le H_d\sum_{j=2}^m(j-1)a_j.
\]
If \(a_1<S/2\), the latter weighted sum is at least \(S-a_1>S/2\). Both cases yield
\[
 B\ge S/(4H_d).
\tag{21}
\]
Refine arbitrary effects spectrally as in Section 3, and use homogeneity to sum (21) over outcomes with uniform prior \(1/m\). Total posterior mass is \(1\); hence \(\mathcal C_1\ge1/(4H_d)\). Since \(r=1/d,C(p)=d/4\), (2),(3) give the lower ratio \(d/H_d\), unbounded with \(d\). This derivation establishes a dimension family, not finite numerical testing.

For a full local upper bound, on the first copy perform the pair-indexed rank-one POVM
\[
 M_{\{i,j\}}=\frac{d}{m^2}|\psi_i-\psi_j\rangle\langle\psi_i-\psi_j|.
\]
Their sum is \(I\) since the sum of the unweighted matrices is \(m\sum_i|\psi_i\rangle\langle\psi_i|=(m^2/d)I\). For true label \(i\), every incident pair outcome occurs with probability \(1/d\) and every nonincident pair with probability zero. Thus each outcome leaves exactly two equally likely pure states, after which the known adaptive binary optimum on \(N-1\) copies has error \((1-\sqrt{1-d^{-2(N-1)}})/2\). This yields limsup \(L_N/r^{2N}\le d^2/4\), and therefore ratio at most \(d\). In particular the supremum in (3) is finite for this family by (16), proving existence of the finite limit in (4).

The order \(d/H_d\) is also sharp for **one separated copy with a collective remainder**. Take a nonzero zero-sum amplitude vector \(z_1=1,z_{j+1}=-1/(jH_d)\), \(j=1,\ldots,d\). It is realized (up to normalization) by a pure vector in the simplex hyperplane through the simplex tight-frame map. Let \(a=|z|^2,S=\sum a_i\ge1\). Its large-small contributions to \(B\) are at most \(\sum_{j=1}^d1/(j^2 H_d^2)\le2/H_d^2\) (bound the tail by an integral). For small-small entries sorted as above, the cost is at most the smaller entry, giving \(\sum_{j=1}^d(j-1)/(j^2H_d^2)\le1/H_d\). Therefore \(B/S\le3/H_d\). Average the rank-one projector orbit of this vector over all coordinate permutations; the average on the hyperplane is \(I/d\), since the permutation-commuting matrix has a common diagonal and common offdiagonal and restricts to scalar. Scaling gives a complete symmetric first-copy POVM, each posterior with the same normalized amplitude profile up to permutation. Thus \(\mathcal C_1\le3/H_d\), and (2) gives ratio at most \(12d/H_d\) for the one-separated-copy problem. Together with (21) this is the asserted exact order. The bound does not substitute a collective remainder for the actual full individual upper in (4).

For \(d=2\) these are the prior trine states. Zhang's exact ratio-two theorem is stronger than (21) there; we do not count it as new.

## Audit status and limits

All source definitions and proof arguments are intended literally for finite pure-state copies, actual PSD POVMs including adaptive classical feedback, normalized or unnormalized nonnegative posteriors, arbitrary finite-dimensional complex Hilbert spaces, with no hidden retained quantum memory. The equal-overlap theorem requires all offdiagonal magnitudes \(r\in(0,1)\); no identical-state or orthogonal degeneracy is covered except by trivial/known separate facts. No claim is made for arbitrary mixed states, spatially multipartite LOCC restrictions, every non-equi-overlap pure ensemble, or equality of exponent beyond the cited prior result. This is private until independent mathematical audit and strict formal verification.
