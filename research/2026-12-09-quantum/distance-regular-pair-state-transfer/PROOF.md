# Perfect pair-state transfer on distance-regular graphs: a complete classification

**Jaime Nistal · Conjecture Lab · AI-assisted research with OpenAI Codex**  
**Released 9 December 2026.** Mathematical proof independently audited twice; novelty is provisional, not externally peer reviewed. Native Lean verification is pending.

## 1. Statement and scope

We classify perfect continuous-time state transfer between rays represented by `e_a+s e_b` and `e_c+s e_d`, for nonzero real `s` and distinct vertices within each pair, on every finite connected simple unweighted distance-regular graph. The adjacency, Laplacian, and signless Laplacian walks are equivalent up to a phase and time reversal on regular graphs.

Outside the previously classified complete graphs and cycles, only antipodal distance-regular graphs with antipodal classes of size 2, 3, or 4 can have such transfer. For each of these cases we give explicit necessary and sufficient conditions on the parameters and spectrum; the tests are finite and use only the intersection array. This answers the full distance-regular-graph characterization in Kim et al. [1], §9 Question 3, and the antipodal non-vertex-PST question in Monterde [2], §10.4 Problem 4. It also answers the still-open distance-regular-graph part of Monterde–Pal [3], §10, concerning graphs with pair-state but no vertex perfect state transfer.

Complete graphs and cycles are credited to [1,2] (complete-graph cases as corrected in [2,4]); strongly regular graphs and graphs in association schemes already admitting vertex perfect state transfer are credited to [1,3]. Under the convention that all nonzero distance-relation graphs are connected, complete graphs count as primitive, so the primitive existential subquestion alone has known affirmative cases. Our contribution is the full higher-diameter classification, not a claim that all primitive graphs including complete ones fail, nor that arbitrary association schemes have been classified.

## 2. The intermediate matrix classification

For complete graphs K_n the old corrected table is:
- K_2: s≠±1, swap the two coefficient positions, earliest π/2.
- K_3: s=2, e_a+2e_b → e_a+2e_c, where c is remaining vertex; or s=1/2, e_a+(1/2)e_b → e_c+(1/2)e_b. Earliest π/3.
- K_4: s=1, plus state on one pair → plus state on complementary pair, earliest π/4.
- No others. This is prior Monterde thesis Cor9.5.3 (s nonzero throughout).
For cycles C_n, n≥4, the prior Kim et al Theorem6.5 gives (up to relabeling by cycle symmetries/reversing a transfer):
- C4: e_0+s e_1→e_2+s e_3 (any real s≠0, π/2); e_0+s e_2→e_2+s e_0 (s≠±1, π/2); e_0+e_2→e_1+e_3 (π/4).
- C6: e_0−e_2→e_3−e_5 (π/2); e_0+2e_2→e_0+2e_4 (π); e_0+(1/2)e_2→e_4+(1/2)e_2 (π).
- C8: e_0−e_2→e_4−e_6 (π/√2); e_0+e_4→e_2+e_6 (π/2).
- No others. The displayed times are minimum; all occurrences odd multiples there (real-state periodicity). A connected graph with degree ≤2 is a complete graph, cycle, or path; finite connected **regular** graph of degree2 is cycle, degree1 K2, degree0 K1, so prior cases cover every low-degree DRG.

Now let X be any remaining graph, so valency k≥3 and diameter D≥2. Denote A_j the distance-j adjacency matrices, k_j their row sums. Write U=e^{-itA} (the other two standard walks on this regular graph differ only by phase/reversing time, and all listed output maps are real involutions on the specified states). When k_D=1 let P=A_D, the antipodal involutive permutation. If a positive-distance relation R=A_j consists of disjoint complete graphs K_r, write F_R=I−(2/r)(I+R), a real orthogonal involution acting on every clique by reflection I−2J_r/r.

**An intermediate complete list** of nontrivial real same-s pair transfers is:

(P) k_D=1, s≠±1, and U is a scalar phase times P. Target y=P x (ordered antipodal translate). Source pair arbitrary (including antipodal source when s≠±1). This is ordinary vertex PST.

(P±) k_D=1, s=±1, source distance h=D(a,b)<D and Ux=η P x. This last time condition is NOT left existential; exact reduced spectral parity test in §3. Target exactly P x. Source pair cannot be antipodal here.

(C3) R=A_j consists of disjoint triangles K3 (k_j=2), U is phase times F_R, and source two vertices in that same triangle. s=2 or s=1/2. Targets as in K3 above within that triangle. Both retain one source vertex. (In a noncycle DRG k_j=2 only possible j=D, antipodal class size3, proof below.)

(C4) R=A_j consists of disjoint K4 (k_j=3), U is phase times F_R, and s=1 with source in one clique. Target complementary pair of the same clique.

(PC4) k_D=1 and R=A_j consists of disjoint K4, U is phase times P F_R. s=1 with source in one clique of R. Target is P applied to complementary pair of that clique.

There are **no other possibilities**. In particular a graph admits such transfer if and only if at least one of these five explicit tests is met (or it is a previously classified complete/cycle case). These conditions are not simply the usual strong-cospectral criterion on arbitrary pairs: the theorem eliminates all candidates outside specific antipodal and 3-/4-clique relation patterns, and the following finite tests depend only on D+1 eigenvalues and intersection numbers.

## 3. Exact spectral tests from the intersection array

Let θ_0=k>θ_1>...>θ_D be distinct adjacency eigenvalues, E_i their orthogonal projectors. From the distance-regular recurrence A_j=v_j(A), v_0=1,v_1=z, we can calculate v_j from intersection array. Also all θ_i are the distinct real roots of the (D+1)×(D+1) tridiagonal intersection matrix (standard; van Dam–Koolen–Tanaka 2016 EJC DS22 Proposition2.7 https://www.combinatorics.org/ojs/index.php/eljc/article/download/DS22/pdf/ ). Let p_j(i)=v_j(θ_i). k_j=v_j(k).

Check whether R=A_j is a union of K_r by testing k_j=r−1 and for every i,
 p_j(i)^2=(r−2)p_j(i)+(r−1).
Indeed this means R²=(r−2)R+(r−1)I; hence any nonadjacent vertices in a component have zero common neighbors and no distance-two pair. Each component complete, of size r by regularity. Conversely that equation holds for disjoint K_r. No graph-specific isomorphism search.

When k_D=1, P E_i=p_D(i)E_i with p_D(i)=±1. The eigenvalue of F_R on E_i is f_i=1−(2/r)(1+p_j(i))∈{±1}; products P F_R have signs p_D(i)f_i.

For any prescribed target matrix W in {P,F_R,P F_R}, W real symmetric involution in the adjacency algebra, let w_i=±1 be its eigenvalues at E_i. Existence of a time with U=η W is equivalent to this purely finite test:
- all θ_i integers;
- g=gcd_i(k−θ_i)>0, and for every i,
  (−1)^((k−θ_i)/g)=w_i/w_0.
If holds, times are odd positive multiples of π/g (W has both signs in the relevant cases). Proof: relative phase implies t(k−θ_i)∈π Z for all i. Set δ=π/t>0 and integers q_i satisfying k−θ_i=δ q_i. Trace zero gives n k=δ Σ_i m_i q_i, where m_i positive multiplicities and denominator nonzero because at least two θ_i. Thus δ rational; all θ_i rational algebraic integers, hence integral. Bezout with gcd g shows t g/π is integer. To obtain at least one opposite relative sign this integer must be odd, and desired parity holds exactly. Conversely t=π/g then works. Thus (P), (C3), (C4), (PC4) use finite integer spectral tests.

For (P±) fix h∈{1,...,D−1} and s=±1. The support indices are exactly
 I_{h,s}={i : p_h(i)≠−s k_h}.
To prove, each E_i lies in distance algebra with diagonal m_i/n; trace A_h E_i=p_h(i)m_i implies E_i entry at distance h is p_h(i)m_i/(n k_h). Then ||E_i(e_a+s e_b)||²=2(m_i/n)(1+s p_h(i)/k_h), so condition as given. Here both signs p_D occur on support: otherwise P x=±x, impossible since a,b nonantipodal and P x has disjoint support. In particular |I|≥2.

Pick reference i0∈I and any other i1. Let δ0=|θ_i1−θ_i0|>0. Form finite real algebraic numbers r_i=(θ_i−θ_i0)/δ0. If any irrational, no transfer. Otherwise write all r_i as reduced rationals and let L be lcm of denominators, q_i=L r_i∈Z, M=gcd of q_i (absolute), δ=δ0 M/L>0. This is the largest common positive lattice spacing for supported eigenvalue differences. Verify for all i∈I
  (−1)^(q_i/M) = p_D(i)/p_D(i0).
If true, (P±) exists at times odd multiples π/δ; if false, impossible. Proof exactly Bezout and relative phases applied to support, without need full graph spectrum integrality. Since P is scalar sign on each E_i, Ux=η P x iff those supported phases agree. All a,b at this distance have identical support test. This determines all (P±) occurrences using only 2D−2 possible (h,s) choices.

The tests are algorithmically exact: real algebraic root identification, rationality, integer gcd and divisibility are decidable via standard algebraic number arithmetic. The finite array characterization is explicit and independent of graph size n beyond parameters; no exponentials left in tests.

## 4. Proof of the matrix classification

### 4.1. Valencies, antipodal permutation

Standard DRG facts: k_{j+1}/k_j=b_j/c_{j+1}, with b nonincreasing and c nondecreasing, so sequence k_j unimodal. Also for a non-antipodal DRG k≤k_D(k_D−1) (Brouwer–Cohen–Neumaier *Distance-Regular Graphs*, Prop5.6.1; explicitly reproduced in van Dam–Koolen–Tanaka 2016 EJC DS22 §13.4 p86). Consequently k≥3 and k_D≤2 force an antipodal relation: A_D is disjoint cliques K_{k_D+1}. If k_D≥3, unimodality implies all k_j≥3 j>0. If k_D≤2, by antipodality k_{D−1}≥k: for D≥3 take any antipode y of x, each neighbor z of y has distance exactly D−1 from x (distance at least D−1; distance D would make y,z antipodal to each other, impossible adjacent). Thus at least k such vertices. For D=2, k_{D−1}=k trivially. Unimodality yields k_j≥3 for each 1≤j<D in either case. If k_D=1, P=A_D is involutive permutation, and A_jP=A_{D−j} for all j (standard antipodal-double-cover identity, expressly used by Kim et al §6.3 Eq preceding Theorem6.6). P commutes with A since in its algebra. This is enough structure; we do not otherwise classify which j can give clique relations, because the spectral test above decides them exactly.

Write U=Σ_{j=0}^D w_j A_j; k_0=1. Unitary row norm: Σ k_j|w_j|²=1. For fixed a,b at distance h, the number of x with ordered pair type (i,j)=(dist(x,a),dist(x,b)) equals p_{ij}^h=p_{ji}^h (distance regularity). This is distinct from spectral p_j(i); the two-index notation with superscript is an intersection number. No symmetry automorphism swapping a,b is required.

### 4.2. Real s≠±1

Suppose Ux=ηy where source x=e_a+s e_b, target y=e_c+s e_d, both two nonzero coordinates. Let T={c,d}. Each x-coordinate z∉T with U_{za}=w_i≠0 satisfies w_i+s w_j=0, so w_j≠0 and reverse type (j,i) has w_j+s w_i=(1−s²)w_j≠0. There are equally many reverse-type vertices, all in T. Distinct cancellation types have distinct reverse types, so at most 2 such z outside T. Add at most 2 in T: column support size ≤4, equal to Σ_{j:w_j≠0}k_j. (This sparse-column principle in fact holds for every complex s²≠1.)

If k_D≥2, at most one positive-distance relation coefficient is nonzero: every j<D has k_j≥3, and k_D≥2. Thus U=αI+β R (possibly α=0), R=A_j. Scalar U impossible for distinct transfer, so β≠0. Unitarity forces R² in span{I,R} by expanding U*U, hence disjoint clique components of size r=k_j+1≥3.

Here is exact block analysis, also used below. If a,b in distinct clique components, each contributes at least r−1≥2 distinct nonzero off-diagonal coordinates, supports disjoint, output at least 4 impossible. If a,b in same clique, unitary block αI+β R=(α−β)I+β J_r, with |α−β|=1 (eigenvalue on sum-zero subspace). Remove this common phase, put z=β/(α−β)≠0, H=z(1+s)≠0 since s≠−1. The output coordinates in that clique are
 at a: 1+H; at b: s+H; at every other position: H.
If r≥5, at least 3 off-source coordinates nonzero; impossible. If r=4, both source positions must be zero to give two nonzero, forcing s=1, excluded. If r=3, H nonzero and exactly one source position vanishes (both cannot vanish since s≠1). When H=−1, remaining values s−1 and −1. They represent the same-s target up to phase only if s−1=−s (s=1/2, with coefficient1 position at the third vertex) or s(s−1)=−1, which has no real solution. When H=−s similarly remaining values 1−s and −s force s=2 or s²−s+1=0 (no real solution). In both real possibilities z=−2/3 and U is scalar phase times F_R=I−2J_3/3 in each component. Targets exactly type (C3) as shown by direct substitution. This proof rules out even unchanged two-support output of a nonscalar clique unitary of size ≥4 for s≠±1, a fact needed in the mixed case.

If k_D=1, let P=A_D. With column support≤4, possibilities are U=α I+β P, U=α I+β R for one j<D, or U=α P+β R for one j<D with k_j=3 (both α,β≠0, no identity possible because support already 4). This is exhaustive because k_j≥3 for j<D. Scalar I is absorbed. In second case same block reasoning (r≥4) forbids. In mixed third case U P=αI+β A_{D−j}, with relation valency 3 because P permutation and R valency3. Its unitarity forces this relation union K4. Applying U P to x would yield η P y (since U,P commute), a two-support vector with same real s. The block reasoning excludes even unchanged state, contradiction.

In first case U=αI+β P. If a,b in distinct antipodal pairs, both α and β nonzero would create four output coordinates, impossible; α=0 gives full P type, β=0 scalar. If a,b same antipodal pair, output only these two positions. Distinct same-s ray requires swapped ordering (since s²≠1); equations α+β s=η s, β+α s=η imply α(1−s²)=0, so α=0. This is precisely type (P).

### 4.3. s=±1 (any graph)

At a,b the output coordinates w_0+s w_h and w_h+s w_0 have ratio s. If either is nonzero, then both nonzero, the target support is {a,b} and the ray unchanged (order swap only multiplies ±1). Hence for distinct transfer both vanish and T disjoint from {a,b}.

For target vertex z, |w_i+s w_j|=1, where i=dist(z,a)>0, j=dist(z,b)>0. If i≠j and k_i,k_j≥2, Cauchy–Schwarz gives
 |w_i+s w_j|² ≤ (1/k_i+1/k_j)(k_i|w_i|²+k_j|w_j|²).
Whenever both ≥3 the RHS≤2/3; whenever one is 2 and the other ≥3 it is ≤5/6. Thus if k_D≥2, by §4.1 all distinct distances forbidden at target. If same i=j, s=−1 gives 0 so impossible; s=1 yields |w_i|=1/2 and k_i≤4.

Consider k_D≥2 first. If one target uses equal distance i with k_i=2, then i=D and relation consists of triangles by §4.1. The other target must use same i, because any other relation j (k_j≥3) with |w_j|=1/2 gives norm >1. But two distinct vertices in a union of triangles have at most one common neighbor in that relation, impossible for two targets. If k_i=4, norm exhausted by w_i A_i, impossible unitary: A_i²=4I but its row sum 4 gives eigenvalue4. For k_i=3, both targets must use same equal distance i because any other positive relation (even k_D=2) yields norm at least 5/4. Thus T=Γ_i(a)∩Γ_i(b), exact two vertices. The unique x'∈Γ_i(a)\Γ_i(b) cannot be a. If x'≠b then dist(x',b)=j>0, j≠i, and x' is not target, so w_j=−w_i, yielding norm at least (3+2)/4>1. Hence x'=b, h=i, and source coordinate cancellation w_0=−w_i. Norm exhausted, U=w_i(A_i−I), and unitarity forces (A_i−I)²=4I, so A_i is union K4. Source a,b in one clique, target other two of it. Up to phase this U is F_R and proves type (C4) only.

Now k_D=1. If source a,b antipodal, x=(I+sP)e_a, hence
 U x=Σ_j (w_j+s w_{D−j}) A_j e_a.
All interior sphere sizes≥3, so output support2 necessitates all interior coefficients zero. Then only source coordinates remain, already proved unchanged or both zero; impossibility. Thus source pair not antipodal.

If any target is antipode Pa of a (or Pb of b), the reverse distance type appears at Pb (resp. Pa); exact one vertex of each such type because antipode unique. For s=±1, reversing type multiplies value by s, so both antipodes must be targets and their coefficients have ratio s. Therefore y=P x up to sign, which is exactly type (P±), and §3 provides full time test. No other candidate target containing an antipode.

If neither target is Pa or Pb, their distances from a,b are <D and positive, so Cauchy–Schwarz as above forces s=1 and equal distances i≤D−1 with |w_i|=1/2 and k_i=3 or4. k_i4 impossible as above. Both targets use same i (other interior relations ≥3). Again common i-sphere intersection exactly T and unique x'∈Γ_i(a)\Γ_i(b). If x'=b, same argument gives type (C4). Otherwise dist(x',b)=j>0 with j≠i, w_j=−w_i. If j<D, norm≥6/4 contradiction. Hence j=D, x'=P b, w_D=−w_i. Norm saturated since k_D=1, giving U=w_i(A_i−P). Multiply by P to get U P=w_i(A_{D−i}−I), unitary with relation valency3. Therefore A_{D−i} union K4; up to phase U=P F_R for R=A_{D−i}. The K4 reflection F_R sends a plus state to another plus state iff both source vertices in one clique (different cliques give 8 nonzero output coordinates, each entire 4-clique column has nonzero entries). For same clique it sends plus source to minus complementary plus. Therefore target P(complement within clique), precisely (PC4). This exhausts all cases with k_D=1, all s±1.

### 4.4. Sufficiency and distinctness

Each of (P), (P±), (C3), (C4), (PC4) follows by its finite time test in §3 and explicit block action. (P) even when source antipodal is distinct ray because s²≠1. (P±) source not antipodal ⇒ antipodal image disjoint. (C3) changes one source position, (C4) complementary pair disjoint. (PC4) R has valency3 and positive relation not D because k_D=1. Thus a clique of R contains no antipodal pairs; P maps it to another clique because P commutes R, hence distinct clique or same? It cannot be same since then a and Pa would both belong and be at distance D, contradict j≠D. Consequently target pair disjoint from source in (PC4). All real-state maps repeat at odd multiples of their minimum transfer time by the spectral phase test; regular L and Q models give same transfer types as stated.

**Conclusion:** this fully classifies which distance-regular graphs admit perfect real same-s pair state transfer and which source/target pairs, with exact minimum times via finite intersection-array spectral arithmetic. In particular the full broader Kim et al Q3 and Monterde thesis Problem4 are answered. For primitive noncomplete DRGs no clique relation can be disconnected and k_D=1 impossible, so the classification immediately implies no real same-s transfer. The earlier separate proof also excludes all complex s in that primitive setting.

## 5. Reduction to antipodal classes

Primary M. R. Alfuraidan, J. I. Hall, *Smith's Theorem and a characterization of the 6-cube as distance-transitive graph*, J. Algebraic Combinatorics 24 (2006), 195–207, DOI 10.1007/s10801-006-0016-5, https://users.math.msu.edu/users/halljo/research/six-lite.pdf PDF p3, Theorem2.2: for any connected DRG, a distance congruence I (union of distance relations forming an equivalence relation) consists of all multiples of some t in [0,D]; if 2<t<D then valency k=2; if t=2 the graph is either complete multipartite of diameter2 or bipartite. They also explicitly note complete graphs are antipodal and primitive under the literal one-fiber convention, confirming our scope caveat.

Suppose R=A_j is a disjoint union of K_r with r=3 or4 in a noncomplete noncycle DRG (k≥3,D≥2). Then I={0,j} is exactly its clique equivalence congruence. If j<D, necessarily j>1 (distance-1 graph X connected and noncomplete). Theorem2.2 yields j=2, and since I contains no 4, D=3. Hence X is bipartite, and each side is connected under its distance-2 relation (any path within same side can be shortened in 2-edge hops); indeed because D=3 every pair on same side has distance2. Therefore its two parts each have size r. If r=3, k≥3 forces X=K_{3,3} with diameter2, contradiction. If r=4, k≥3 but k=4 again diameter2, so k=3 and X=K_{4,4} minus a perfect matching ≅Q_3, the 3-cube.

For Q_3, adjacency eigenvalues θ=[3,1,−1,−3], antipodal permutation signs P=[+1,−1,+1,−1] in that order (view it as 3-bit hypercube or crown matrix). The relation R=A_2 cliques are the even/odd bipartition halves. F_R=I−(I+R)/2 has signs [−1,+1,+1,−1], because the first and last eigenspaces are the bipartition-constant space and the remaining eigenspaces sum to zero within each half. The full spectral gcd g=2 gives required relative signs (+1,−1,+1,−1). But F_R's relative signs are (+1,−1,−1,+1), and P F_R's relative signs are (+1,+1,−1,−1). Neither equals the required signs. Thus neither U∝F_R nor U∝P F_R can occur at any time. This excludes every possible clique relation j<D from types C3, C4 and PC4. At j=D, the relation is exactly antipodal fibers of size r. PC4 additionally requires k_D=1 whereas K4 requires k_D=3, so PC4 is impossible in every actual DRG.

**Clean final classification theorem (for all finite connected simple DRGs, real s≠0, all A/L/Q):** use the previously known corrected complete/cycle tables in §2. In every other DRG, perfect same-s pair transfer between distinct rays occurs only in the following three graph types, with exact necessary/sufficient tests:
1. Antipodal double cover (fiber size2, k_D=1): for s≠±1, full vertex PST test of §3 with W=P, arbitrary source pair and target Px. For s=±1, source not antipodal, target Px, and restricted support sign test of §3 for that source distance h. No other transfer.
2. Antipodal triple cover (fiber size3, k_D=2): s=2 or 1/2 and both source vertices in the same fiber. The third and one source vertex receive the coefficients as in K3 in §2; global time test with W=I−2(I+A_D)/3.
3. Antipodal quadruple cover (fiber size4, k_D=3): s=1, both source vertices in one fiber, target complementary pair. Global time test with W=I−(I+A_D)/2.

All other graphs and parameters excluded. For all listed times use the exact gcd/parity algorithm in §3, and all positive occurrences are odd multiples of the minimum. Thus the existence, source-target pairs, and minimal transfer times are fully decidable from the intersection array, and no noncomplete primitive DRG admits such transfer.

## References

[1] S. Kim, H. Monterde, B. Ahmadi, A. Chan, S. Kirkland, S. Plosker, *A generalization of quantum pair state transfer*, Quantum Information Processing 23, 369 (2024), DOI 10.1007/s11128-024-04574-9; arXiv:2404.16654v2, §1, §6, and §9 Question 3. https://arxiv.org/html/2404.16654v2

[2] H. Monterde, PhD thesis (2025), §9.5, §9.8, §10.4, Problem 4. https://mspace.lib.umanitoba.ca/server/api/core/bitstreams/5459043e-de2b-4617-b323-694eca552e14/content

[3] H. Monterde, H. Pal, *More graphs with pair state transfer*, arXiv:2505.07982v5 (2026), Theorems 3, 5, 6 and §10. https://arxiv.org/html/2505.07982v5

[4] S. Kirkland, H. Monterde, S. Plosker, *Perfect (s,r)-state transfer*, arXiv:2609.10713v1 (2026), §3.1. https://arxiv.org/html/2609.10713v1

[5] A. E. Brouwer, A. M. Cohen, A. Neumaier, *Distance-Regular Graphs*, Springer (1989), especially §§4–5.

[6] E. R. van Dam, J. H. Koolen, H. Tanaka, *Distance-regular graphs*, Electronic Journal of Combinatorics, Dynamic Survey DS22 (2016), §§2.5 and 13.4. https://www.combinatorics.org/ojs/index.php/eljc/article/download/DS22/pdf/

[7] M. R. Alfuraidan, J. I. Hall, *Smith's Theorem and a characterization of the 6-cube as distance-transitive graph*, J. Algebraic Combinatorics 24, 195–207 (2006), DOI 10.1007/s10801-006-0016-5. https://users.math.msu.edu/users/halljo/research/six-lite.pdf
