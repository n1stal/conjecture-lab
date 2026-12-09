# Perfect real same-s pair-state transfer in symmetric association schemes — full classification

**Jaime Nistal · Conjecture Lab · AI-assisted research with OpenAI Codex**  
**Released 9 December 2026.** Mathematical proof independently audited twice; novelty is provisional, not externally peer reviewed. Native Lean verification is pending.

## 1. Exact open question and scope

Hermie Monterde and Hiranmoy Pal, *More graphs with pair state transfer*, arXiv:2505.07982v1 (12 May 2025), v5 (16 Aug 2026), https://arxiv.org/html/2505.07982v5 . §10 explicitly asks to characterize distance-regular graphs **and graphs in association schemes** admitting s-pair PST without vertex PST. §2 defines a **symmetric** association scheme exactly as a set of symmetric 0/1 matrices A_0=I,...,A_d partitioning J, with each A_i A_j in their complex span. A graph belongs to such a scheme if its adjacency matrix lies in that algebra. §2 Theorem3 treats graphs admitting vertex PST; §3 Theorems5/6 settle strongly regular graphs (diameter 2). The theorem below addresses the entire symmetric-scheme part of this question, rather than a restriction to primitive schemes, thin-free schemes, DRGs, or a particular parameter s. In fact we classify all real same-s transfers, including vertex-PST cases already known. This also subsumes the general 2024 Kim et al. DRG question.

The literal dynamics: finite undirected graph X (connected or disconnected, with at least two vertices), with real positive edge weights as allowed in Monterde–Pal §1; A is its real symmetric zero-diagonal adjacency. In particular unweighted simple graphs are included. For s∈R\{0} and distinct a,b, x=e_a+s e_b represents a pure state ray. Perfect same-s transfer to distinct ray y=e_c+s e_d, c≠d, means U(t)x=ηy where U=exp(-itA) and |η|=1. Equal norm makes unnormalized version exact. The graph is regular if A belongs to a symmetric scheme, so L=kI−A and Q=kI+A give equivalent transfer conditions (phase and time reversal, real-state symmetry). We make no claim on differing source/target parameters r,s or arbitrary complex equal s here.

## 2. Scheme facts used

Let B be the Bose–Mesner algebra with nonzero disjoint 0/1 relation matrices R_0=I,R_1,...,R_d. They are symmetric and partition J. Products lie in B, hence symmetric, so commute. Every relation commutes with J, giving constant row sum k_i (valency). A∈B is a real linear combination of positive-index relations, with nonnegative coefficients for the original positive-weight graph convention. Its degree is the constant weighted row sum k. The adjacency exponential U is in B (finite spectral interpolation or series), write U=Σ w_i R_i; row norms Σ k_i|w_i|²=1. Row sum is exp(-itk), modulus 1. For distinct a,b in relation h, define p^h_{ij}=#{z:R_i(z,a)=1,R_j(z,b)=1}. This is (R_iR_j)_{ab}, constant on relation h, and p^h_{ij}=p^h_{ji}. No transitivity assumption.

A relation of valency1 is called thin; its matrix is a permutation, symmetric, so involution. Identity allowed; every other thin permutation has no fixed points since diagonal all zero. Thin permutations commute and form an elementary abelian 2-group. Multiplying any relation R by a thin permutation P produces a single relation of the same valency: PR is a 0/1 matrix in B, so a union of some disjoint relations. If more than one, multiply by P again; the resulting nonzero disjoint 0/1 matrices in B partition R, impossible because R is a single basis relation. This also proves closure of thin permutations. Because they commute, every thin P is an automorphism of every relation graph: P R P^T=R. In particular it acts on each vertex z by the unique P-related vertex, denoted Pz. These facts are valid for any symmetric scheme; no metric assumption.

If a relation R of valency k_R satisfies R² in span{I,R}, then its graph is disjoint complete graphs K_{k_R+1}: any two nonadjacent distinct vertices have zero common neighbors, hence cannot occur at distance2 in a component. Conversely a disjoint union of K_r satisfies R²=(r−2)R+(r−1)I. Write F_R=I−(2/r)(I+R), the real orthogonal reflection on each clique (I−2J_r/r), when this holds.

## 3. The classification theorem (all s, all graphs in a symmetric scheme)

Every nontrivial same-real-s transfer is one of the following four types. All phase/time statements are given by finite exact spectral conditions in §4, including weighted adjacency.

(T) **Thin translation.** For s²≠1 the full transition matrix U is a scalar phase times a nonidentity thin permutation P (ordinary vertex PST); target y=Px. For s=±1 the required target is still Px, with P nonidentity thin, but only the supported spectral phases need agree with P (see §4). In every case source/target rays must differ; in particular a,b cannot form one P-pair when s=±1.

(C3) **Translated triangle reflection.** A positive relation R of valency2 is disjoint triangles, P any thin permutation including identity, U is a phase times P F_R. Here s=2 or 1/2, both source vertices in one triangle, with third vertex c. Before P translation, target is e_a+2e_c when source e_a+2e_b; target is e_c+(1/2)e_b when source e_a+(1/2)e_b. Overall sign absorbed in phase. After applying P to target coordinates we have actual target.

(C4) **Translated quadruple reflection.** A positive relation R of valency3 is disjoint K4; P any thin permutation including identity; U is phase times P F_R. Here s=+1, source vertices in one K4, target is P applied to complementary pair of that clique.

(S4) **Square-neighbor transfer.** A relation R of valency2 has R²=2I+2T for a nonidentity thin permutation T. Its components are C4, T sends each vertex to its opposite in that component. Here s=+1, source b=Ta, and target is Rx/2: the sum of the other two vertices of that square. Only supported spectral phases need agree with R/2 (see §4). No other target.

This is an exact characterization of every graph in the scheme admitting same-s PST: check these finite structural and spectral conditions. For general arbitrary real weights this is a mathematical criterion, not an assertion of computable exact rationality from unspecified real-number representations. Graph WITHOUT vertex PST means no nonidentity thin P passes the full-spectrum test, so remove the full-spectrum (T) case; restricted (T) remains, as do C3/C4/S4. In particular if s²≠1 and no vertex PST, necessarily s∈{2,1/2} and type C3. If s=−1, only restricted thin translation. If s=+1, thin translation, quadruple reflection, or square-neighbor transfer. The theorem is not merely generic strong-cospectral testing on all pairs: only thin relations and clique/square relations of valencies2/3 appear, all tests depend on the scheme eigenmatrix, intersection numbers and adjacency weights, with no search over target pairs or continuous time.

## 4. Exact spectral tests (including coincident graph eigenvalues)

Use the distinct primitive simultaneous spectral idempotents E_ℓ of the **full scheme algebra** (not only A), i.e. projectors onto simultaneous eigenspaces of all real symmetric commuting R_i. Denote p_i(ℓ) the eigenvalue of R_i on E_ℓ, θ_ℓ the eigenvalue of graph adjacency A (may repeat for distinct ℓ). The p_i(ℓ) are algebraic integers calculated from the scheme intersection matrices, or exact simultaneous diagonalization. The θ_ℓ are real weighted linear combinations of these numbers (algebraic for algebraic weights). Each E_ℓ is a real symmetric matrix in B: finite interpolation of the joint distinct spectral tuples gives it as a polynomial in R_i. Its diagonal is constant m_ℓ/n>0 (m_ℓ=rank). For each relation h, trace R_h E_ℓ=p_h(ℓ)m_ℓ gives its entry at relation h = p_h(ℓ)m_ℓ/(n k_h).

Source x=e_a+s e_b with pair relation h has
||E_ℓ x||²=(m_ℓ/n)(1+s²+2s p_h(ℓ)/k_h).
For |s|≠1 all supports nonzero (or equality of the two column norms proves cancellation impossible). For s=±1 supported exactly I={ℓ:p_h(ℓ)≠−s k_h}. Every possible source pair relation h is nonempty by scheme definition.

### 4.1. Full-spectrum sign test

For C3/C4 prescribe W=P F_R, a real symmetric orthogonal involution in B, with signs ω_ℓ=p_P(ℓ)[1−(2/r)(1+p_R(ℓ))]. For thin full-spectrum T prescribe W=P, signs p_P(ℓ)=±1. All these signs are computable; W is never scalar for a nonidentity thin permutation or a genuine reflected 3-/4-clique relation. Indeed P F_R has 3 or4 nonzero entries per row so cannot be scalar I.

A time U=ηW exists precisely when the general commensurability/parity condition below (§4.2) holds on **all** joint eigenspaces, with reference index 0 the all-ones joint eigenspace (always rank1 since J belongs to the scheme; θ_0=k). This applies without change to weighted adjacency. In particular equal graph eigenvalues with different desired signs make the condition fail automatically.

For unweighted adjacency, or more generally integer edge weights, this simplifies to the following exact test: every θ_ℓ is an integer, g=gcd_ℓ(k−θ_ℓ)>0, and (−1)^((k−θ_ℓ)/g)=ω_ℓ/ω_0 for every ℓ. To see integrality necessity, relative phase gives θ_ℓ=k−δ q_ℓ with δ=π/t>0 and q_ℓ integers. Trace A=0 gives nk=δΣ m_ℓq_ℓ; if k=0, the nonnegative-weight graph has no edges, hence no transfer. Otherwise k>0, so δ is rational when k is integer. All θ_ℓ are rational algebraic integers and thus integers. Bézout gives tg/π integer; both signs occur, so this integer must be odd, and the parity condition follows. Conversely t=π/g works exactly, and all such times are odd multiples. Positive rational weights may be scaled to integer weights with corresponding inverse time scaling.

### 4.2. General commensurability/parity condition and restricted signs

For full-spectrum T/C3/C4 use all indices I and the signs of §4.1. For restricted T with s=±1 and h≠relation P (ensuring distinct target), use support I above, desired signs ω_ℓ=p_P(ℓ). For S4 source plus with h=relation T opposite permutation, x is T-invariant, so on supported E_ℓ, p_T(ℓ)=1 (if −1 then projection vanishes); R²=2I+2T gives p_R(ℓ)²=4, desired signs ω_ℓ=p_R(ℓ)/2∈{±1}. In the full-spectrum cases U=ηW, and in the restricted cases Ux=η target; respectively these equations hold iff exp(−itθ_ℓ)=ηω_ℓ for every ℓ∈I (simultaneous projectors). In the full cases both signs occur because W is nonscalar, and in the restricted cases because the target ray is distinct. Reject if two equal θ have different desired signs, or only one distinct θ. Otherwise choose fixed ℓ0∈I and ℓ1 with d0=|θ_ℓ1−θ_ℓ0|>0. If any r_ℓ=(θ_ℓ−θ_ℓ0)/d0 is irrational, no transfer. Else let L be lcm of denominators and q_ℓ=L r_ℓ∈Z, m=gcd absolute q_ℓ>0, δ=d0 m/L. Check (−1)^(q_ℓ/m)=ω_ℓ/ω_ℓ0 for all supported ℓ. This is exact by integer lattice plus Bezout; if holds, times exactly odd multiples π/δ. If fails, no transfer. All source pairs in relation h give same support and test. All data and conditions are given by the eigenmatrix, intersection numbers, and adjacency weights, even when graph eigenvalues repeat. Exact algebraic-number computation is available for algebraic input; for arbitrary real weights this is an exact mathematical condition, not an algorithmic decidability claim.

For graph X lacking vertex PST, it is enough to confirm no nonidentity thin P passes §4.1. Necessity of thin P for vertex PST is also immediate without earlier results: one U column single support implies all U columns support1, hence U scalar phase times one valency1 relation.

## 5. Proof of necessity, real s²≠1

Let Ux=ηy, output support T={c,d} of size2. For any z outside T with w_i≠0 and its relation type (i,j) relative to a,b, cancellation w_i+s w_j=0 implies w_j≠0 and reverse type (j,i) has output (1−s²)w_j≠0. Reverse-type count equals original count p^h_{ij}=p^h_{ji}, and reversal is injective on types. Thus at most2 such z outside T; add at most2 in T: every column of U supported on ≤4 vertices. This holds even with overlapping source/target supports.

Because |s|≠1, source has nonzero projection onto every graph adjacency eigenspace. Indeed such projection E has constant positive diagonal and equal column norms, and E e_a+s E e_b=0 would imply |s|=1. From real x,y, projecting transfer shows e^{-itθ}/η=±1 for each adjacency eigenvalue θ. Thus W=η^{-1}U is real symmetric orthogonal, W²=I and belongs to B, with real coefficients. Its row sum ±1, row norm1 and support size≤4. We classify every possible relation support, using positive valencies that sum to ≤4.

### 5.1. One coefficient, two or three thin relations, one val2 plus thin

One relation of valency r with coefficient a gives |a|r=1 from row sum and a²r=1 from row norm, forcing r=1. Hence W=±P thin, distinct target as T.

If two thin coefficients, multiplying by one thin permutation matrix gives aI+bT, T distinct nonidentity thin, ab≠0. Its square has offdiagonal coefficient 2ab T, impossible. If three thin, multiply one to identity: aI+bT+cS, all coefficients nonzero, T,S nonidentity distinct thin. Their product TS is a third nonidentity distinct thin. The offdiagonal square coefficients 2ab T,2ac S,2bc TS cannot vanish. No support with exactly two/three thin.

If support partition 2+1: W=aP+bR with thin P and val2 relation R (both coefficients nonzero). Multiply by P to get W'=aI+bR', R'=P R one val2 relation. Unitarity W'^2=I gives R'^2 in span{I,R'}, hence disjoint triangles. The eigenvalues of W' on each triangle are a+2b and a−b; both ±1 and distinct since b≠0. Accordingly W'=±F_{R'} (reflection). Need classify output of this block on a two-support same-real-s vector. More generally for a nonscalar unitary block αI+βR' on disjoint K_r (r≥3, β≠0), if source in different cliques, support≥2(r−1)≥4. If source same clique, factor out unit phase α−β and put z=β/(α−β)≠0. Then output within clique has entries 1+H, s+H on source coordinates, H on others, H=z(1+s)≠0 as s≠−1. For r≥5 output≥3; for r=4 need both source coords zero, forcing s=1 excluded (this rules out even unchanged same-s ray). For r=3 need exactly one source coordinate zero. If H=−1, remaining coefficients s−1 and −1, same-s ratio real only if s=1/2 (other orientation equation s²−s+1=0 has no real solutions). If H=−s, remaining 1−s and −s, only s=2. Both give z=−2/3 and desired triangle reflection. Target translated by P after W'. This yields precisely C3.

### 5.2. Four support entries: all thin, or val3 + thin

If four thin coefficients, multiply one to identity: W'=aI+bT+cS+dV with three distinct nonidentity thin permutations and all coeffs nonzero. In W'^2, coefficient of relation T from I,T can cancel only from product SV, since thin group all order2 and each unordered pair of distinct group elements has nonidentity product. Thus SV=T, and the four thin elements are exactly subgroup {I,T,S,TS} of order4. Acting on vertices this subgroup has free orbits of size4 (nonidentity thin no fixed points). W' acts on each orbit by real convolution on F₂² with four nonzero coefficients. The four Fourier eigenvalues all ±1, so coefficients are their signed Walsh sums divided by4. An even number of negative signs means this sign function is ± a character (there are eight such functions on a 4-point group: all positive/all negative or a 2-by-2 split). In that case convolution has only one nonzero coefficient, contradiction. An odd number of negatives makes every Walsh sum ±2, hence each coefficient magnitude1/2. For two source vertices in different orbits output support8; in same orbit all four coordinates remain nonzero because each is ±1/2±s/2 with s²≠1. Contradiction.

If partition 3+1: after multiplying thin P to identity, W'=aI+bR', val3 relation. Unitarity forces disjoint K4 and same block analysis §5.1 excludes any same-s two-support output (even if P translation would change source ray).

### 5.3. Four support entries: val2 plus two thin

Multiply one thin to identity, W'=aI+bP+cR, with P nonidentity thin, R val2, all a,b,c nonzero. Let R'=P R a single val2 relation.

If R'≠R, compute W'^2=(a²+b²)I+c² R²+2ab P+2ac R+2bc R'. Off-diagonal coefficients at each of P,R,R' must be canceled by R². Since all three coefficients nonzero, this requires R² to have nonzero entries on all three distinct positive relations. R² is nonnegative integer matrix of row sum4 and diagonal2, so offdiagonal row sum2; those three relation valencies 1+2+2=5 already exceed2. Impossible.

If R'=R, the two vertices v and Pv have identical R-neighborhoods, each of size2, and are nonadjacent in R (otherwise symmetry gives loop). The two neighbors have degree2, occupied entirely by v and Pv; hence their component is C4, P swaps opposite vertices. All components C4. On the P-even subspace of each block, R eigenvalues ±2 give W' eigenvalues a+b±2c; since c≠0 these must be opposite ±1, so a+b=0 and |c|=1/2. On P-odd subspace R=0 and W' eigenvalue a−b=±1. Thus |a|=|b|=|c|=1/2, W' support exactly each whole 4-cycle block, and all four outputs remain nonzero for same-block source s²≠1; different blocks give8. Impossible.

### 5.4. Four support entries: two val2 relations

Let W=aR+bS, distinct val2 relations, real a,b≠0. Row sum ±1 gives 2(a+b)=±1, row norm1 gives 2(a²+b²)=1. Hence ab=−1/8, a²=1/4±√3/8, b²=1/4∓√3/8. Expand W²=I using commutativity:
 (1/4)(R²+S²) ± (√3/8)(R²−S²) − (1/4)RS=I.
All matrices with integer entries; comparing irrational part entrywise gives R²=S². Then 2R²−RS=4I. Simultaneously diagonalize R,S, real eigenvalues r,s satisfy r²=s² and 2r²−rs=4. They are nonzero. If s=−r, then r²=4/3 impossible because eigenvalues of integer matrices are algebraic integers, their squares likewise, and a rational algebraic integer is integer. Thus s=r in every joint eigenspace, R=S contradiction.

Partitions of support cardinality ≤4 exhausted: one relation (val1,2,3,4), 1+1,1+1+1,1+2,1+1+1+1,1+3,1+1+2,2+2. Only T and C3 possible for real s²≠1, as asserted.

## 6. Proof of necessity, s=±1

Use actual complex U (do NOT assume full spectral support/real U here). Its radial coefficients w_i, row sum modulus1, row norm1. At source a,b the output coordinates w_0+s w_h and w_h+s w_0 have ratio s. If either nonzero, both nonzero and target has same support with same ray, contrary distinct transfer. Thus target support disjoint from source.

For either target c, let (i,j) be its relation type relative to a,b, both positive. If either relation is thin P, say i thin, then c=Pa. Since P automorphism of every relation, d'=Pb has reverse type (j,i), and its output is s times the nonzero output at c. Thus d'=other target and y=Px up to sign. Symmetric reasoning if j thin; this covers exactly restricted T. P nonidentity, and source cannot itself be a P-pair.

Suppose neither target touches a thin relation relative to a or b. All relevant valencies ≥2. For a target with i≠j, Cauchy–Schwarz yields
 1=|w_i+s w_j|² ≤ (1/k_i+1/k_j)(k_i|w_i|²+k_j|w_j|²)≤1.
Equality necessary in both, hence k_i=k_j=2, all other coefficients zero, w_i=s w_j with |w_i|=1/2 (phase adjusted). Row sum is 2(w_i+w_j), modulus2 if s=1 or0 if s=−1; impossible. Therefore each target has equal relation indices i=j∈positive nonthin relations. If s=−1, the output would be zero. Thus s=+1 and |w_i|=1/2 with k_i∈{2,3,4}. k_i=4 exhausts norm, then row sum magnitude2, impossible. Both targets must use same i: two different such relations have combined valency≥4, and if exactly4 then both val2 and same phase w_i=w_j=η/2 from target plus values, again row sum modulus2; otherwise norm>1. Thus T=Γ_i(a)∩Γ_i(b) exactly two vertices, where Γ_i denotes R_i-neighbor set.

If k_i=2, Γ_i(a)=Γ_i(b)=T. Then (R_i²)_{ab}=2. R_i² belongs to algebra, so its coefficient2 on the relation T' containing pair (a,b) is constant. Since row sum4 and diagonal2, offdiagonal sum2 forces T' valency1, all other coefficients zero. Thus R_i²=2I+2T', T' nonidentity thin. All components of R_i are C4: for every v, the opposite T'v has identical neighbor set (common neighbors2), and the 2-regular twin argument gives C4. Source b=T'a, target y=R_i x/2, exactly S4; restricted phase test in §4.2 is necessary and sufficient.

If k_i=3, there is unique z∈Γ_i(a) outside Γ_i(b). It is not target and not a. Let j be its relation to b (thus j≠i; may be identity if z=b). Cancellation gives w_j=−w_i, so row norm ≥(3+k_j)/4, hence k_j=1 and no other coefficients nonzero. Denote P=R_j, possibly identity. Then U=w_i(R_i−P). Multiply by P to obtain P U=w_i(R'−I), R'=P R_i a single val3 relation. Since |w_i|=1/2 and R' symmetric, unitarity forces (R'−I)²=4I, or R'^2=2R'+3I, hence disjoint K4. Up to phase U=P F_{R'}. K4 reflection transforms a plus state to a plus state iff both source vertices in the same K4: in different blocks each source contributes all four nonzero entries, disjoint support8; same block yields negative complementary plus state. Therefore target is P image of complementary pair, exactly C4.

This exhausts every s=±1 case without a full-support assumption.

## 7. Sufficiency, tests and original significance

Each of the four types is sufficient under its phase test and source relation restriction: T is direct permutation translation; C3/C4 exact reflection formulas; S4 exact square neighbor mapping R x/2. For C3 or C4, P nonidentity cannot send a vertex into its same R-clique, since P relation disjoint from I and R; it is an automorphism of R and therefore translates the entire clique to another disjoint clique. Thus distinct source-target rays automatic; P=I already changes at least one vertex. S4 opposite pair goes to disjoint pair, T restricted source not a P-pair goes disjoint, and s²≠1 swap of a P-pair gives distinct rays. The time tests give actual positive times for all cases.

This is a complete characterization of the ENTIRE original symmetric association scheme question, including arbitrary relations, repeated graph eigenvalues, and arbitrary same-real-s parameter. For graphs without vertex PST specifically, the finite criterion is: reject if any nonidentity thin permutation passes global §4.1; then accept iff at least one restricted T, C3, C4, S4 test passes. It reduces previously unknown transfer structure to only thin translations, triangle/quad-clique reflections, or squares. Tests are all from scheme intersection numbers / eigenmatrix, not an enumeration over vertex pairs or time.

The DRG specialization can be simplified further to antipodal fibers sizes2,3,4 (outside complete/cycles), as separately proved. Crucially this theorem **does not assume** an association scheme is metric; it uses all valency patterns and thin-relation algebra, which were absent in the DRG-only theorem. It directly covers the wider explicit 2026 §10 question, also under the weighted interpretation of §1, and requires no connectedness of X.

## 8. Relation to earlier work

The original question is the first question of §10 of Monterde and Pal [1], whose positive-weight graph definition (§1) and symmetric association-scheme definition (§2) are both covered here. Their Theorems 3, 5 and 6 treat schemes admitting ordinary vertex PST and the strongly regular cases; those results are prior. Their Theorems 1 and 2 provide generic real-state spectral criteria; §4 specializes the familiar phase constraints to the small structural alternatives proved here.

Kim et al. [2, §9 Question 3] posed the earlier distance-regular question. The complete-graph, cycle, and vertex-PST cases already treated in the literature should not be counted as new. The method here does not require a metric scheme and gives the broader classification asked for in [1].

### References

[1] H. Monterde and H. Pal, *More graphs with pair state transfer*, arXiv:2505.07982, first submitted 12 May 2025, version 5 dated 16 August 2026. https://arxiv.org/abs/2505.07982 ; https://arxiv.org/html/2505.07982v5

[2] S. Kim, H. Monterde, B. Ahmadi, A. Chan, S. Kirkland and S. Plosker, *A generalization of quantum pair state transfer*, Quantum Information Processing 23 (2024), article 369. DOI: 10.1007/s11128-024-04574-9 ; https://arxiv.org/abs/2404.16654

[3] G. Coutinho, C. Godsil, K. Guo and F. Vanhove, *Perfect state transfer on distance-regular graphs and association schemes*, Linear Algebra and its Applications 478 (2015), 108–130.

[4] C. Godsil, S. Kirkland and H. Monterde, *Perfect state transfer between real pure states*, SIAM Journal on Matrix Analysis and Applications 46 (2025), 2093–2115.
