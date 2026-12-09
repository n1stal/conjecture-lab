# Completion of the Jovović–Koledin–Stanić double-comet conjecture

**Jaime Nistal · Conjecture Lab · AI-assisted research with OpenAI Codex**  
**Released 9 December 2026.** Mathematical proof and directed-interval certificate independently audited and replayed twice, plus a third replay by the editor. Novelty is provisional, not externally peer reviewed. Native Lean verification is pending. Uses the original reported check for n≤20 and the October 2026 preprint theorem for n≥200, and covers **every** residual order 21≤n≤199. Standalone checker: [certificate.js](certificate.js). It enumerates only 9,727 specially marked rooted-component shapes, not all trees of any whole large order.

## 1. Exact scope, prior results, and novelty

I. Jovović, T. Koledin, Z. Stanić, “Trees with small spectral gap”, Ars Mathematica Contemporanea 14 (2018), 197–207, published online August 25, 2017, https://poincare.matf.bg.ac.rs/~zstanic/Papers/amc3.pdf , p.198 §2 Conjecture 2.1. Their double comet C(k,l) attaches k pendant vertices to **each** endpoint of a path on l≥2 vertices, hence order 2k+l. The spectral gap is literally the difference of the first two adjacency eigenvalues, not the Laplacian gap, nor the second-largest absolute eigenvalue. Conjecture: for every order n≥2, some double comet minimizes this gap among all trees. The original p.198 explicitly reports complete computer verification for every n≤20 and uniqueness of a minimizing tree: paths for n≤8, C(2,n−4) for 9≤n≤11, C(3,n−6) for 12≤n≤15, C(4,n−8) for 16≤n≤20. We cite that existing complete verification, not claim to have replayed it.

D. Cai, Z. Chen, X.-D. Zhang, “A finite threshold for the double-comet conjecture”, arXiv:2610.02913v1 (October 2, 2026), https://arxiv.org/pdf/2610.02913 , Theorem 1.2, proves every gap-minimizing tree is a balanced double comet for n≥200. They explicitly leave only orders 21 through 199 unresolved in the introduction and §8. We use their proved general estimates (specific numbers below), and give our own additional estimates and rigorous finite residual check. Thus the new work closes the full remaining interval and yields the entire original conjecture, in fact every minimizer is a balanced double comet. It does not resolve the separate all-n uniqueness of the integer k. Prior K. Kumar, B. Mohar, S. Pragada, H. Zhan arXiv:2601.10036 on spectral centers/convex combinations, and Wenxin Hou May 2026 talk, are credited via Cai et al. Current exact-title, residual-range and registry searches (Conjectures.io, Palomar/Delphi, LTS, TrureTuring, LAIF, arXiv November/December 2026) found no prior completion of 21..199; EmergentMind specifically lists these as open. Registry-wide programmatic coverage unavailable, so novelty provisional.

## 2. Prior estimates used exactly

Let T be any minimizing tree of order 21≤n≤199, R=λ1(T), β=λ2(T), g=R−β. The following uses Cai et al. with their notation.

**Comparator.** Their Theorem3.1 gives for k≥3 and l=n−2k≥2
g(C(k,l)) ≤ (k−1)^{−(l−2)/2}, improved for l≥3 by factor 1−2/[k(k+1)].
Let u be a certified upper bound on the gap of at least one balanced double comet of order n (the checker chooses the best of these upper estimates, and for n<34 additionally compares rigorous actual spectral brackets). At k=5, this bound is (14/15)2^{−(n−12)}, which is <n^{−2} and <1/162 for every n≥21: first check n=21, then n²·2^{−n} decreases for n≥21. Cai Lemma5.1 gives R>2+1/162 if R>2. Their proof p.12 classifies trees of order ≥10 with R≤2 as the path P_n, the singly forked Y(1,1,n−3), or the double-fork C(2,n−4), with respective gaps ≥12/(n+1)², ≥8/(n−1)², ≥4/(n−3)², all >n^{−2}. Hence R>2+1/162 and β=R−g>2. In fact β>2+1/162−u. This extends the cited low-radius exclusion to n≥21 using the sharper explicit competitor, rather than their n≥35 corollary.

**Spectral center, Cai Lemma6.1.** There are two selected connected rooted trees (H_i,a_i), i=1,2, with radii β≤r_i<R. Either χ=0: T obtained by joining a1 to a2 by an edge, r_i>β, both components selected. Or χ=1: remove one vertex v of T, two branches H1,H2 rooted at its neighboring vertices have r1=r2=β; other branches together have z≥0 vertices. In edge case z=0. This dichotomy is proved by interlacing and orienting toward a component of radius>β, or using a β-eigenvector vanishing at the center vertex. It holds regardless eigenvalue multiplicity.

Let p_i be positive unit Perron vector of H_i. Choose maximum w_i with smallest distance D_i=dist(a_i,w_i) from a_i, h_i=|H_i|, N_i=floor(r_i²), e_i=h_i−N_i−D_i. By Cai Lemma4.1 e_i≥0. Put E=e1+e2+z, S=D1+D2+χ=n−N1−N2−E. Each h_i≥N_i+1 since r_i²≤h_i−1 (bipartite spectral symmetry and sum of positive eigenvalue squares h_i−1). Let d_i=deg_{H_i}(w_i) and j_i=N_i−d_i. Squared Perron equation gives r_i²≥d_i so j_i≥0, and r_i p_i(w_i)≤d_i p_i(w_i) gives d_i≥3, hence j_i≤N_i−3. N_i≥4. Let α_i=p_i(a_i)>0.

**Path, amplitude, center bounds.** Cai Lemmas6.2–6.4 give
- edge case g>α1 α2; vertex case Rg≥α1²+α2²≥2α1α2;
- p_i(w_i)²≥r_i(r_i−1)/[2(h_i−r_i−1)] (positive denominator);
- α_i≥p_i(w_i)/P_{D_i}(R), where P_0=1,P_1=x,P_j=xP_{j−1}−P_{j−2} are path characteristic polynomials.
For x>2 they are positive, ratios P_d/P_{d−1}≥x/2 increase in x (indeed r_d=x−1/r_{d−1}, beginning at r_1=x, and r_d≥(x+sqrt(x²−4))/2>x/2). The determinant identity P_d²−P_{d−1}P_{d+1}=1 (from recurrence) implies ratios decrease in d, hence P_a P_b≤P_floor((a+b)/2)P_ceil((a+b)/2). Define B_S(x)=P_floor(S/2)(x)P_ceil(S/2)(x). The vertex factor 2/R offsets replacing S−1 by S because B_S/B_{S−1} is one of the path ratios ≥R/2. Therefore in BOTH cases
g ≥ C(β,n)/B_S(R),   C(β,n)=β(β−1)/(n−2β−2).
This follows by AM-GM on the two hub amplitudes and h1+h2≤n. All denominators positive since h_i≥r_i²+1>r_i+1. Also possible to replace C by sqrt(L1 L2) for any certified lower hub mass bounds p_i(w_i)²≥L_i≥0.

**Path budget and Schur mass.** Cai Lemma4.3 for a forest containing a specified nonempty path says squared adjacency norm <Φ(t)=2+sqrt(t²+4) if at most t edges lie outside the path; with no path it is ≤#edges <Φ(t). For a branch H with marked path w→a and integers N,e,j,D,d as above, deleting w leaves a forest with at most t=e+j edges outside the remaining path; if D=0 it has t−1 edges total. Thus ||A_{H−w}||²<Φ(t) and the number of distance-two vertices from w is ≤t+1 (one on path, each other uses an external edge). Cai Lemma4.4 consequently gives, whenever β²>Φ(t),
p(w)²≥1/[2+2(t+1)/(β²−Φ(t))²].
This is a safe uniform lower bound because r≥β.

### 3. New elementary radius and individual attenuation bounds

We use each branch separately. Normalize Perron p(w)=1 and let q=(r−sqrt(r²−4))/2∈(0,1), so r=q+q^{-1}. The marked path w=v0,v1,…,vD=a has m=N+e−1 vertices off it. If D≥1 the d−1 off-path branches incident to w have total vertices d−1+t_side, where t_side counts their vertices beyond their roots. Other off-path subtrees attach to v_i, 1≤i≤D, with total t_path vertices. Thus t_side+t_path=e+j=t. For D=0 all d side branches, and t_side=e+j−1≤t, so all monotone upper inequalities below remain valid with t.

An attached subtree of size b at v_i has root u with r p(u)=p(v_i)+Σ_{child}p(child)≤b, thus contribution p(u)≤b/r. Sum over branches at v_i to get b_i≤t_i/r for total t_i vertices there. Along path x=(p(v1),…,p(vD)) solves (rI−A_{P_D})x=e1+b, because p(w)=1. The path resolvent G satisfies G_{1i}=P_{D−i}(r)/P_D(r)≤q^i, using P_d(r)=q^{−d}(1−q^{2d+2})/(1−q²). Hence x1≤q+q t_path/r. For any side branch rooted at neighbor u of w, r p(u)=1+Σ_{dist2 in that branch}p(v). Each distance-two vertex v has r p(v)≤deg(v); the sum of its degrees over such vertices is at most all side vertices beyond first roots (each child at distance3 is counted once). Thus total rΣ_side p(u)≤d−1+t_side/r. At w, r²≤(d−1)+r q+q t_path+t_side/r=d+q²+q t_path+t_side/r≤d+q²+q t, because q>1/r. In D=0 use r²≤d+t_side/r. In all cases
r²≤N−j+q²+q(e+j).
Let q_β be derived from β instead. Since q≤q_β and β≤r, this implies
q_β^{−2}+2≤N−j+q_β(e+j).   (A)

A second, stronger bound applies if t<q^{-2}−q² = r sqrt(r²−4). For a side branch rooted at u having size 1+b, b≤t<r², let B denote its adjacency. Bipartite spectral symmetry gives ||B||²≤b, and its diagonal resolvent at u is
[(rI−B)^{-1}]_{uu}=r[(r²I−B²)^{-1}]_{uu}≤r/(r²−b).
(The equality follows from absence of odd closed walks.) Its contribution to r p(u), normalized parent 1, exceeds the ordinary single-leaf value 1 by at most b/(r²−b). Sum over side branches: the convex function b→b/(r²−b) vanishes at 0 and is superadditive on nonnegative inputs with total<r², so total extra≤t_side/(r²−t_side). An offshoot subtree of size s≤t contributes at its attachment v_i a diagonal potential a≤r/(r²−s+1)≤s/r, since (s−1)(r²−s)≥0. Thus marked path effective diagonal V≥0 has trace≤t_path/r. With only marked path retained, G=(rI−A_{P_D})^{-1}; its diagonal G_ii = P_{i−1} P_{D−i}/P_D ≤ q(1−q^{2i})/(1−q²) and G_1i≤q^i. For any nonnegative diagonal with trace≤a=t_path/r, the matrix rI−A_path−V is positive definite: it suffices to check extreme points V=a e_i e_i^T and V=0, whose rank-one update is PD since a G_ii≤a q/(1−q²)<1, then convexity of PD. The function e1^T(rI−A_path−V)^{-1}e1 is convex in V on this simplex, because it is sup_x[2x_1−x^T(rI−A_path−V)x]. Its maximum is at an extreme point. Sherman–Morrison bounds this maximum by
G_11 + max_i a G_1i²/(1−a G_ii) ≤ q + a q²/(1−a q) = q/(1−a q).
Indeed aG_ii≤b(1−q^{2i}) with b=a q/(1−q²)<1; q^{2i}/(1−b+b q^{2i}) increases in q^{2i}, so largest at i=1. This bounds x1, the effective path response. At w get
r² ≤ d+q² + [t_path q²/(1−t_path q²/(1+q²))] + t_side/(r²−t_side).
For fixed t=t_path+t_side, both latter summands are convex in t_path (composing the second with t−t_path); their sum maximized at 0 or t. In D=0 the side bound alone suffices. Hence
r² ≤ N−j+q² + max{ t q²/[1−t q²/(1+q²)], t/(r²−t)}.   (B)
All denominators positive under the indicated condition. In the checker we use q_β upper endpoint and β² lower endpoint, so the condition t<q_β^{-2}−q_β² ensures applicability in the actual branch; replacing q by larger and r² by smaller increases RHS.

**Individual edge-center attenuation.** In BOTH center alternatives α_i²≤Rg. In vertex case this already follows from Cai Lemma6.2. In edge case, compress A_T to span of unit Perron vector of H_i (extended by zero) and basis vector e_{a_{3−i}}. The compression is [[r_i, α_i],[α_i,0]], whose top root μ satisfies μ(μ−r_i)=α_i² and μ>r_i. Since μ≤R and r_i≥β, α_i²≤R(R−r_i)≤Rg. This makes even very asymmetric handle lengths expensive.

**Exact broom radius.** If e=j=0, H is a rooted broom: h=N+D and D≥1 (h≥N+1). Its path's D edges and hub's other N−1 edges already account for h−1 edges, so all off-path vertices are directly attached leaves. If D≥2, its scalar Perron equation gives r²=N+P_{D−2}(r)/P_D(r)=N+1/[r_D(r) r_{D−1}(r)], where r_i denote path determinant ratios. This lower bound on radius is evaluated with R upper bounds in the checker. D=1 exact star r²=N. These observations already identify desired patterns: E=0, j1=j2=0 and N1=N2=N imply z=e1=e2=0, two brooms with same degree; joining their handles gives precisely C(N−1,n−2N+2).

## 4. New two-hub Schur bound

Take w1,w2 themselves as the two retained vertices. When S≥1 their physical distance is S+1≥2. Let B be the adjacency matrix of the induced forest deleting both hubs. Its internal w1→w2 path has S vertices. Actual T hub degrees d'_i are d_i or d_i+1 (attachment to center); deleting hubs removes their incident edges, and all beyond internal path are at most n−d'_1−d'_2−S≤E+j1+j2=:t. By Cai Lemma4.3, ||B||²<Φ(t). Suppose β²>Φ(t). For incidence columns b_i of neighbors of w_i in B, the Schur complement of xI−A_T onto these hubs at x≥β is
Q(x)=xI_2−[b_i^T(xI−B)^{-1}b_j]_{ij}.
Its off-diagonal entry is −b(x) with b(x)>0, decreasing in x by the nonnegative walk series. Restricting the walk series to the internal path gives b(R)≥1/P_S(R) (Cramer's rule for a path's endpoint inverse entry; S=1 gives 1/R). By Sylvester inertia, Q(β) is negative semidefinite (one negative and at least one zero), Q(R) positive semidefinite; hence tr(Q(R)−Q(β))≥2b(R)+2b(β)≥4/P_S(R). On the other hand Q'(x)=I_2+[b_i^T(xI−B)^{-2}b_j]_{ij}. Let s_i=||B b_i||²; tree acyclicity implies these count residual distance-two vertices, with one possible internal-path edge per hub. For S≥3, each counted external edge can belong to at most one hub count: an edge between the two hub-neighbor sets would yield a path of length≤3, contradicting hub distance≥4. So s1+s2≤t+2. For S≤2 use safe bound 2(t+1). Also d'_1+d'_2≤N1+N2−j1−j2+2=:d. The b_i are supported in one bipartition class, odd walk terms vanish, and ||B^j b_i||²≤s_i M^{j−1}, M=Φ(t), j≥1. Expanding convergent resolvent derivative yields
b_i^T(xI−B)^{-2}b_i ≤ d'_i/x² + s_i (3x²−M)/[x²(x²−M)²],
using Σ_{j≥1}(2j+1)z^{j−1}=(3−z)/(1−z)². RHS increases in M and decreases in x² (nonnegative term series). Integrate trace at β≤x≤R and combine lower trace difference:
g ≥ 4 / {P_S(R)[2+d/β²+ s(3β²−M)/(β²(β²−M)²)]},   (C)
where s=t+2 for S≥3, s=2t+2 otherwise. This is valid in both center alternatives; no assumption equal branch spectra in edge case or no extra branches in vertex case. For S=0 or β²≤M checker simply does not apply (C).

## 5. Finite interval certificate: exact enclosure and pattern completeness

The separate 339-line dependency-free JavaScript checker uses only IEEE binary64 arithmetic with **directed outward rounding**, and finite integer loops. It makes no comparison based on uncertified numerical eigenvalues. Every ordinary +,−,*,/ result is rounded to the adjacent representable value in the required direction by Float64Array/BigUint64Array shared-bit representation (nextUp, nextDown); these operations give true outward bounds of the exact real operations on the stored dyadic operands, including subnormal underflow. Square-root candidates are certified by checking their upward/lower squared values against integer radicand, adjusting adjacent floats until both exact inequality enclosures hold. All shape counts, integer loop bounds, q interval midpoints and ID arithmetic are exactly representable (<2^53). Positive upper bound +∞, when encountered in a squared denominator, only weakens pruning; α² lower bounds are clamped to nonnegative. NaN throws. The final replay succeeds without errors. V8/Node uses correctly rounded IEEE-754 basic arithmetic; no platform approximate transcendental functions are trusted. In particular sqrt is only a proposal, the final inequality check is outward rounded. There are no random-dependent decisions.

For each n=21..199, construct u as a minimum of certified upper gap bounds from Theorem3.1, using lower products and certified sqrt if the exponent is half-integral. For n<34 additionally construct actual weighted-path double-comet spectral brackets via interval LDL inertia. Compress the k leaves at each endpoint to their normalized uniform vector; discarded vectors all have eigenvalue 0, retained unweighted-path interior with end weights √k, so shifted tridiagonal pivot recurrence d_i=x−w_i²/d_{i−1} uses integer w_i²=k or1. Its two largest eigenvalues are nonnegative for these trees, and brackets start at [0,n]. At a midpoint whose pivot intervals all avoid zero, Sylvester law of inertia gives exact number of eigenvalues>x by counting negative pivots. If uncertain, only retain already proven brackets or narrow by nearby certified evaluations. Difference between upper λ1 and lower λ2 is an upper gap bound; no uncertified eigenvalue estimate enters u.

Parameterize β by q=q_β=(β−sqrt(β²−4))/2. Since β>2, q<1; bipartite positive-eigenvalue square sum gives 2β²≤n−1<200, so β<10 and q>1/β>1/16. Thus [1/16,1] covers all cases. Recursively bisect this dyadic rational interval (up to depth12). For any node q∈[qlo,qhi], β lies between BLO=qhi+1/qhi (lower, strengthened with 2+1/162−u) and BHI=qlo+1/qlo (upper). R≤BHI+u. Therefore N_i∈[floor(BLO²),floor(RHI²)] intersect integers≥4. If this integer range is wide, subdivide; at maximum depth wide range throws, never omits. Enumerate N1≤N2, discard if N1+N2+2>n (h_i≥N_i+1). Enumerate E=0..n−N1−N2, S=n−N1−N2−E. Use bound C(β,n)/B_S(R): if lower numerator >u times upper denominator, this E and all larger E excluded (B_S monotone in S). Ratios r_d=x−1/r_{d−1} are increasing in x and previous ratio, so upper ratios recur using one outward upper operation per subtraction and lower reciprocal; upper P_D obtained by multiplying upper ratios, no cancellation/interpolation assumption.

For each E enumerate integers e1+e2=E, both nonnegative. **Here e_i may be inflated** to absorb any z unselected vertices at vertex-center case: for actual defects e_i^{actual}, choose any nonnegative allocation of z to make their sum E. All bounds involving e_i are relaxed monotone upper budgets, and h_i=N_i+e_i+D_i becomes an upper bound for actual branch order for lower-amplitude estimates. In edge case z=0 so exact. Choose orientation e1≤e2 when N1=N2, then if ties j1≤j2; relabeling branches realizes that order. This cannot exclude a genuine tree. Enumerate every j_i∈[0,N_i−3]. Apply necessary (A) and (B) with qhi, β² lower as described. Use local Schur hub mass L_i when β² lower exceeds upper Φ(e_i+j_i), else L_i=0. Exclude if L1 L2 > (u B_S(R))²; replace sqrt comparison by these nonnegative squared bounds. Apply (C) when valid. All lower/upper variables in each inequality use directed rounding.

Skip only the already-proved desired pattern E=j1=j2=0,N1=N2. For every remaining tuple enumerate χ∈{0,1} with χ≤S, then every D1,D2≥0, D1+D2=S−χ. Require D_i+e_i≥1 (necessary from actual h_i≥N_i+1). For an exact broom (e_i=j_i=0) and D_i≥2 apply its radius lower bound from §3. Combine local hub mass L_i with generic lower mass using h_i upper=N_i+e_i+D_i, divide by upper P_{D_i}(R)^2, giving certified nonnegative alpha_i² lower bounds. Require each α_i²≤R u (individual attenuation), and either α1²+α2²≤R u (vertex) or α1²α2²≤u² (edge). Any surviving tuple (N1,N2,E,e1,j1,j2,χ,D1,D2) is retained; if any survive before depth12, bisect again. At leaf, record all surviving tuples with q interval; merging intervals conservatively takes bounding min/max. Thus no possible tree outside desired pattern is discarded unless its necessary bounds prove contradiction. The replay finds no residual tuples for n31..199. This is the exact finite inequality certificate, not a sampling grid.

## 6. Exact residual tree generation and spectral tests

Only n21..30 have non-desired tuples after §5, and aggregate to just 100 individual component parameter tuples (N,e_actual,j,D) after allowing all actual e_i≤inflated e_i for χ=1 or exact e_i for χ=0. Each has e_actual+j≤5. We enumerate all rooted, marked-path tree forms for such parameters, completely by recursive multisets (not a catalog or numerical guess).

Root at hub w=v0; distinguished path vertices 0..D with successive parent i−1; marked attachment a=v_D. Every remaining component attaches to exactly one path vertex and is a rooted tree. The hub degree d=N−j fixes number c=d−1 of off-path children when D≥1 (or c=d if D=0). There are m=N+e−1 off-path vertices total. Their excess over c is t=m−c=e+j (or e+j−1 if D=0). Partition t between hub forest excess t_h and total size of offshoots along v1..vD. Hub forest is any multiset of nontrivial rooted trees with total Σ(size−1)=t_h and number≤c, supplemented with single-vertex leaves to reach exactly c children. Along each path site choose any rooted-tree forest of its assigned size. Enumerate all assignments of remaining nonnegative sizes across the D sites. Rooted trees of size s are canonically multisets of rooted trees of total size s−1; the simple recursive integer generation lists every shape, duplicates unnecessary. Size tables through 7 suffice because t≤5, so any attached branch has size≤6 and any center-extra forest total≤E (assert checked if exceeds table). Construct actual parent array with ascending parents and root -1; exact expected size N+e+D asserted for each shape. This includes every possible actual selected H with such parameters. No filter assumes w is the unique maximum. We later reject only if w cannot be a maximum.

For each branch, q interval bound aggregated over all tuples yields coarse but certified feasible radius interval [qhi+1/qhi, qlo+1/qlo+max_u]. A parent-array tree's shifted adjacency matrix xI−A eliminates children first; each scalar pivot starts x and subtracts reciprocals of already eliminated children. At nonzero pivots Sylvester law of inertia applies; if a pivot interval contains zero, result is unknown, not a rejection. If the lower radius threshold is certified positive definite, actual radius below threshold impossible; if upper threshold has any negative eigenvalue, actual radius above threshold impossible. For surviving shapes, ordinary floating bisection estimates r only to propose a narrow dyadic bracket; exact directed interval LDL at both ends must prove at least one negative pivot at lower and zero at upper. Otherwise enlarge epsilon and retry; if no proof, throw. This verifies r in [rlo,rhi] independently of numerical seed. Test N=floor(r²) by safe interval overlap.

At the true r each proper rooted subtree has strictly smaller radius by strict Perron monotonicity, so all its cavity pivots positive. For children-first pivots d_v=r−Σ_{child}1/d_child, exact Perron coordinate ratio p(v)/p(parent)=1/d_v by elimination. Construct lower/upper bounds of all pivots and hence all positive coordinates relative to p(w)=1, using radius endpoints and opposite rounding for reciprocals; pivots are increasing in r above poles. If any uncertain lower pivot nonpositive, use α² lower0 and no max rejection. Otherwise if some certified lower coordinate>1, w not a maximum and discard. Bound α² at marked root below by (lower marked coordinate)^2 / (upper total norm²). This is valid for arbitrary shapes and all endpoint placements.

For each surviving parameter tuple and each possible actual e1,e2 matching inflated budget (χ=0 equality, χ=1 z=E−actual_e1−actual_e2), pair actual generated H1,H2 with corresponding marked D,N,j. Their radii must intersect [βlo,Rhi]. In χ=1 they equal, so their verified radius intervals must meet. In χ=0 |r1−r2|≤u, so intervals separated by >u rejected. R≤min(r1+u,r2+u,Rhi), giving further individual attenuation α²≤R u, plus vertex sum or edge product bounds. These compare certified α² lower estimates. No approximate equality is ever used to discard pair.

For each remaining pair, construct T literally by joining the two marked attachment vertices via an edge if χ=0; if χ=1 add center vertex adjacent to both roots and enumerate every rooted forest with total z unselected vertices attached there. The parent-array recoding uses ordinary BFS and asserts connectedness and exact n. This recovers EVERY tree with a surviving parameter tuple and branch pair. There are only eight residual joins, all edge-center; some duplicates corresponding to exchanging branches. Finally certify lower λ1 and upper λ2 of each joined actual adjacency via the same directed interval inertia. A numerical seed only proposes endpoints; each is independently checked to have, respectively, at least k and fewer than k negative pivots for the bracket of λ_k, k=1,2. If unknown expand or throw. Every residual final tree has certified lower gap >u, strict contradiction to minimizer.

## 7. Replay receipt and conclusion

Executed the frozen standalone algorithm via V8 hosted JS. It terminated in about 9 seconds, without heavy enumeration. Exact counts (independent of ordinary numerical root proposals, as all actual pruning certified):

{
  "intervals": 31579,
  "residual": [
    {
      "n": 21,
      "visited": 2695,
      "cases": 160
    },
    {
      "n": 22,
      "visited": 2033,
      "cases": 109
    },
    {
      "n": 23,
      "visited": 1559,
      "cases": 84
    },
    {
      "n": 24,
      "visited": 1263,
      "cases": 57
    },
    {
      "n": 25,
      "visited": 1045,
      "cases": 50
    },
    {
      "n": 26,
      "visited": 877,
      "cases": 24
    },
    {
      "n": 27,
      "visited": 727,
      "cases": 23
    },
    {
      "n": 28,
      "visited": 347,
      "cases": 11
    },
    {
      "n": 29,
      "visited": 213,
      "cases": 4
    },
    {
      "n": 30,
      "visited": 83,
      "cases": 1
    }
  ],
  "params": 100,
  "branchStats": {
    "shapes": 9727,
    "pre": 1279,
    "post": 503,
    "max": 44
  },
  "pairStats": {
    "potential": 29058,
    "rad": 195,
    "alpha": 8,
    "rooted": 0
  },
  "final": [
    {
      "n": 21,
      "glo": 0.0030913034813826452,
      "u": 0.001373336738455855,
      "ratio": 2.250943555808773,
      "pass": true,
      "pa": [
        -1,
        0,
        0,
        0,
        0,
        0,
        1,
        5,
        6,
        8,
        9,
        10,
        11,
        12,
        13,
        14,
        15,
        15,
        15,
        15,
        19
      ]
    },
    {
      "n": 21,
      "glo": 0.0030913034813826452,
      "u": 0.001373336738455855,
      "ratio": 2.250943555808773,
      "pass": true,
      "pa": [
        -1,
        0,
        0,
        0,
        0,
        0,
        1,
        5,
        6,
        8,
        9,
        10,
        11,
        12,
        13,
        14,
        15,
        15,
        15,
        15,
        19
      ]
    },
    {
      "n": 21,
      "glo": 0.003919290578507705,
      "u": 0.001373336738455855,
      "ratio": 2.853845287001101,
      "pass": true,
      "pa": [
        -1,
        0,
        0,
        0,
        0,
        0,
        1,
        6,
        7,
        8,
        9,
        10,
        10,
        11,
        13,
        14,
        15,
        16,
        16,
        16,
        16
      ]
    },
    {
      "n": 22,
      "glo": 0.001722269498485751,
      "u": 0.0006866523895769917,
      "ratio": 2.508211614244502,
      "pass": true,
      "pa": [
        -1,
        0,
        0,
        0,
        0,
        0,
        1,
        5,
        6,
        8,
        9,
        10,
        11,
        12,
        13,
        14,
        15,
        16,
        16,
        16,
        16,
        20
      ]
    },
    {
      "n": 22,
      "glo": 0.0022297223219132074,
      "u": 0.0006866523895769917,
      "ratio": 3.2472359461048628,
      "pass": true,
      "pa": [
        -1,
        0,
        0,
        0,
        0,
        0,
        1,
        6,
        7,
        8,
        9,
        10,
        10,
        11,
        13,
        14,
        15,
        16,
        17,
        17,
        17,
        17
      ]
    },
    {
      "n": 22,
      "glo": 0.0024781822390300685,
      "u": 0.0006866523895769917,
      "ratio": 3.609078300239716,
      "pass": true,
      "pa": [
        -1,
        0,
        0,
        0,
        0,
        0,
        1,
        6,
        7,
        8,
        9,
        10,
        11,
        11,
        12,
        14,
        15,
        16,
        17,
        17,
        17,
        17
      ]
    },
    {
      "n": 23,
      "glo": 0.0009596249689911572,
      "u": 0.0003433237734848938,
      "ratio": 2.795102008959425,
      "pass": true,
      "pa": [
        -1,
        0,
        0,
        0,
        0,
        0,
        1,
        5,
        6,
        8,
        9,
        10,
        11,
        12,
        13,
        14,
        15,
        16,
        17,
        17,
        17,
        17,
        21
      ]
    },
    {
      "n": 23,
      "glo": 0.0009596249689911572,
      "u": 0.0003433237734848938,
      "ratio": 2.795102008959425,
      "pass": true,
      "pa": [
        -1,
        0,
        0,
        0,
        0,
        0,
        1,
        5,
        6,
        8,
        9,
        10,
        11,
        12,
        13,
        14,
        15,
        16,
        17,
        17,
        17,
        17,
        21
      ]
    }
  ]
}

In particular 31,579 dyadic interval nodes, no residual tuple outside n21..30; 100 component parameter tuples, 9,727 rooted marked-path forms, 1,279 survive coarse radius test, 503 survive all branch tests, max 44 per tuple. 29,058 potential pairs examined, 195 radius-compatible, 8 survive all α tests, all 8 final actual joined graphs strictly excluded. The reported decimal endpoints are actual binary64 outward-verified dyadic numbers; displayed ratios are descriptive only and not used for exclusion. The complete checker computes comparisons itself, not trusting these summary counts. It never decides via sampled real parameter values or approximate numerical spectrum.

Thus every minimizing tree for **every** order 21 through 199 lies in desired pattern and is a balanced double comet. Combined with the original paper's complete verification through 20 and Cai–Chen–Zhang Theorem1.2 for n≥200, the entire longstanding original Conjecture2.1 is resolved affirmatively (every minimizing tree of each order is a double comet). Exact k uniqueness is a separate original question and not asserted.

Native Lean verification is pending. Two independent adversarial mathematical and certificate audits passed, with exact independently reproduced counts.

## Independent exact verification of double-comet conjecture for orders 2 through 20

Companion to the main proof above. Removes reliance on the original 2018 reported computer verification n≤20, while still crediting it. Main n21..199 certificate unchanged. The combined result still depends on Cai–Chen–Zhang arXiv:2610.02913v1 Theorem1.2 for n≥200 (unrefereed preprint as of Dec9, 2026), plus their general lemmas used in main and n19/20. No claim of independent re-proving the large-order theorem. No uniqueness of k claim. Exact standalone source [small-orders-certificate.js](small-orders-certificate.js), same shared interval helper as main certificate; hosted V8 runs of separate stages ~5.8s and ~3.8s.

## Orders 19,20, no new inequalities
The main branch interval/shape algorithm applies verbatim once β>2. Cai Lemma5.1 gives R>2+1/162 for trees with R>2, and for n≥10 its proof characterizes R≤2 trees as paths, singly forked Y(1,1,n−3), and double-fork C(2,n−4), with respective gap lower bounds 12/(n+1)²,8/(n−1)²,4/(n−3)². For n19 and20 the actual comparator from main verified weighted-chain inertia gives upper gap u19≤0.004226014595935635 and u20≤0.002439151377743976, both less than each of the three lower bounds and 1/162. The checker explicitly verifies these comparisons outward-rounded. Thus a minimizer has R>2+1/162, β≥R−u>2. Everything in main §§2–6 now applies at these orders (all other inequalities required only β>2, n≤199).

The identical algorithm with loop n19..20: interval nodes6852 (n19 3649,163 parameter patterns; n20 3203,177 patterns). 68 actual branch parameter tuples; 5137 canonical rooted marked-path shapes,1013 pass coarse radius,415 pass full branch filters, max45/tuple. 13602 potential pairs,267 radius-compatible,14 alpha-compatible joins, all strictly excluded by exact final inertia. Min descriptive gap-bound ratio >2.27. No arbitrary tree enumeration at n19/20.

## Orders 2..18 via exact centroid generation and integer inertia
A tree on n vertices has a centroid (vertex after whose deletion each component has ≤n/2 vertices): walking into any larger component strictly decreases its size, so terminates. If all component sizes<n/2, centroid unique, because any other vertex inside a component of size s<n/2 has upon removal a component containing the centroid of size≥n−s>n/2. Otherwise some edge splits tree into halves of size n/2, its endpoints are exactly the two centroids (same reasoning for all other vertices). Therefore every unrooted tree arises in exactly one of:
(1) a unique central vertex with a multiset of rooted trees of total size n−1, each size≤floor((n−1)/2);
(2) even n, an unordered pair of rooted trees each size n/2, joined at roots.
Canonical rooted trees of size s are precisely a root plus a multiset of rooted tree shapes totaling s−1. The checker generates rooted shapes only through size9 (enough for every n≤18), with nondecreasing type-ID positions avoiding duplicates and types sorted by size. For (2), use root of first half as actual root and append second half as one other child; child order no effect. For each generated tree, actual parent array constructed, vertex count checked. This is exhaustive combinatorial generation, not trusting an external enumeration or sampling.

A tree is a balanced double comet if it is a path (all degrees≤2), or exactly two hubs degree≥3 of equal degree, every leaf adjacent to a hub. Indeed all other vertices degree1/2, so outside hub-hub path each attachment is a path ending at a leaf; if every leaf directly adjacent to hub, all attachments length1. The converse trivial. The checker skips only these known desired types. For each n, comparator upper u=min among actual balanced double-comet graphs' upper gaps (use all k≥0 with 2k+2≤n); each is constructed as actual path plus k leaves each end, and main's verified directed interval LDL lower λ2 and upper λ1 gives rigorous u. No reliance on 2018 tabulated best k.

For every other tree, prove gap>u with exact BigInt inertia at two dyadic thresholds. For rational λ=a/B, consider integer symmetric matrix aI−B A. On rooted subtree t write integer P_t=det(aI−B A_t); Q_t=product of P_c over its root children c (empty1). The Schur recurrence
P_t = a Q_t − B² Σ_c Q_c (Q_t/P_c)
follows by elimination or determinant expansion. If any denominator P_c=0 or pivot P_t=0, test returns unknown and does not exclude. Otherwise every division Q_t/P_c exact integer; root scalar Schur pivot P_t/Q_t has exact sign, so inertia additivity gives number of negative eigenvalues equal to sum over children plus indicator of opposite P_t,Q_t signs. For centroid forest representing a tree, recursively cache these values for all used rooted types at (B,a); whole centroid treated as an additional root. This proves exact count ν(a/B)=# adjacency eigenvalues strictly above λ independently of numerical approximation. For B=256 and U=ceil(outwardUpper(uB)), U/B≥u. A quick numerical estimate of λ1 merely proposes integer a (floor near λ1 B); try five nearby integers a,a−1,..,a−4. A successful test requires exact ν(a/B)≥1 and ν((a−U)/B)=1, hence λ1>a/B and λ2≤(a−U)/B, so gap>U/B≥u. Every candidate excluded only on these exact conditions. In case coarse grid fails implementation tries B4096, then exact directed interval λ1 lower and λ2 upper; in actual replay these fallbacks never used. All integer arithmetic for inertia is BigInt (no float tolerance). Numerical estimate need not be correct; it cannot cause false rejection.

Exact replay 2..18:
n: total trees / skipped desired / exact B256 exclusions / chosen comparator k
2:1/1/0/0; 3:1/1/0/0; 4:2/1/1/0; 5:3/1/2/0; 6:6/2/4/0; 7:11/2/9/0; 8:23/3/20/0; 9:47/3/44/2; 10:106/4/102/2; 11:235/4/231/2; 12:551/5/546/3; 13:1301/5/1296/3; 14:3159/6/3153/3; 15:7741/6/7735/3; 16:19320/7/19313/4; 17:48629/7/48622/4; 18:123867/8/123859/4.
Total205003 actual unrooted shapes, all noncomets excluded on first exact integer grid, no fallback. Independent known total counts checked as additional sanity, not used as proof of generation completeness. Cached rooted determinant entries for largest n18 only64266; no huge memory use. Whole certificate thus removes original small-order numerical assertion as proof dependency. n≤20 original paper still credited for discovery and prior reported verification.

## Result
Every minimizer in orders2..20 independently certified balanced double comet; combine main proof new certificate 21..199 and Cai et al unrefereed n≥200 theorem to resolve every order. No claim complete Lean kernel proof or large-order independent reproving.

Two independent adversarial mathematical and certificate audits, including cold replays, passed on 9 December 2026. The original small-order computer report remains credited as prior work; the large-order preprint dependency is explicitly retained.
