# Constructive angular factorization of the Atiyah–Sutcliffe determinant, and the exact four-point formula

**Jaime Nistal · Conjecture Lab · AI-assisted research with OpenAI Codex**  
**Released 9 December 2026.** Mathematical proof independently audited twice; novelty is provisional, not externally peer reviewed. Native Lean verification is pending.

## Exact original scope and prior
Joseph Malkoun, “The Atiyah-Sutcliffe Determinant”, arXiv:1903.05957v1 (2019), https://arxiv.org/pdf/1903.05957, §3 Conjecture 3.1 pp.4: the normalized determinant D can be expressed by rational linear combinations of products of two types of factors, the dot products (v_ab,v_cd) and oriented determinants det(v_ab,v_cd,v_ef), where v_ab=(x_b−x_a)/||x_b−x_a||. D is explicitly complex-valued in §1; Conjecture 3.2 separates Re D and Im D. Therefore the meaningful intended 3.1 is that BOTH real and imaginary parts have rational expansions, equivalently D has coefficients in Q(i). The literal all-real-coefficients assertion has a known exact refutation: @MattGaiser LTS PR #168672, merged December 4, 2026, https://github.com/lefttosolve2/open-math-agents/pull/168672, using Euler brick (44,117,240) and Im D=9/217160. Its PR explicitly disclaims solving the intended complex expansion. Nonreal four-point D already known (M. N. Bou Khuzam and M. J. Johnson, SIGMA 10 (2014), 070, DOI 10.3842/SIGMA.2014.070). We do not claim novelty for this refutation. The present theorem is the intended, stronger constructive all-n angular expansion, and a correction/completion of the four-point formula 3.2, not the usual AS linear independence/modulus conjectures.

Important direct related prior: Malkoun's own MathOverflow question, April 8, 2021, https://mathoverflow.net/questions/389680/formulas-involving-traces-of-products-of-singular-hermitian-positive-semidefinit, gives an n=3 determinant sum of projector-like trace products and explains he derived it from Weyl spinors. His September 2026 final v3 “Finite graphs and configurations of points”, arXiv:2508.13472, https://arxiv.org/pdf/2508.13472, §2, defines general graph amplitudes by Pauli spinors and symmetry/skew-contractions, recovering complete-graph determinant up to its constant; no statement of the angular factorization or explicit corrected n=4 angular formula appears (PDF searched angular/projector, read §2). Credit both: our proof uses his 2019 §2 general symmetrized bracket formula, reproved below, and shares the projector/tensor theme. The new contribution is uniform alternating-cycle decomposition with a finite rational angular contraction algorithm and corrected n=4 expression. Searches exact title/Conj3.1, angular factors+Pauli/projector/traces, Malkoun recent works, Conjectures.io/Palomar/Delphi/Trureturing etc. did not locate a prior full intended theorem. MathDB independently lists the conjecture without a resolution. Registry search coverage not exhaustive; priority provisional. No novelty claim before audits.

## Theorem 1 (intended 3.1, constructive strengthening)
For every n≥2, D has a polynomial expansion in the dot and scalar triple products of the oriented edge directions, with coefficients in Q(i). Each monomial uses any unordered edge at most once across all its factors (total direction degree ≤ C(n,2)); coefficients of Re and Im are rational. Indeed this holds for all independent unit vectors v_ab with v_ba=−v_ab, whether or not realized by a geometric configuration. We give an exact algorithm from n alone. This also gives the analogous angular expansion for Malkoun's 2026 G-amplitudes, with edge count replacing C(n,2), by the same proof and his §2 contraction formula.

### 1. Bracket normalization and symmetrization, explicitly checked
Let H={(a,b):a≠b}, N=C(n,2), and α(a,b)=(b,a). Choose arbitrary unit spinors U_h=(u_h,w_h)ᵀ∈C² lifting t_h=s(v_h)=w_h/u_h under the paper's north-pole stereographic convention. For a<b choose U_ab arbitrarily on its circle; impose U_ba=J U_ab with J(u,w)=(-bar w,bar u). Because opposite unit directions are orthogonal projective spinors, this is an allowed lift. Here J²=−I, [U,V]=det(U,V), and [U,J U]=||U||²=1. Write ε_α(h)=+1 if h=(a,b), a<b, otherwise −1. Then U_{αh}=ε_α(h) J U_h.

For homogeneous lifts, polynomial column a has homogeneous-root factors q_a(t)=∏_{b≠a}(u_ab t−w_ab), descending degree rows, allowing u_ab=0. The denominator of Malkoun's D from the paper's difference t_ab−t_ba is ∏_{a<b}(w_ab u_ba−w_ba u_ab)=(−1)^N∏[U_ab,U_ba]=(−1)^N in these lifts. This normalization is phase-independent because numerator and denominator are homogeneous degree 1 in each oriented spinor; it remains valid at ∞.

Let G=∏_a Sym({(a,b):b≠a}), fixing sources. Put c_n=∏_{k=1}^{n−1}(k!)². The exact paper §2 formula is

D = c_n^{-1} ∑_{σ∈G} ∏_{a<b}[U_{σ(a,b)},U_{σ(b,a)}].   (1)

Here we have used the unit lifts with canonical brackets 1. A direct verification also avoids needing any unexplained representation normalization. Both det A of q_a coefficients and the sum of bracket products are multilinear in every oriented spinor and symmetric within each source. By the ordinary polarization identity in characteristic zero, equality of these two polynomials up to the desired factor is checked after specializing all spinors with source a to the same spinor V_a=(u_a,w_a). Under this specialization, all summands equal ∏_{a<b}[V_a,V_b] and the number is |G|=((n−1)!)^n. On the other side, q_a=(u_a t−w_a)^{n−1}; the Vandermonde determinant of descending rows has value (−1)^N (∏_{k=0}^{n−1} binom(n−1,k)) ∏[V_a,V_b]. Verify from generic u_a≠0 by factoring u_a^{n−1}, then polynomial identity extends to zeros. The binomial product is |G|/c_n. Hence det A=(−1)^N c_n^{-1} ∑ bracket products for arbitrary lifts; divide by (−1)^N. This proves (1) including every sign and n2/infinite cases.

### 2. Alternating cycles reduce every summand to projector traces
For σ put β=σ α σ^{-1}, a second perfect matching of H. Orient β pairs in the original summand from σ(a,b) to σ(b,a) for a<b. Let ε_β(h)=+1 if h is the first endpoint in this orientation and −1 otherwise. The union of matching α (physical antipodes) and β (permuted bracket matching) decomposes into alternating cycles of even length, counting common matching edges as a two-edge cycle. On each cycle choose one alternating half of its vertices x_1,…,x_ell cyclically so β(x_j)=α(x_{j+1}) (indices modulo ell), i.e. x_{j+1}=αβ x_j. Each α-pair and β-pair occurs exactly once in this component. This holds also ell=1.

The β-oriented bracket product on this cycle is
∏_j ε_β(x_j)[U_{x_j},U_{β(x_j)}]
= (∏_j ε_β(x_j) ε_α(x_{j+1})) ∏_j U_{x_{j+1}}* U_{x_j},
because [Z,J W]=W*Z for the standard Hermitian pairing.

Set P_h=U_h U_h*, rank-one Hermitian projector. The product of inner products is tr(P_{x_ell} … P_{x_1}), exactly, as follows by multiplying the outer products and taking trace. Thus every term of (1) is a PRODUCT over cycles of signed traces, one P from each unordered edge. There is no conjugate normalization or residual spinor phase.

In north-pole stereographic conventions, for v=(x,y,z),
P_v=(1/2)[[1−z,x−iy],[x+iy,1+z]]=(I+S(Rv))/2,
with R=diag(1,1,−1), S(w)=w_1σ_1+w_2σ_2+w_3σ_3 and the usual Pauli matrices σ_1=[[0,1],[1,0]], σ_2=[[0,−i],[i,0]], σ_3=diag(1,−1). Check at finite t=w/u by absolute values and off-diagonal u bar w, then extend to poles. R reflects orientation. Because each P is Hermitian, reversed trace is conjugate of forward trace. The next calculation shows reflection and conjugation cancel in the angular formula (one sign change for every triple).

### 3. Explicit Pauli trace contraction
For any vector list W=(w_1,…,w_k) put T(W)=tr(S(w_1)…S(w_k))/2. T(empty)=1 and T(length 1)=0. Direct multiplication of Pauli matrices gives S(a)S(b)=(a·b)I+i S(a×b), and S(a)S(b)+S(b)S(a)=2(a·b)I. For even k≥2, move S(w_1) to the end via anticommutators, then cyclicity of trace; the moved final term has sign (−1)^{k−1}=−1, so
T(W)=∑_{j=2}^k (−1)^j (w_1·w_j) T(w_2,…,omit w_j,…,w_k). (2)
For odd k≥3 multiply the first two factors and apply the even rule to the cross vector followed by w_3,…,w_k:
T(W)=(w_1·w_2) T(w_3,…,w_k) + i ∑_{j=3}^k (−1)^{j−1} det(w_1,w_2,w_j) T(w_3,…,omit w_j,…,w_k). (3)
All original vectors are distinct formal slots and appear ≤1 in each term. By induction, even T involves only products of pair dot factors and integer coefficients; odd T is i times products of one triple and pair factors with integer coefficients. Thus all directions in a T term appear exactly once, unless the term vanishes. Formula (3) is a direct contraction, not a claim of positivity.

Expanding a projector trace of ell members gives
tr(P_{x_ell}…P_{x_1})=2^{1−ell} ∑_{L subsequence of (x_1,…,x_ell)} T(v_L). (4)
Indeed direct expansion in the reversed list of Rv gives the conjugate of T(Rv_L) in the displayed forward order. For even L, R preserves dots and T is real; for odd L, R reverses the sole oriented triple sign, and conjugation also changes sign, proving (4). Empty subsequence contributes 1 to the sum. This handles ell=1 giving simply 1 (T(single)=0).

Substitute (4), (2), (3) in the signed cycle decomposition and (1). The coefficients are explicit rationals times powers of i; every factor is one of the two allowed types, and because cycles partition physical unordered edges, no unordered edge repeats. Real and imaginary rational expansions are obtained by collecting parity of powers of i. This proves the exact intended all-n theorem, constructive and multiaffine in the vector components of each unordered edge (not globally homogeneous).

In Malkoun 2026 graph amplitudes, H comprises only oriented edges of G and G's source-fixing permutations replace the complete graph group; §2 equations (8),(9),(13) give the same symmetrized bracket sum divided by physical brackets with no c_n normalization. Choose unit spinors over the convention v·σ as in that paper rather than north-pole stereographic, so in (4) use conjugate of forward T(v_L) (not reflection cancel). The same rational angular conclusion follows regardless of sign convention. The original present target is 2019.

## Theorem 2: the complete four-point angular expressions
Set Av(F)=1/24 ∑_{π∈S4} F(v_{π(a)π(b)}). On every four-point configuration in R³, with no genericity restriction,
Re D = 3/8 + (3/2) Av(v12·v13)
 + (3/2) Av[(v12·v13)(v14·v24)]
 + (3/8) Av[(v12·v34)(v13·v24)]
 + (1/2) Av[(v12·v14)(v13·v23)(v24·v34)].  (5)
Im D = −(3/4) Av[det(v12,v13,v24)]
 −(3/4) Av[det(v12,v14,v23)(v24·v34)].  (6)
The visible real coefficients in Conjecture 3.2 are right and in fact the visible terms suffice; the source literally contains an ellipsis instead of a specified extra real expression. Its full printed imaginary formula uses −1/32 on both terms and explicitly calls Av averaging. Under that convention it is false: the true coefficients are 24 times the printed ones. Equivalently the printed −1/32 works on the unnormalized sum over S4, not the normalized average that the real formula requires. This is not the known all-real 3.1 formalization counterexample, but the corrected concrete proposed four-point expression. No claim is made that the source ellipsis uniquely specifies extra terms.

### 4. A small exact coefficient tally, derived from the general proof
For transparency we give the finite integer table and its full reconstruction rule. It enumerates only 6^4=1296 permutations and at most 2^6 subsets each; no numerical fitting. An independent runnable integer-only checker accompanies this paper. This finite tally is needed only for the auxiliary n=4 explicit coefficients, never for the all-n theorem.

Use six edge labels e1=12, e2=13, e3=14, e4=23, e5=24, e6=34, each in increasing orientation. A two-digit key ij denotes v_ei·v_ej; a three-digit key ijk denotes det(v_ei,v_ej,v_ek). Digits increasing within factors are canonical after extracting sign; sort factors lexicographically and join by dots. A coefficient of a monomial with one triple is imaginary (i suppressed), others real. Two triples can occur only in degree6, and replace i² det(a,b,c)det(d,e,f) by −det[(u·v)_{u∈(a,b,c),v∈(d,e,f)}], expanding its 3! determinant terms. This is the usual cross Gram determinant identity, true even degenerate.

All coefficients in the table have common denominator 2^6 c_4=64·144=9216. For each σ compute its β matching, cycles, and sign from section 2, then multiply for each cycle its subsequence Pauli expansions using (2),(3). Multiply by 2 for each cycle to account for 2^{#cycles} in the common denominator. For each monomial take its S4 average: apply all 24 vertex relabelings, reorient physical directions to increasing vertices extracting − for each reversed edge, normalize increasing digits of each triple with sign from sorting, and choose the lexicographically least monomial key. If that key occurs with both signs under relabeling then its Av is zero. Otherwise the original Av equals its sign times the canonical representative's Av. Sum integer contributions by cycle length partition. D itself is S4-invariant even for independently assigned opposite direction vectors: permuting vertex labels permutes polynomial columns and denominator edge factors with the same sign. Thus the averaging of the polynomial leaves D unchanged.

The table columns are (in order) constant, 12, 12.35, 16.25, 12.35.46, 124, 125, 12.345, 12.456, 125.34, 12.56. The leading two columns specify cycle size partition and number of σ. Integer table:

partition | count | 1 | 12 | 12.35 | 16.25 | 12.35.46 | 124 | 125 | 12.345 | 12.456 | 125.34 | 12.56
6 | 440 | 144 | 1728 | 4800 | 1488 | −3008 | −1152 | −2016 | −1504 | −1312 | −2048 | −576
1,5 | 288 | 384 | 3072 | 4224 | 768 | 0 | −1536 | −2016 | −352 | −544 | −704 | −192
2,4 | 144 | 192 | 1152 | 1344 | 480 | −576 | −384 | −864 | −576 | −384 | −480 | 96
3,3 | 92 | 112 | 576 | 576 | 240 | −960 | −128 | −192 | −384 | −384 | −384 | 192
1,1,4 | 108 | 480 | 2304 | 1152 | 96 | 0 | −768 | −1152 | 0 | 0 | 0 | 0
1,2,3 | 132 | 672 | 2304 | 1152 | 288 | 0 | −384 | −480 | −192 | −384 | −288 | 384
2,2,2 | 10 | 48 | 192 | 192 | 48 | −64 | 0 | 0 | 0 | 0 | 0 | 0
1,1,1,3 | 36 | 448 | 1152 | 0 | 0 | 0 | −256 | −192 | 0 | 0 | 0 | 0
1,1,2,2 | 33 | 528 | 960 | 384 | 48 | 0 | 0 | 0 | 0 | 0 | 0 | 96
1,1,1,1,2 | 12 | 384 | 384 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0
1,1,1,1,1,1 | 1 | 64 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0
SUM |1296|3456|13824|13824|3456|−4608|−4608|−6912|−3008|−3008|−3904|0

No other canonical keys have nonzero coefficient. For reproducibility, the companion exact algorithm enumerates permutations lexicographically, determines each β via σ, starts each new cycle at the least unused half-edge, and uses (2),(3) literally. All integer products and sums are safely below the JavaScript exact integer limit by crude bounds: each bracket trace expansion on ≤6 slots has ≤64*15 terms, each unit sign ±1; across ≤6 disjoint cycles total subset count 64 and total contraction count per subset ≤15 for even degree6, or <30 for odd degree≤5, triple-pair elimination contributes ≤6, hence <2^6*64*30*6*1296<10^10. No approximate arithmetic anywhere.

Divide sum by 9216. Re D is 3/8+3/2 Av12+3/2 Av12.35+3/8 Av16.25−1/2 Av12.35.46. The last key equals minus Av13.24.56, by swapping vertices 3 and 4 (mapping π=(1,2,4,3) on input labels). Thus (5). 
Im D is −1/2 Av124−3/4 Av125−47/144 Av12.345−47/144 Av12.456−61/144 Av125.34. Here Av124=Av456=0 geometrically because the three vectors are triangle edge directions. (Av12.456=0 termwise likewise.)
Put A=Av125, B=Av12.345, E=Av125.34. We have B=Av134.56 by swapping vertices 1 and 4, and E=B for any actual tetrahedron as follows. Use 3D alternating linear dependence
det(a,b,c)(d·e) − det(d,b,c)(a·e) − det(a,d,c)(b·e) − det(a,b,d)(c·e)=0.
Take (a,b,c,d,e)=(v12,v13,v14,v23,v24)=(v_e1,v_e2,v_e3,v_e4,v_e5). Average over S4. The first term Av123.45 vanishes by swapping vertices 3 and 4, which reverses its triple but exchanges the two dot slots. The second term is −Av15.234=−B by π=(2,1,4,3). The third is +Av134.25=+E (the originally displayed det(a,d,c) changes sign on sorting) by π=(1,2,4,3). The fourth is zero because det(v12,v13,v23)=0. Thus E=B. Combining −47/144−61/144=−3/4 gives (6). All identities remain true for coplanar and degenerate tetrahedra of distinct points.

### 5. Exact printed imaginary-formula counterexample and priority
Take Euler brick coordinate tetrahedron X=(0,0,0),(44,0,0),(0,117,0),(0,0,240). Six edge lengths (in above order)=(44,117,240,125,244,267), all exact. Direct rational averaging of the two terms in (6) gives A=−3/54290, B=0 (24 relabelings; each may be checked by substituting v_ab=(x_b−x_a)/r_ab). Hence Im D=9/217160 while the formula in 2019 Conjecture 3.2 with normalized Av gives 3/1737280, exactly 1/24 the true value. Prior LTS all-real refutation independently computed the same determinant itself, but it did not compare these angular coefficients or prove the corrected all-n theorem. Credit that certificate for using this convenient brick. The new exact n4 statement is (5)-(6), not novelty from the mere existence of nonreal values.

## Companion exact integer checker
The companion [integer angular tally](fourpoint-checker.js). It is the entire exact arithmetic implementation of the stated finite recursion and coefficient tally, plus explicit orbit relation and rational brick checks. Execution in the lightweight V8 context verified all tables; no Lean compile. All-n proof is analytic; this auxiliary tally is reproducible exact finite arithmetic.

End.
