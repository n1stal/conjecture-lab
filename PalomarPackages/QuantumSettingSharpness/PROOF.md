# Quantum sharpness of the exact bipartite setting cutoff
Mathematical proof candidate, 3 December 2026. Private pending independent audit and end-to-end Lean. No external publication or outreach.

## Precise source question and theorem
Emmanuel Zambrini Cruzeiro and Nicolas Gisin, *How many settings can a tight Bell inequality require?*, arXiv:2611.37893v1, submitted 27 November 2026, Theorem 1 and the paragraph immediately following it (https://arxiv.org/html/2611.37893v1#S2). For X,A,B≥2 their proved cutoff is
 K=A^X−X(A−1).
They establish a nonlocal **nonsignalling** behavior with K Bob settings that becomes local after any one is removed. They expressly leave the corresponding quantum existence question for every X,A,B open. Their facet constructions are in Sections 6–9, Eqs. (65)–(69), (83)–(89), and Section 9's outcome grouping. A source/priority search on 3 Dec found the v1 original and no subsequent proof of this exact quantum sharpness question; no broader historical priority claim is made.

**Theorem.** For every finite X,A,B≥2, there exists a genuine finite-dimensional tensor-product quantum behavior with X Alice settings, A Alice outcomes, K=A^X−X(A−1) Bob settings and B Bob outcomes, which is nonlocal but whose restriction to any strict subset of the Bob settings is local. Real projective measurements with unused zero effects suffice. One can take a finite classical mixture of deterministic local words and a single two-qubit maximally entangled strategy; equivalently the whole behavior has an actual finite-dimensional pure flagged state and block-diagonal projective measurements.

This is the full quantum sharpness clause left open in the cited source, not the already proved nonsignalling cutoff or an individual finite scenario. In particular K is the exact worst-case threshold also for quantum behaviors, combining the theorem with the source's existing Helly upper bound.

## 1. A physical double-tie lemma
Fix finite setting sets I,J and finite Alice outcomes C. Bob is initially binary. For a deterministic Alice output word α:I→C and Bob bits b:J→{0,1}, write a real affine Bell functional as
 F(α,b)=h(α)+Σ_y b_y ℓ_y(α),   ℓ_y(α)=c_y+Σ_x u_xy(α_x),
where h is additive in the individual Alice outputs. Suppose F≥0 on every deterministic word and two tight words s=(α,b), t=(α',b') satisfy, for some y0,
 b_y0=0, b'_y0=1, ℓ_y0(α)=ℓ_y0(α')=0.
Assume also that for some x0,
 K:=u_x0,y0(α_x0)−u_x0,y0(α'_x0)≠0.
Then F has an actual finite-dimensional quantum violation.

**Proof.** On each qubit choose a real orthonormal basis
 v_0(r)=(1,r)/sqrt(1+r²), v_1(r)=(-r,1)/sqrt(1+r²)
for a real parameter r. At Alice setting x, outcome0 of this basis is reported as α_x and outcome1 as α'_x; if equal, both projections are grouped into the same label. Bob similarly reports b_y,b'_y. Use the normalized real state Φ_2=(|00>+|11>)/sqrt2.

For parameters r_x,q_y, the underlying binary joint probabilities of equal basis indices are each (1−d(r_x,q_y))/2, and those of different indices are each d(r_x,q_y)/2, where
 d(r,q)=(r−q)²/[(1+r²)(1+q²)].
This follows directly by squaring the Born amplitude <v_i(r),v_j(q)>/sqrt2. The marginals are always 1/2 on basis indices. Therefore, after grouping into the original outputs, h and the one-party c_y terms retain the average of their deterministic values on s,t. The joint contributions change by
 F(q(r,q)) = (F(s)+F(t))/2 + (1/2) Σ_xy J_xy d(r_x,q_y)
           = (1/2) Σ_xy J_xy d(r_x,q_y),
with
 J_xy=(b'_y−b_y)(u_xy(α_x)−u_xy(α'_x)).
This formula also holds when either pair of reported labels coincides: J_xy=0 and grouping gives the same marginal contribution. The tie condition gives Σ_x J_x,y0=0, while J_x0,y0=K≠0.

Set r_x=0 for x≠x0, q_y=0 for y≠y0, q_y0=1, and r_x0=t. Let D=Σ_{y≠y0} J_x0,y. The only nonzero d values are d(t,0)=t²/(1+t²), d(0,1)=1/2 and d(t,1)=1/2−t/(1+t²). Using the column sum zero,
 F(q)= [D t²−K t]/[2(1+t²)].
Choose t=K/(|D|+1). Then the numerator is
 K² [D−|D|−1]/(|D|+1)² <0.
Thus q is a genuine violating projective qubit behavior. In particular this proof uses no vector SDP, NPA relaxation, postselection, or numerical angle optimization. The projectors are rational whenever the Bell coefficients are rational. ∎

## 2. The explicit maximal facets, including their exact affine certificate
We credit the following two constructions to Cruzeiro–Gisin. We restate and prove their relevant normal criterion so the new quantum theorem is independent of an unformalized facet oracle.

For a fixed form F=h+Σ b_y ℓ_y let m_y(α)=min(0,ℓ_y(α)). Suppose h(α)=−Σ_y m_y(α), so every Alice word has a tight Bob response by independently minimizing each contribution. Assume:
 (i) every additive function vanishing on {α:ℓ_y(α)=0} is a real scalar multiple of ℓ_y, for each y;
 (ii) if Σ_y λ_y m_y is additive, all λ_y are equal;
 (iii) ℓ_y is not the zero function for each y.
Then F is valid and every affine Bell expression zero on all its tight deterministic words is a scalar multiple of F on all deterministic words. Indeed any such H has unique decomposition h'+Σ b_y h'_y with additive terms. Switching a Bob bit at a tie forces h'_y to vanish there, so (i) gives h'_y=λ_yℓ_y. For every α, insert minimizing Bob bits into H=0 to obtain h'=−Σ λ_y m_y. By (ii) all λ_y=λ and h'=λh. As deterministic words span the normalized nonsignalling affine space (constant/retained marginal/joint coordinates), this is the facet normal criterion. Also (iii) shows every Bob setting indispensable by comparing words that differ only in that bit where ℓ_y≠0.

### X≥3 construction
Alice words are Ω={0,...,A−1}^X. Use cyclic predecessor pred of the X coordinates. For each i take the coordinate line L_i where coordinate i is free, pred(i) fixed to1, every other coordinate fixed to0. These lines are pairwise disjoint: for distinct lines i,j, if j≠pred(i), then pred(i) is fixed to0 on L_j but1 on L_i (injectivity of pred excludes pred(i)=pred(j)); if j=pred(i), use pred(j), which is a different coordinate from both i and pred(i) since X≥3. The partition into these X lines and every remaining singleton has K=A^X−AX+X cells; one Bob setting per cell C.

A cell fixes coordinate set J_C, with prescribed labels c_j. Define
 ell_C(α)=Σ_{j∈J_C} 1[α_j≠c_j]−1.
Then m_C=−1[α∈C], so h=1 and valid local minimum0 (each α belongs to exactly one cell). Every ell_C is nonzero on its cell.

For (i), normalize an additive H around the cell's prescribed word (choose arbitrary free outputs): H(α)=H(c)+Σ_j [u_j(α_j)−u_j(c_j)]. At each fixed coordinate j, changing only j to an alternative label yields a tie, forcing u_j(a)−u_j(c_j)=−H(c) for a≠c_j. At a free coordinate j, make a single fixed mismatch elsewhere and vary j arbitrarily; both words remain ties, so its term is constant. Thus H=−H(c)ell_C. This argument requires at least one fixed coordinate, present in every cell.
For (ii), Σ λ_C m_C is constant on each partition cell. If additive, its separate coordinate-i term is constant because the line L_i contains every possible value of i. Therefore the whole function is constant, and all λ_C equal because each cell is nonempty.

**Double tie.** Take any line C=L_i; its fixed set has X−1≥2 coordinates, say j,j'. Choose α with exactly the j mismatch and α' exactly the j' mismatch, same free coordinate, all other fixed coordinates correct. Both tie at C. Moreover the individual mismatch coefficient u_{j,C} differs by1. Choose minimizing Bob words with b_C=0,b'_C=1, arbitrary minimizing choices at all other settings. They are tight and satisfy the lemma. Thus this exact K-setting facet is violated by a two-qubit strategy for every X≥3,A≥2.

### X=2 construction
Let nonzero outcomes i,j run through {1,...,A−1}. Define r_i=1[α_1=i], c_j=1[α_2=j], r=Σ_i r_i=1[α_1≠0], c=Σ_j c_j=1[α_2≠0]. Bob settings are all pairs (i,j) plus one star *, giving (A−1)²+1=A²−2(A−1)=K. Put
 ell_ij=−r_i+c_j, ell_*=r+c−1,
 m_ij=−r_i+r_i c_j, m_*=−1+r+c−rc,
 h=1+(A−2)r−c.
The sum of m's is −h, so every α has a tight response and F valid. Each ell is nonzero.

For (i) at pair (i,j), normalize H(α)=H(0,0)+u(α_1)+v(α_2), u(0)=v(0)=0. The ties are (α_1≠i,α_2≠j) and (i,j). The first set contains (0,0) and rows/columns through it, forcing H(0,0)=0, u constant zero outside i, v constant zero outside j. The final tie gives u(i)=-v(j). Hence H proportional to ell_ij. At *, ties are (i,0) and (0,j), i,j≠0. They force all nonzero normalized coordinate contributions equal −H(0,0); hence H=−H(0,0)ell_*.
For (ii), all additive functions have cross difference Δ_ij f=f(i,j)-f(i,0)-f(0,j)+f(0,0)=0. Compute Δ_ij m_kl=1[(i,j)=(k,l)], and Δ_ij m_*=-1. Thus additivity of Σ λ_y m_y implies λ_ij=λ_* for every pair.

**Double tie.** Take y0=* and α=(1,0), α'=(0,1). They tie and the individual coordinate-1 term r differs by1. As before choose minimizing Bob words with b_*=0,b'_*=1 and use the physical lemma. This covers every A≥2, including X=A=2, K=2.

## 3. From a violated indispensable facet to quantum setting sharpness
Let P denote the full binary-Bob local polytope in its normalized nonsignalling affine space. Let T be the tight face F=0 of the maximal facet just constructed. Take p0 to be the uniform average of ALL tight deterministic words (equivalently including each tight atom once, harmless multiplicities). T is nonempty and p0 is its relative-interior point.

For each Bob setting y, let π_y omit it. Projection π_y maps P surjectively to the local polytope P_y of remaining settings, since a local word on that smaller scenario can be extended by any deterministic bit at the omitted setting. We claim π_y(p0) lies in relint P_y, relative to its normalized nonsignalling affine space. If not, a proper facet of P_y vanishes there in a valid nonnegative affine gauge. Its lift is a nonzero valid proper supporting inequality of P, vanishing at p0. Since p0 is a strictly positive average of every tight deterministic word, it vanishes at all of them, hence on T. By the normal criterion it is a nonzero scalar multiple of F. But it ignores y, contradicting indispensability. (Equivalently, maximality of a facet gives equality of the two exposed faces.)

Let q be the actual qubit violating behavior from §1–2. For positive sufficiently small ε, set
 p_ε=(1−ε)p0+εq.
It is quantum by classical mixture (explicit actual flagged-state construction below). Since F(pε)=εF(q)<0, it is nonlocal. For each y, π_y(q) is a normalized nonsignalling behavior in the affine hull of P_y; this follows directly from its local PVM Born rule. Relative interior gives a neighborhood in that affine space about π_y(p0) contained in P_y. Since there are finitely many y, choose a single ε>0 (and ε<1) so every π_y(pε) remains local. Any strict Bob-setting subset omits at least one y, and restriction of a local model is local. This is the desired quantum behavior.

For formalization one may avoid relative-interior topology. Use homogeneous independent coordinates (constant 1, retained Alice marginals, Bob bit-one marginals, joint retained-indicator probabilities). The restricted vectors of tight words span the entire homogeneous coordinate vector space: if a linear functional vanishes on them, its lift ignoring y vanishes on all tight words, hence is λF by the normal criterion. Since it ignores y and ell_y≠0, λ=0; deterministic vectors on the restricted scenario span the whole space by constant/reference, single-setting and mixed two-setting differences. Therefore write the homogeneous coordinates of π_y(q) as a finite linear combination of restricted tight-word vectors, with real coefficients γ_{y,s} summing to1 (constant coordinate). Extend coefficients by zero to every full tight word. If N=|T_words|>0, then for all y and s,
 w_{y,s}(ε)=(1−ε)/N+ε γ_{y,s}
is nonnegative for small positive ε, and the sum is1. These give the actual local decompositions of each projection of pε. The usual linear recovery of omitted outcomes from marginals, normalization and no-signalling yields the full joint probability equalities. This is an elementary finite linear algebra proof of the same existence, without any geometry assumption about quantum-body closure.

## 4. Actual finite-dimensional quantum realization and arbitrary B≥2
Use a local Hilbert space with one orthogonal one-dimensional flag for each tight deterministic word s, plus a two-dimensional block. On both sides use state
 |Ψ> = Σ_s sqrt((1−ε)/N)|s,s> + sqrt(ε)|Φ_2>_(qubit block),
of squared norm1. At each setting the reported outcome projectors are block-diagonal: on flag s they give its deterministic reported word; on the qubit block they are the grouped real orthonormal-basis PVMs of §1. Cross-block amplitudes vanish, so the Born probabilities are exactly pε. This is a finite-dimensional tensor-product pure state with actual normalized projective measurements.

For any B>2, keep Bob labels0 and1 and assign zero projectors/probabilities to labels2,...,B−1. Every deletion remains local by embedding its binary decomposition. The whole behavior cannot become local: coarse-graining the B outcomes to bit0 versus nonzero would map any such local decomposition to a local binary decomposition of pε, contradiction. This argument does not require reproving the paper's outcome-lifted facetness.

Combining §§1–4 answers the source question for every X,A,B≥2. It makes no claim of proving Gill's arbitrary proper-facet lower conjecture. The double-tie lemma is a sufficient quantum-violation criterion exploited by these explicit prior maximal facets.
