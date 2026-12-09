# Godsil–Zhan 2017 Question 1: zero-coset criterion and complete Hamming-quotient characterization

**Jaime Nistal · Conjecture Lab · AI-assisted research with OpenAI Codex**  
**Released 9 December 2026.** Mathematical proof independently audited twice; novelty is provisional, not externally peer reviewed. Native Lean verification is pending.

The proof covers arbitrary additive subgroups, including nonfree submodules of Z/4. It gives an affirmative answer to the entire question at every defined tau_q, and also exposes a concrete error in published Theorem 7(c) (arXiv Theorem 4.1(c)).

## Exact primary scope

Chris Godsil and Hanmeng Zhan, *Uniform Mixing on Cayley Graphs*, Electronic Journal of Combinatorics 24(3) (2017), #P3.20, DOI 10.37236/6855; https://arxiv.org/html/1504.00721v3 §12 Question 1, lines 950–954. Their question asks whether, to decide if uniform mixing occurs on H(d,q)/Gamma at tau_q (earliest mixing time of K_q), it suffices to check the weight distribution of Gamma itself instead of every coset. The only q with K_q mixing are 2,3,4; tau_2=tau_4=pi/4, tau_3=2pi/9. The original Corollary 3.5 provides the phase-weight criterion for every coset, and Section 5 concludes with the same aspiration specifically for more than two generators. Our theorem settles all ranks and all three q, in the original unweighted, ordinary adjacency continuous-time walk model.

Hamming graph H(d,q) has vertices (Z/q)^d; edge iff two vectors differ in exactly one coordinate. Gamma is an additive subgroup with minimum nonzero Hamming weight >=3. This condition guarantees a simple quotient graph on the cosets, with valency d(q−1): no connection vector can belong to Gamma, and no two distinct connection vectors can lie in the same coset (their difference has weight <=2). The trivial Gamma is permitted by vacuous min-distance convention. All later results use this exact subgroup setting; the algebraic phase-sum equivalence itself requires no distance assumption. For Z/4, we include nonfree Gamma, although the free-submodule case is already enough for the original connected linear Cayley graph framework.

## Full result

Let wt be Hamming weight, omega=exp(2pi i/3), and zeta_2=i, zeta_3=omega, zeta_4=−1. Define F(c)=sum_{g in Gamma} zeta_q^{wt(c+g)}. Then the following are equivalent:
1. H(d,q)/Gamma admits global instantaneous uniform mixing at tau_q.
2. |F(c)|^2=|Gamma| for every c.
3. |F(0)|^2=|Gamma|.
4. A polynomial-time linear algebra condition:
   * q=2 or 3: Gamma cap Gamma^perp={0}, where the perpendicular is for the standard dot product over F_q. Equivalently the Gram matrix of any F_q-basis is invertible over F_q.
   * q=4: Gamma is free over Z/4 and its reduction Abar=Gamma mod 2 is a binary LCD code, i.e. Abar cap Abar^perp={0} in F_2^d. Equivalently, write a free generator matrix G with columns a Z/4-basis, A=G mod2; A^T A is invertible over F_2.

The zero-dimensional Gram matrix is invertible by the empty-vector convention. The implication (3)=>(2) is exactly the entire affirmative Q1 answer. In fact no enumerating codewords, much less cosets, is necessary if a group generating matrix is given.

## 1. Graph and phase-sum equivalence, with all normalization factors

Let A_H be the adjacency of H(d,q), and A_X that of the quotient X. Each vertex x has exactly one neighbor in each adjacent coset and none in other cosets. The normalized characteristic matrix S of the coset partition, S_{x,C}=|Gamma|^{-1/2} if x is in C and zero otherwise, satisfies A_H S=S A_X. This follows directly from neighbor counts and the cosets having equal cardinality. Applying powers and absolute convergence of the exponential series, exp(it A_H) S=S exp(it A_X). Thus the (x,C)-entry identity, multiplying through by sqrt(|Gamma|), gives
  exp(it A_X)_{[x],C} = sum_{y in C} exp(it A_H)_{x,y}.
The Hamming graph is a Cartesian power of K_q, whose adjacency is J_q−I_q. Since J_q^2=q J_q,
  exp(it A_Kq)=e^{-it}[I_q+((e^{iqt}−1)/q)J_q].
Its diagonal entry is D=e^{-it}(e^{iqt}+q−1)/q and its off-diagonal is O=e^{-it}(e^{iqt}−1)/q. At the respective tau_q, |D|=|O|=q^{-1/2}. For q2, e^{iq tau}=i, ratio O/D=(i−1)/(i+1)=i. For q3, e^{iq tau}=omega, ratio (omega−1)/(omega+2)=omega by omega^2+omega+1=0. For q4, e^{iq tau}=−1, ratio (−2)/2=−1. These times are exactly the given tau values (earliest for K_q), equivalently they solve cos(qt)=1−q/2.
Cartesian adjacency summands commute, so exp(it A_H)=exp(it A_Kq)^{tensor d}. At time tau_q,
  exp(it A_H)_{x,y}=D^d zeta_q^{wt(y−x)}.
Therefore on the quotient, exp(it A_X)_{[x],[y]}=D^d F(y−x). Its squared modulus is q^{-d}|F(y−x)|^2. The quotient has N=q^d/|Gamma| vertices, and uniform mixing means all squared entry moduli 1/N=|Gamma|/q^d. This proves (1)<=> (2) including the *entire* transition matrix. (2)=>(3) is immediate.

## 2. Binary q=2: exact quadratic character cancellation

All sums and dot products in this section are over F_2 except the integer Hamming weights and complex phases. Write R={eta in Gamma: eta dot g=0 for every g in Gamma}. For any x,eta in F_2^d,
  wt(x+eta) = wt(x)+wt(eta)−2*#{j:x_j=eta_j=1},
hence i^{wt(x+eta)−wt(x)}=i^{wt(eta)}(−1)^{x dot eta}. Reindex the two codeword variables in |F(c)|^2 by g and eta=g'−g. This is a bijection Gamma^2 -> Gamma^2. The character sum is
  |F(c)|^2
  = sum_{eta in Gamma} i^{wt(eta)}(−1)^{c dot eta}
                 sum_{g in Gamma} (−1)^{g dot eta}
  = |Gamma| sum_{eta in R} i^{wt(eta)}(−1)^{c dot eta}.
The last equality follows from standard finite additive-character cancellation, or explicitly pair g with g+g0 for any nontrivial character.

Every eta in R has eta dot eta=0, so wt(eta) is even. Also on R the above multiplication law gives i^{wt(eta+theta)}=i^{wt(eta)} i^{wt(theta)} because eta dot theta=0. Thus eta -> i^{wt(eta)} is an ordinary +/-1 group character on R, and multiplying by (−1)^{c dot eta} is another character. Its sum is either zero (nontrivial) or |R| (trivial). In particular |F(0)|^2 equals either zero or |Gamma| |R|. Therefore it equals |Gamma| iff R={0}, in which case |F(c)|^2=|Gamma| for every c. This proves the entire q=2 characterization.

## 3. Ternary q=3: exact quadratic Gauss sum

In F_3, x_j^2 equals 0 for x_j=0 and 1 otherwise, so wt(x) mod 3 = x dot x. Reindex as above with eta=g'−g:
  |F(c)|^2
   = sum_{eta in Gamma} omega^{eta dot eta + 2 c dot eta}
                   sum_{g in Gamma} omega^{2g dot eta}
   = |Gamma| sum_{eta in R} omega^{2c dot eta},
where R={eta in Gamma: eta dot g=0 for all g in Gamma}; eta dot eta=0 on R. At c=0, this is exactly |Gamma||R|. It equals |Gamma| iff R={0}, in which case every c produces the desired value. This proves q=3. The sign convention of omega versus its conjugate is immaterial, because all claimed criteria are modulus-squared.

## 4. Quaternary q=4: arbitrary subgroup and low/high binary bits

The key new case is q=4, where the Hamming parity phase is not an ordinary quadratic function of addition in Z/4. Do not use field-linear arguments on Z/4.

### 4.1. Explicit subgroup decomposition

Let Abar be the image of Gamma under coordinatewise reduction mod2, a binary subspace of dimension s. Choose g_1,...,g_s in Gamma whose reductions form a basis of Abar. Let G be the d×s matrix of these lifts over Z/4, and A=G mod2 its binary matrix, with independent columns.

The homomorphism (Z/4)^s -> Gamma, y -> Gy, is injective: if Gy=0 then reducing mod2 gives A(y mod2)=0, so y=2v for binary v; then Gy=2Av=0 implies Av=0 and v=0. Let K be the binary subspace with 2K=Gamma cap 2(Z/4)^d (the map F_2^d -> 2(Z/4)^d, b->2b, is an additive isomorphism). It contains Abar because 2g_j=2a_j. Extend the independent columns of A to a binary basis of K by t columns B. Every element of Gamma is uniquely of the form
  G y + 2B w,   y in (Z/4)^s, w in F_2^t.
For existence, subtract a G-linear combination with matching low bits; the difference is in 2K and thus expressible as a doubled G-combination plus 2B w. For uniqueness reduce a zero combination mod2, making y=2v; independence of the concatenated binary columns [A B] gives v=w=0. Consequently |Gamma|=4^s 2^t. Gamma is free precisely when t=0: the exhibited form is an isomorphism (Z/4)^s × (Z/2)^t, and a free group/module has mod2 image/doubling subgroup cardinality consistent with t=0. More explicitly, |2Gamma|=2^s, while |Gamma|=2^{2s+t}; for a free module of rank r these are 2^r and 4^r, forcing r=s,t=0.

### 4.2. Bit formula and cancellation

Use the unique representation by binary bits of each Z/4 coordinate. Write c=c0+2c1 (binary vectors), G=A+2D (binary matrices interpreted as entrywise integer lifts), y=u+2v (u,v in F_2^s). For x=c+Gy+2B w, let l,h be its low and high bit vectors, x=l+2h. Working in F_2,
  l=c0+A u,
  h=H_c(u)+A v+B w,
for a binary vector H_c(u) independent of v,w: it includes c1, D u, and the carries in the integer sum c0+A u. This identity follows by expanding c+(A+2D)(u+2v)+2B w modulo4; the terms involving v,w are all even and hence affect only the high bits linearly, without changing l. No explicit formula for the carries is required.

A coordinate l_i+2h_i is nonzero exactly when l_i or h_i is 1. Its characteristic value modulo2 is l_i+h_i+l_i h_i. Therefore
   wt(x) mod2 = sum_i l_i + sum_i (1+l_i) h_i
              = p_c(u) + (A^T (1+l)) dot v + (B^T(1+l)) dot w
for p_c(u)=sum_i l_i+sum_i(1+l_i)H_c(u) in F_2. Here 1 is the all-ones binary vector. Summation of (−1)^{wt(x)} over all high bits v and torsion variables w cancels unless A^T(1+l)=0 and B^T(1+l)=0. In that case it equals 2^{s+t}(−1)^{p_c(u)}. Thus exactly
  F(c)=2^{s+t} sum_{u in F_2^s :
      [A B]^T(1+c0+A u)=0} (−1)^{p_c(u)}.
In particular F(c) is always an integer multiple of 2^{s+t}, for every c and every subgroup (also t>0).

### 4.3. Necessity and sufficiency from just c=0

If |F(0)|^2=|Gamma|=2^{2s+t}, then F(0) is nonzero. If t>0, the nonzero multiple-of-2^{s+t} property gives |F(0)|^2>=2^{2s+2t}>2^{2s+t}, contradiction. So t=0 and Gamma is free.

With t=0, write the remaining low-bit condition as
  (A^T A) u=A^T(1+c0).
For c=0, if A^T A is singular, this linear system over F_2 is inconsistent or has 2^k solutions with k>=1 (an affine translate of its nontrivial kernel). Accordingly the signed sum in the formula for F(0) is zero or an even integer: its parity is the number of solutions modulo2. But |F(0)|^2=4^s requires that signed sum have absolute value 1. Contradiction. Hence A^T A is invertible.

Conversely if t=0 and A^T A invertible, for every c the low-bit system has exactly one solution. The formula shows F(c)=+2^s or −2^s. Therefore |F(c)|^2=4^s=|Gamma|, all c. This proves q=4 independently of any assumption of freeness in the problem and settles the complete Q1.

A^T A invertible is equivalent to Abar cap Abar^perp=0 because A has independent columns. Changing the free generator basis changes A by an invertible binary column transformation, preserving invertibility of the Gram matrix.

## 5. Two literal corrections to Godsil–Zhan's published Theorem 7(c) (arXiv Theorem 4.1(c))

The published original Theorem 4.1(c), arXiv v3 lines 194–210, claims for q=4 that H(d,4)/<a> mixes at tau_4 iff wt(a) is odd. This is false over the stated module Z_4 (not field F_4). Their preceding justification scales nonzero entries of a to equal entries, invalid in Z_4 when units and zero divisors both occur. The correct statement, assuming the subgroup is free cyclic and has minimum distance at least 3, is that the number of ODD coordinates a_i is odd. This follows from the q4 characterization with s=1, or directly from the parity argument below.

Counterexample to the claimed necessity: d=4, a=(1,1,1,2) in (Z/4)^4. Its order is 4. The code is {0,(1,1,1,2),(2,2,2,0),(3,3,3,2)} of minimum nonzero weight 3, so valid simple graph quotient with 4^3=64 vertices. The Hamming weight wt(a)=4 is even. Yet at any coset c+<a>, each of the first three coordinates, when the coefficient j runs from 0 to 3, has exactly three nonzero entries (all four residues occur); the fourth coordinate has an even number of nonzero entries (two or four, since residues each repeat twice). Thus the sum of the four codeword weights is odd; the number n_odd of odd-weight codewords is either 1 or 3. Hence sum_{j=0}^3 (−1)^{wt(c+ja)}=4−2 n_odd= +/-2. Its squared modulus is |Gamma|=4, proving actual global uniform mixing by the elementary quotient phase formula. This is a fully explicit direct counterexample which does not depend on the rest of Q1's proof.

Counterexample to the claimed sufficiency: d=5, a=(1,1,1,1,2), order4, min nonzero weight4, and wt(a)=5 odd. Identity codeword weights are 0,5,4,5. Their signed phase sum equals 1−1+1−1=0; diagonal transition amplitude is zero at tau_4, so not mixing. In both examples all code distance, free-submodule, and ordinary unweighted quotient requirements hold.

The correction also explains an overgeneralization in Mullin's thesis Corollary 8.5.4 (2013), which assumes every odd-weight x in Z_4 code has three scalar multiples x,2x,3x of equal weight. This is false in general: multiplication by 2 can kill entries equal to 2. We do not need the thesis corollary in the proof and the original correct coset-sum criterion (Theorem 8.5.3) remains valid.

## 6. Independent novelty preflight and limitations

Search date 2026-12-09. Primary exact source: https://www.combinatorics.org/ojs/index.php/eljc/article/view/v24i3p20 ; https://arxiv.org/html/1504.00721v3 §12 Q1 and §3 Cor 3.5; Theorem 4.1(c) at lines 194–210. The authors explicitly state the general check-all-cosets question. Their ternary two-generator result in §5 is subsumed by the radical criterion; no novelty claimed for standard quadratic Gauss sum facts.

Mullin 2013 thesis, *Uniform Mixing of Quantum Walks and Association Schemes*, original Chapter 8 (Library and Archives Canada PDF https://central.bac-lac.gc.ca/.item?app=Library&id=TC-OWTU-7918&oclc_number=875894155&op=pdf#page=117, pages 109–111 printed): Theorem 8.5.3 is the all-cosets parity sum criterion for q4; Cor 8.5.4 gives necessary cardinality and purported sign counts with unjustified equal-weight scalar-multiple claim; Theorem 8.5.5 treats folded code <1>. None give general zero-coset sufficiency or reduced-Gram condition. The binary and ternary criteria may have independent earlier proofs and should be credited as standard routes where found (no novelty claim for isolated cases).

Cao–Wan–Feng arXiv:1911.07495v3 (2020) https://arxiv.org/html/1911.07495v3 has no occurrence of 'coset' in retrieved text; discusses all-time Fourier difference conditions and group existence. Cao's last pre-withdrawal v9 (2025) https://arxiv.org/html/1911.07495v9 §4.2.1 and §4.2.3 does consider Hamming quotients and gives all-time Fourier criterion on all cosets, but no one-coset sufficiency nor Z4 high/low Gram criterion. v10 on June19 2026 was withdrawn, citing error in Theorem12; no claim relying on its conclusions. The 2019 Fish–Key–Mwambene–Rodrigues 'Hamming graphs and special LCD codes' DOI 10.1007/s12190-019-01259-W constructs coding spaces from adjacency matrices, not uniform quantum mixing quotient characterization.

Exact title/statement searches for Godsil–Zhan Q1, zero coset sufficiency, uniform mixing LCD code, nondegenerate Gram, free quaternary code, binary reduction, and related terms found no matching full result. Additional indexed searches of public result platforms Conjectures.io, Palomar/Delphi, TrureTuring, Left to Solve, and LAIF arXiv:2612.01141 are to be recorded before external claims. Absence of indexed matches is not a guarantee against inaccessible or unindexed prior art.

## 8. Published PDF numbering, stronger distance witness, expanded source search

The actual published EJC PDF https://www.combinatorics.org/ojs/index.php/eljc/article/download/v24i3p20/pdf has Theorem 7(c), page 6 (PDF page index 5), corresponding to arXiv v3 Theorem 4.1(c); Corollary 6(c) is the valid all-coset criterion. The printed hypothesis is extracted as wt(a)>3, while arXiv v3 says wt(a)>=3. Both explicit witnesses in §5 have wt(a)>3. To eliminate even a possible extra interpretation of strictly greater than three minimum code distance, the same counterexample to necessity works with a=(1,1,1,1,1,2) in Z_4^6, which has EVEN Hamming weight 6, order 4 and minimum code distance 5. All cosets again have an odd total number of nonzero entries across their four words (five odd coordinates each contribute three, one even coordinate contributes an even count), hence phase sum +/-2 and global mixing. This is a 4^5=1024-vertex quotient. The d=5 sufficiency counterexample already has min distance4. The published Question 1 is page 25 (PDF page index24), same wording as arXiv.

The Godsil lecture textbook draft *Graph Spectra* §17.9–17.10, https://www.math.uwaterloo.ca/~cgodsil/quagmire/Fields24/pdfs/GrfSpc3.pdf pp. 328–330, still discusses folded cubes, binary two-generator examples, ternary two-generator and quaternary folded cases. It does not give the full zero-coset classification. Exact searches for the published title + erratum/correction/Theorem 7 or 4.1, quaternary odd coordinates, and zero-coset uniform mixing returned the original papers and related literature but no erratum or corrected criterion. Indexed exact problem searches across Conjectures.io, TrureTuring, Palomar/Delphi, Left to Solve returned no matching result; direct TrureTuring index find for 'Godsil' no occurrence; LAIF arXiv:2612.01141v1 full text exact 'uniform mixing' search no occurrence. The registry search remains bounded to accessible indexed pages, and Palomar access has previously been restricted.

An alternate alphabet convention, though NOT required by the explicit original Z_4 module problem, is also covered if needed: for the Hamming graph with additive alphabet F_4 rather than Z/4, write each F_4 coordinate in a binary basis as (l,h). The parity of its nonzero indicator is l+h+lh, a quadratic function over F_2 with polarization B((l,h),(l',h'))=l h'+l' h. On any additive subgroup, the same radical-character calculation as the binary case gives the all-cosets criterion equivalent to the zero-coset criterion. This does not fix the published Theorem 7(c) for its actual Z/4 domain, which the examples address literally.

For the literal Q1 interpretation, we prove zero-coset satisfaction of the phase-weight criterion is sufficient; no claim about raw Hamming-distance histogram equality for arbitrary nonmixing codes is needed. In fact when the criterion holds, mod-phase histograms do permute: for q2 or q3 nondegenerate dot form, every c induces a linear functional on Gamma equal to dotting with a unique u in Gamma; completing the quadratic weight phase identity shifts all residue counts by a constant (mod4 for q2, mod3 for q3). For q4 all coset parity sums are +/-2^s, so even/odd histogram counts agree up to swapping. Thus the intended stronger observation about relevant weight residues also holds in the positive mixing case.

Supplementary exact independent integer replay (not needed by the all-dimensional proof): enumerated every additive subgroup of Z4^d for d=1,2,3 by starting at {0} and closing under adjoining one vector. Counts 3,15,129 total subgroups, of which 1,7,71 nonfree and 2,6,34 zero-coset-flat. For every subgroup checked every c in Z4^d and the direct radical on its binary reduction; zero-coset flat iff all-cosets flat iff free plus binary LCD, with zero failures. No graph min-distance restriction was used in this algebraic test. Exact JS integer arithmetic only.

## 9. Alternative quaternary proof optimized for native formalization

Let p:Gamma→F2^d be coordinatewise reduction mod 2, A=range p, K=ker p (view K as the actual even-coordinate subgroup). Choose any representative r(u) for each u in A. Then Gamma is in bijection with A×K via (u,k)↦r(u)+k, so |Gamma|=|A||K|. Let half(k)=k/2 in F2^d for k in K. The map u↦2r(u) from A to K is well-defined (different representatives differ by an even element of order<=2) and injective, because half(2r(u))=u. Thus |A|≤|K|.

Write f(x)=(-1)^wt(x). For every x and even k in K, per-coordinate checking gives f(x+k)=f(x)(-1)^{(1+p(x))·half(k)}. Since half is additive on K, summing over K in each coset yields either 0 or |K| f(c+r(u)); the latter precisely when (1+p(c)+u) is orthogonal to all half(K). Hence F(c)=|K| S(c) with S(c) an integer signed sum of surviving low fibers. Zero-coset flatness yields |K|² S(0)²=|A||K|; |A|≤|K| and |Gamma|>0 force |A|=|K| and S(0)²=1. The doubling injection is now surjective, so half(K)=A.

If the bilinear radical of A contains a nonzero a, translating low fibers u→u+a preserves surviving condition. The number of survivors is even. More explicitly, choose a coordinate i with a_i=1, reduce the signed count modulo2 to the sum B=sum_{u∈A} b(u), where b is the 0/1 surviving indicator; b(u+a)=b(u). In F2, translation invariance gives sum_u b(u)u_i=sum_u b(u+a)(u_i+a_i)=sum_u b(u)u_i+B, so B=0, contradicting S(0)²=1. Thus the low radical is zero.

To infer all-coset flatness without any dual vector-space dimension argument or graph unitarity, expand F(c)^2 as sum_{h∈Gamma} T_c(h), with T_c(h)=sum_{g∈Gamma} f(c+g+h)f(c+g). For h=0, T_c(h)=|Gamma|. If p(h)≠0, select v∈A with p(h)·v=1; let k=2r(v)∈K. Translation g→g+k multiplies every summand by (-1)^{p(h)·v}=−1 by applying the even-shift identity to both phases. Thus T_c(h)=0. If p(h)=0 but h≠0, then h∈K, v=half(h) is nonzero and belongs to A. The summand reduces by the even-shift identity to (-1)^{(1+p(c+g))·v}. Choose u∈A with u·v=1; translation by r(u) again flips its sign. Therefore every nonzero h has zero correlation, and F(c)^2=|Gamma| for every c.
