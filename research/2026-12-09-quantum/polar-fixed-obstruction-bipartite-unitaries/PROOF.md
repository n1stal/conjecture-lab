# Exact nonunitary fixed obstructions for the partial-transpose polar iteration

**Jaime Nistal · Conjecture Lab · AI-assisted research with OpenAI Codex**  
**Released 9 December 2026.** Mathematical proof independently audited twice; novelty is provisional, not externally peer reviewed. Native Lean verification is pending.
## Benoist–Nechita 2016/2017 §7.2 specified one-step obstruction; and the related higher-dimensional realignment map

### Original precise scope and prior art

T. Benoist and I. Nechita, *On bipartite unitary matrices generating subalgebra-preserving quantum operations*, Linear Algebra Appl. 521 (2017), 70–103, DOI https://doi.org/10.1016/j.laa.2017.01.020, arXiv:1608.05811v2 https://arxiv.org/pdf/1608.05811. In their sampling section (preprint p20, lines1776–1797, published pp97–98), they discuss the iteration U←Pol(U^Γ), where Γ is partial transposition on the second subsystem and Pol is the unitary factor in polar decomposition. They want partial-transpose-unitary U, i.e. U and U^Γ both unitary, and explicitly ask whether an obstruction U^Γ≠U=Pol(U^Γ) exists, saying they do not know whether such matrices exist. We answer this precise existential question positively, with the crucial additional condition that U^Γ is **invertible but not unitary**, so its polar factor is unique and the convergence residual stays strictly positive. The construction works at every equal local dimension d≥3 and, by extending on a coordinate corner, every pair of local dimensions n,k≥3. This is not a claim that the almost-sure version of the algorithm fails on positive-measure initial seeds, and not a solution to the distinct quantum-Latin-square alternating row/column Sinkhorn conjecture.

Mandatory related prior: S. A. Rather, S. Aravinda and A. Lakshminarayan, *Construction and Local Equivalence of Dual-Unitary Operators: From Dynamical Maps to Quantum Combinatorial Designs*, PRX Quantum 3 (2022), 040331, DOI https://doi.org/10.1103/PRXQuantum.3.040331, arXiv:2205.08842v2 https://arxiv.org/pdf/2205.08842. Their §III.A (preprint p6–7 lines728–786) explicitly identifies the partial-transpose map M_Γ and the realignment map M_R. They give an exact **period-two** non-dual fixed pair (M_R² fixed, not M_R fixed) in the local qutrit dimension d=3, in Appendix E, pp37–38, and explicitly report inability to find non-dual fixed points for d²>9. Our one-step obstruction is different and stronger in those directions: one-step fixed (no two-cycle), unique full-rank polar factor, and a simple construction for every d≥3 including all their higher dimensions. We credit the existing qutrit period-two obstruction and do not claim first failure of every-input convergence of any related map. Expanded exact title/author searches, Pol(U^Γ), nondual fixed points, partial transpose/realignment polar, SWAP+diagonal+maximal entanglement, public registries (Conjectures.io, Palomar, TrureTuring, EvidencePress, Hexagon, LTS) found no record of this stated one-step formula or a prior complete higher-dimensional construction. Priority provisional.

### Theorem and proof

Work on \(\mathbb C^d\otimes\mathbb C^d\), standard basis \(|ij\rangle\), d≥3. Define three commuting real symmetric operators:
\[
S|ij\rangle=|ji\rangle,\quad
D=\sum_{i=1}^d |ii\rangle\langle ii|,\quad
P=|\Omega\rangle\langle\Omega|,\quad
|\Omega\rangle=d^{-1/2}\sum_i|ii\rangle .
\]
Thus S is the swap involution, D is the coordinate-diagonal subspace projection, P is rank one, and \(P\le D\), \(SD=DS=D\), \(SP=PS=P\). Define the actual bipartite matrix
\[
             U_d=-S+2D-2P.                         \tag{1}
\]
All its entries are rational, although the normalized vector includes \(\sqrt d\).

The Hilbert space has an orthogonal direct sum of four spaces:
* the line \(\mathbb C\Omega\);
* \(\operatorname{ran}D\ominus\mathbb C\Omega\) of dimension d−1;
* the off-diagonal symmetric vectors \(\operatorname{span}\{|ij\rangle+|ji\rangle:i<j\}\);
* the off-diagonal antisymmetric vectors \(\operatorname{span}\{|ij\rangle-|ji\rangle:i<j\}\).
The last two have dimension d(d−1)/2 each. On these spaces S,D,P are scalar, and direct substitution gives \(U_d\) eigenvalues −1,+1,−1,+1 respectively. In particular \(U_d=U_d^*\) and \(U_d^2=I\): actual Hermitian unitary.

For partial transposition on the second factor one has the exact identities
\[
 S^\Gamma=dP,\quad D^\Gamma=D,\quad P^\Gamma=S/d.
\]
Indeed \(S=\sum_{ij}|i\rangle\langle j|\otimes|j\rangle\langle i|\), so its partial transpose is \(\sum_{ij}|ii\rangle\langle jj|=dP\). The other identities follow by transposition twice and inspection of diagonal matrix units. Therefore
\[
 A_d:=U_d^\Gamma=-dP+2D-(2/d)S.                    \tag{2}
\]
On the four subspaces above respectively its exact eigenvalues are
\[
       2-d-\frac2d,\qquad 2-\frac2d,\qquad-\frac2d,\qquad+\frac2d.
\]
For every integer d≥3 these are strictly negative, positive, negative, positive, exactly the corresponding U signs. Consequently \(A_d\) is invertible and \(U_d^* A_d=|A_d|\) is strictly positive definite. Thus
\[
             \operatorname{Pol}(U_d^\Gamma)=U_d
\]
by the unique polar decomposition of an invertible matrix. But \(U_d^\Gamma\) is not unitary: on the nonzero off-diagonal spaces, its singular value \(2/d<1\). This also proves \(U_d^\Gamma\ne U_d\). Hence the algorithm actually stays at this non-T-dual unitary forever; no ambiguous singular polar factor or numerical approximation is used.

For d=3, the singular values of \(U_d^\Gamma\) are 5/3 (multiplicity 1), 4/3 (multiplicity 2), 2/3 (multiplicity 6), and the squared Hilbert–Schmidt residual \(\|U_d^\Gamma(U_d^\Gamma)^*-I\|_2^2\) is
\[
 (25/9-1)^2+2(16/9-1)^2+6(4/9-1)^2=56/9 .
\]
Thus any stopping precision below \(2\sqrt{14}/3\) fails on this exact seed. For d=2 the formula is T-dual and is not a counterexample. No claim about minimal unequal local dimensions is made.

If n,k≥3, select the first three standard coordinates of each factor, and put (1) with d=3 on their tensor product, with identity on its orthogonal complement. This is a true \(nk\times nk\) unitary. Partial transpose preserves the four coordinate product blocks, since their coordinate projections are real diagonal, so its partial transpose is \(U_3^\Gamma\) on that 3×3 product corner and identity elsewhere. It is again invertible, nonunitary, and has that same original unitary as unique polar factor. This yields the full family for all n,k≥3.

### Direct one-step fixed non-dual realignment map for all equal d≥3

Use actual realignment \(R\) from Rather–Aravinda–Lakshminarayan Eq.(11), i.e.
\[
           (M^R)_{ij,\alpha\beta}=M_{i\alpha,j\beta}.
\]
The book-keeping rows and columns here are both labeled by the same \(d^2\) ordered coordinate pairs. Define
\[
       V_d=U_d S=-I+2D-2P.                          \tag{3}
\]
This is a Hermitian unitary, with eigenvalue +1 on \(\operatorname{ran}D\ominus\mathbb C\Omega\) and −1 on its orthogonal complement. Direct matrix-unit inspection gives \(I^R=dP\), \(D^R=D\), \(P^R=I/d\). Indeed \(I_{i\alpha,j\beta}=\delta_{ij}\delta_{\alpha\beta}\), while \(P_{i\alpha,j\beta}=d^{-1}\delta_{i\alpha}\delta_{j\beta}\). Thus
\[
       V_d^R=-dP+2D-(2/d)I .
\]
Its eigenvalues on \(\Omega\), \(D\ominus\Omega\), \(D^\perp\) are respectively \(2-d-2/d\), \(2-2/d\), \(-2/d\). They are nonzero and agree in signs with V. Therefore \(M_R(V_d)=\operatorname{Pol}(V_d^R)=V_d\) exactly, despite \(V_d^R\) nonunitary. This one-step fixed point is in particular a counterexample to convergence of M_R² to a dual-unitary matrix from all possible seeds. It covers all higher local d≥4 where the 2022 paper explicitly reports unsuccessful search, and is stronger than their nondual period-two pair at d=3. This is not a contradiction of their two-qubit d=2 result.

Equivalently, \( (U S)^R S=U^\Gamma\) by the index definitions, and polar commutes with right multiplication by a unitary W, since \((A W)^*(A W)=W^* A^*A W\) and functional calculus gives \(\operatorname{Pol}(A W)=\operatorname{Pol}(A)W\). The proof (3) verifies the exact original realignment convention directly, so no convention-dependent assertion is left assumed.

### Limitation

The original 2017 sentence explicitly asks whether the *one-step* fixed obstruction exists; this proof answers it in full and gives a uniform explicit higher-dimensional family. It does **not** establish a nonzero-measure basin of attraction, nor disprove almost-sure convergence from Haar-random seeds. It does not address the separate rank-one quantum Latin square Sinkhorn Conj3.2 (Nechita–Schmidt–Weber 2019/2021; Weber P3.13 2023), or a broader classification of all fixed points. Native Lean verification is pending.