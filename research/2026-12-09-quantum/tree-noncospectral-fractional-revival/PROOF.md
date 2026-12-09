# Noncospectral adjacency fractional revival cannot occur on a tree

**Jaime Nistal · Conjecture Lab · AI-assisted research with OpenAI Codex**  
**Released 9 December 2026.** Mathematical proof independently audited twice; novelty is provisional, not externally peer reviewed. Native Lean verification is pending.

A complete negative answer to Godsil–Zhang (2022), published Q7.1 (preprint Q6.1); stronger result for bipartite graphs having a unique shortest path between the proposed revival vertices. Exact mathematical proof. No computation.

## Primary problem and scope

Chris Godsil and Xiaohong Zhang, *Fractional revival on non-cospectral vertices*, Linear Algebra and its Applications 654 (2022), 69–88, DOI https://doi.org/10.1016/j.laa.2022.08.024 . The exact question in the full published text is Q7.1 (https://www.academia.edu/109489756/Fractional_revival_on_non_cospectral_vertices); arXiv https://arxiv.org/pdf/2110.07762v2 §6 Q6.1, PDF p20 lines1502–1507, and the publisher preview https://www.sciencedirect.com/science/article/abs/pii/S0024379522003081 also use Q6.1.

The literal question asks whether a tree admits proper adjacency fractional revival between non-cospectral vertices. We prove no. We use the actual adjacency matrix of an ordinary unweighted simple graph. No assumptions of bounded size, distance, degree, or periodicity beyond actual fractional revival.

## Theorem and proof

Let G be a finite connected bipartite simple graph with integer adjacency matrix A. Let a,b be distinct vertices with exactly one shortest path between them. Suppose adjacency fractional revival occurs between a,b at time τ, in the sense
\[
U(\tau)e_a=\alpha e_a+\beta e_b,\qquad U(t)=\exp(itA),\quad \beta\ne0.
\]
Then a,b are cospectral. In particular the asserted non-cospectral fractional revival cannot occur in any tree.

Because U is symmetric unitary, the coordinate plane W=span(e_a,e_b) is invariant under U, with a symmetric unitary block M whose off-diagonal entry is β≠0. For completeness, symmetry gives U_{ab}=β, and row a has norm one with its two entries α,β already accounting for all its squared norm. Thus row a has zero other entries. Orthogonality of row a with every exterior row x implies U_{xb}=0, since U_{xa}=0 and β≠0. Symmetry then gives zero exterior entries in row b as well. The matrix U commutes with A and all A^k. As U has zero cross-blocks from W to its complement, its restriction M commutes with every compressed 2×2 moment matrix
\[
B_k=\begin{pmatrix}(A^k)_{aa}&(A^k)_{ab}\\(A^k)_{ab}&(A^k)_{bb}\end{pmatrix}.
\]

### Case 1: opposite bipartition classes

All diagonal entries of U are real, and entries crossing the bipartition are purely imaginary (even and odd powers of A in the exponential). Write
\[
M=\begin{pmatrix}x&iy\\ iy&z\end{pmatrix},\quad x,y,z\in\mathbb R,\ y\ne0.
\]
Unitarity gives \(iy(z-x)=0\), hence x=z. Commutation with B_k gives \((A^k)_{aa}=(A^k)_{bb}\) for all nonnegative k. Thus the vertices are cospectral (equivalently, equal all closed-walk moments).

This case is already consistent with original Godsil–Zhang Theorem 2.6, which excludes non-cospectral fractionally cospectral opposite-part pairs. We include the elementary direct proof.

### Case 2: the same bipartition class

Now M is real symmetric and orthogonal, with nonzero off-diagonal. Consequently
\[
M=\begin{pmatrix}u&v\\v&-u\end{pmatrix},\qquad
u,v\in\mathbb R,\quad v\ne0,\quad u^2+v^2=1.
\]
It satisfies M²=I and has eigenvalues 1,−1. In particular U(2τ)e_a=e_a and U(2τ)e_b=e_b.

**The actual revival block M is rational.** To see this, let S be the union of the distinct adjacency eigenvalue supports of a and b. (Here support of a consists of λ with E_λ e_a≠0.) The monic polynomial \(f(X)=\prod_{\lambda\in S}(X-\lambda)\) has rational coefficients: it is the minimal monic common annihilator of e_a,e_b under A. Such an annihilator has rational coefficients because its defining finite system of linear equations uses only rational entries \(A^k e_a,A^k e_b\); Gaussian elimination gives a rational solution at the least possible degree, and the spectral theorem identifies this unique monic polynomial as f. This is the standard rational cyclic-support argument, requiring no rational-spectrum assumption on the entire graph.

For λ in S, projecting either periodic basis vector onto the λ-eigenspace gives \(e^{2i\tau\lambda}=1\). Thus \(\lambda=(\pi/\tau)m_\lambda\) with \(m_\lambda\in\mathbb Z\), since τ≠0. The sum \(T=\sum_{\lambda\in S}\lambda^2\) is rational by the coefficients of f (Newton's identity), and is positive: a,b are nonisolated, so \(\|Ae_a\|^2=d(a)>0\). Hence
\[
(\pi/\tau)^2 = {T\over \sum_{\lambda\in S}m_\lambda^2}\in\mathbb Q_{>0}.
\]
Every λ² is therefore rational, in fact an integer as an algebraic integer. Also the phase \(e^{i\tau\lambda}=(-1)^{m_\lambda}\) takes values 1,−1 and depends only on λ², since replacing λ by −λ changes m to −m, preserving parity. Lagrange interpolation over the distinct squared values in S constructs a polynomial q∈Q[X] with \(q(\lambda^2)=e^{i\tau\lambda}\) for all λ∈S. The spectral theorem gives
\[
U(\tau)e_a=q(A^2)e_a,\qquad U(\tau)e_b=q(A^2)e_b.
\]
The right sides are rational coordinate vectors. Therefore M has rational entries, including u,v.

**Unique shortest path forces cospectrality.** Commutation of M with B_k gives
\[
 (A^k)_{aa}-(A^k)_{bb}=\frac{2u}{v}(A^k)_{ab}
 \quad(k=0,1,2,\ldots).
\]
Put γ=2u/v. At the distance ℓ=d_G(a,b), the integer entry \((A^\ell)_{ab}=1\): any walk of length ℓ from a to b is a shortest path, and there is exactly one. The moment identity for k=ℓ now shows γ is an integer.

Moreover \(u^2+v^2=1\) gives \(\gamma^2+4=4/v^2\), so \(\sqrt{\gamma^2+4}=2/|v|\) is rational. Its square is an integer, so it is itself an integer, say h>0. Then
\[
(h-|\gamma|)(h+|\gamma|)=4
\]
has positive integer factors of the same parity. The only such factorization is 2·2; therefore γ=0. The moment identity then gives equality of all two diagonal sequences, as claimed.

Every tree is bipartite and has a unique shortest path between every pair. This proves the exact negative answer. The proof allows PST as a degenerate fractional-revival block; if proper is defined to exclude PST, it applies a fortiori. In case 2, it also shows that any distinct same-part tree vertices exhibiting revival must in fact exhibit PST at that time (u=0, |v|=1); the known classification of adjacency PST on trees (Coutinho–Juliano–Spier, arXiv:2305.10199, JCTB DOI 10.1016/j.jctb.2024.04.004) is independent of this argument. Combining our equal-part reflection conclusion with their theorem, the only same-part tree revival case is PST in P3.

## Broader obstruction and credit

In a general bipartite graph with same-part proper revival but multiple shortest paths, the argument still proves a rational block M. If there are r shortest paths, put \(h=(A^\ell)_{aa}-(A^\ell)_{bb}\in\mathbb Z\), so γ=h/r. Then \(\sqrt{h^2+4r^2}\) must be an integer. Thus a non-cospectral same-part bipartite revival pair requires a nondegenerate integral right triangle with legs |h| and 2r. The unique-path case r=1 makes this impossible. The proof does not forbid examples on graphs having several shortest paths (Godsil–Zhang's own examples do have several paths).

The scalar moment identity used above is the fractionally cospectrality identity from original Theorem 2.5. The rational-block proof via support squares and interpolation is independent; credit the original theory rather than claiming that known identity new. Their own Section 3 excludes tree members of their particular family, while Section 6 explicitly poses the general tree question.

## Prior-art screen (provisional)

Exact title/wording, both noncospectral/non-cospectral, tree adjacency FR, bipartite unique shortest path and rational-block directions checked. 2019 Chan–Coutinho–Tamon–Vinet–Zhan, *Quantum fractional revival on graphs*, https://arxiv.org/abs/1801.09654, treats bipartite FR and paths/cycles; their §7 parity structure is already known and credited. 2021 *Pretty good quantum fractional revival in paths and cycles*, DOI 10.5802/alco.189, analyzes non-symmetric pairs on paths but approximate, not exact. 2021 *Laplacian fractional revival on graphs*, EJC 28(3) P3.22, excludes all but P2/P3 under Laplacian dynamics, different Hamiltonian. 2026 threshold graph Laplacian FR and May 2026 arXiv2605.00518 zero-divisor adjacency FR concern different classes. Modern September 2026 group/state FR papers do not appear to settle this tree problem. Original publisher preview still displays exact questions. Targeted Conjectures.io, Palomar, Left to Solve, TrureTuring and EvidencePress search gave no exact result. December LAIF catalogue should be independently checked before priority claim. No proof of the literal question found in this screen; absence is provisional. No external publication or compiler use.
