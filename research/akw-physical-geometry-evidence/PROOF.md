# The extreme spectra of absolute positive partial transpose under sorting and padding

**Research notebook, 3 December 2026.** Mathematical argument for two related questions at the end of §5.1 of Ahiable, Kothakonda and Winter, [*The geometry of absolute separability and other convex matrix properties from spectrum* (arXiv:2608.03390v2), Theorem 5.13 and the following two paragraphs](https://arxiv.org/html/2608.03390v2#S5.SS1). This note does not settle the absolute-PPT versus absolute-separability problem. The two stated classifications, including the actual bipartite partial-transpose bridge, passed Lean 4.36 with a fresh 27-module replay on 3 December 2026 (only the standard axioms). This is not external peer review or an assertion of priority. Credit for the source questions and forward implication belongs to Ahiable, Kothakonda and Winter; the underlying spectral characterization is Hildebrand’s.

## 1. Definitions and claims

Fix \(2\le m\le n\), \(D=mn\), \(r=\binom m2\), \(s=\binom{m+1}2\). Write \(\mathcal A_{m,n}\) for the set of all probability vectors \(x\in\mathbb R^D\), in arbitrary order, for which the partial transpose of every state of spectrum \(x\) on \(\mathbb C^m\otimes\mathbb C^n\) is positive semidefinite. Put \(\mathcal A^\downarrow_{m,n}=\mathcal A_{m,n}\cap\{x_1\ge\cdots\ge x_D\}\) and define
\[
\tau x=(x_1,\dots,x_r,x_{D+1-s},\dots,x_D),\qquad t(x)=\mathbf1^\top\tau x.
\]
For ordered probabilities \(t(x)>0\). The retained size is \(r+s=m^2\).

**Theorem.**
1. An ordered vector \(x\in\mathcal A^\downarrow_{m,n}\) is extreme in that set if and only if \(\tau x/t(x)\) is extreme in \(\mathcal A^\downarrow_{m,m}\) and
\[
x_i\in\{x_r,x_{D+1-s}\}\quad (r<i\le D-s).
\]
2. The only extreme point gained by intersecting the unordered APPT spectra with the ordered simplex is the uniform vector:
\[
\operatorname{Ext}(\mathcal A^\downarrow_{m,n})=
\{\mathbf1/D\}\ \cup\
\left(\operatorname{Ext}(\mathcal A_{m,n})\cap\{x_1\ge\cdots\ge x_D\}\right).
\]
Consequently the unrestricted extreme spectra in \(m\times n\) are exactly the permutations of the following profiles: take an ordered, nonuniform *unrestricted* extreme spectrum in \(m\times m\); insert \(D-m^2\) values, each equal to its \(r\)-th or its \((r+1)\)-st entry, in sorted order; normalize.

The necessary direction in (1) is AKW Theorem 5.13. They point out the converse follows for \(m=2,3\) from Song and Chen ([arXiv:2409.14347](https://arxiv.org/abs/2409.14347)), but do not obtain the general converse; the assertion of (2) is suggested in the following paragraph. The active-kernel characterization used below is standard spectrahedral geometry and in particular is part of the treatment in AKW §5.1. The contribution of the argument is the two reverse implications, not the APPT test or the previously understood low-dimensional cases.

## 2. The permutational pencil

Let \(e_j\) be the standard vectors of \(\mathbb R^m\). Use a multiset of \(D\) *labelled* slots with symmetric matrices
\[
 M_j=e_je_j^\top,\quad
 M_{jk}^\pm=\pm(e_je_k^\top+e_ke_j^\top)/2\quad(j<k),\quad
 M_\ell^0=0\quad(1\le\ell\le D-m^2).
\]
For a bijection \(\pi\) from positions \(1,\ldots,D\) to slots set \(A_\pi(x)=\sum_i x_iM_{\pi(i)}\). For a probability vector,
\[
 x\in\mathcal A_{m,n}\quad\Longleftrightarrow\quad
 A_\pi(x)\succeq0\quad\hbox{for every }\pi .
\]
This is the permutational form of Hildebrand's theorem (AKW Theorem 4.1). Indeed, for nonnegative Schmidt coefficients \(v\), the eigenvalues of a pure state's partial transpose are the numbers \(v^\top M_\ell v\). The minimum over all orientations of \(x\) is the minimum of the scalar pairing over permutations of these numbers, by spectral rearrangement. Requiring nonnegativity for every pure state tests positivity of each partial transpose. Changing signs or the order of components of \(v\) merely permutes the entire multiset, so all real \(v\) can be used and the PSD test follows. The normalization of \(v\) is immaterial. The set is compact, convex and invariant under all coordinate permutations.

For ordered \(x\), its minimal pairing for a fixed \(v\ge0\) places the largest \(r\) entries on \(r\) nonpositive slots and the smallest \(s\) entries on \(s\) nonnegative slots, taking ties arbitrarily. The remaining slots are zero. Thus membership is equivalent to the APPT property of the normalized truncation, and inserting *any* intermediate coordinates in the appropriate interval preserves it after normalization. This equivalence is not a claim that every filling is extreme.

## 3. Extreme ordered fibres: proof of (1)

For necessity use AKW Theorem 5.13. We prove sufficiency. Suppose \(x=\alpha y+(1-\alpha)z\) with \(0<\alpha<1\), \(y,z\in\mathcal A^\downarrow_{m,n}\). The expression
\[
\frac{\tau x}{t(x)}=
 \frac{\alpha t(y)}{t(x)}\frac{\tau y}{t(y)}
 +\frac{(1-\alpha)t(z)}{t(x)}\frac{\tau z}{t(z)}
\]
is a genuine convex combination. Extremality of the left side gives that both normalized truncations equal it. Write \(y'=t(x)y/t(y)\) and \(z'=t(x)z/t(z)\). Their retained entries coincide with those of \(x\), and their mixture with the two displayed weights is \(x\). Thus every intermediate entry of \(y',z'\) belongs to the same interval \([L,H]\), with \(L=x_{D+1-s}\), \(H=x_r\). Since the corresponding entry of \(x\) is an endpoint, both constituents must equal it. This also works when \(L=H\) or there are no omitted entries. Hence \(x=y'=z'\); restoring probability normalization gives \(x=y=z\).

## 4. No extra sorted vertices: proof of (2)

For positive \(x\in\mathcal A_{m,n}\), the vector space of feasible two-sided chord directions is
\[
T_x=\{h:\mathbf1^\top h=0,\quad A_\pi(h)v=0
\text{ for every }\pi,\ v\in\ker A_\pi(x)\}.
\]
Necessity: if \(x\pm\epsilon h\) are feasible, both PSD matrices at the endpoints give zero quadratic form on each kernel vector of \(A_\pi(x)\). Each therefore annihilates that vector. Sufficiency: when \(A_\pi(h)\) annihilates the kernel, its symmetry restricts the whole perturbation to the support of the PSD matrix, where the unperturbed matrix is positive definite. For each \(\pi\) both signs of a sufficiently small perturbation work; finitely many pencils and strictly positive coordinates give one common \(\epsilon>0\). This also covers identically zero pencils at \(x\), which require zero slope. Extreme points are precisely those admitting no nonzero two-sided chord.

Suppose \(x\) is positive, nonuniform and extreme in the ordered set but not in the unordered set. Choose nonzero \(h\in T_x\). If \(h\) is constant on each equal-coordinate block of \(x\), then the finitely many strict gaps remain ordered under both signs of a small perturbation. This contradicts ordered extremality. Therefore \(h_i\ne h_j\) on an equal-coordinate block \(B\) of size at least two. The stabilizer of \(x\) acts on \(T_x\), by permutation symmetry of the APPT set. Subtracting the image of \(h\) under the transposition \(i,j\) and dividing by \(h_i-h_j\) shows \(e_i-e_j\in T_x\) (here \(e_i\in\mathbb R^D\)); conjugating by the permutations of the block gives the same for every pair of its coordinates.

Fix a permutation \(\pi\) and a real \(v\in\ker A_\pi(x)\). The last fact means that all actions \(M_{\pi(i)}v\), \(i\in B\), equal some common \(w\). We claim \(w=0\). Examine the slot matrices explicitly. A diagonal slot of nonzero quadratic value acts nontrivially on just one nonzero coordinate of \(v\). An off-diagonal slot of nonzero quadratic value acts nontrivially on exactly its two endpoints, both nonzero coordinates of \(v\); the slot on the same pair with opposite sign acts by the opposite vector. Thus every nonzero-quadratic slot has a distinct action, also distinct from any zero-quadratic slot: a zero-quadratic slot with nonzero action is necessarily a mixed edge joining a nonzero coordinate to a zero one and its action is supported entirely on that zero coordinate. Since \(B\) has at least two labels assigned to distinct slots, assuming \(w\ne0\) forces all its labels onto zero-quadratic slots. Take one such mixed edge and its sign partner, both of zero quadratic value, whose actions are \(w,-w\). Bijections among all the zero-quadratic slots permit a reassignment \(\pi'\) placing two distinct labels of \(B\) onto this pair, leaving nonzero-quadratic slots fixed. Then
\(v^\top A_{\pi'}(x)v=v^\top A_\pi(x)v=0\). As \(x\) is unordered APPT, \(A_{\pi'}(x)\succeq0\), so \(v\in\ker A_{\pi'}(x)\). But \(A_{\pi'}(e_i-e_j)v=2w\ne0\) for those two labels, contradicting \(e_i-e_j\in T_x\). This proves the claim for every active \(\pi,v\).

It follows that \(A_\pi(\mathbf1_B)v=0\) on every active kernel. Hence \(h'=\mathbf1_B-|B|x\) belongs to \(T_x\): its trace is zero and the two terms both annihilate every active kernel. It is nonzero, since \(B\) is proper and every coordinate outside \(B\) is positive. It is constant on each block of equal values of \(x\). As before both \(x\pm\epsilon h'\) remain ordered for small \(\epsilon>0\). This contradicts ordered extremality and treats the full-rank case without assumptions on active nullities, spectral degeneracies, or Schmidt rank.

For completeness a rank-deficient ordered APPT profile must be \((1,\ldots,1,0)/(D-1)\), a known fact (cf. Arunachalam, Johnston and Russo, Proposition 1). Indeed, in the rearrangement test use Schmidt coordinates \((1,\delta,0,\ldots)\) for \(0<\delta<1\). With \(x_D=0\), the minimum is \(\delta(x_{D-1}-x_1)+\delta^2 x_{D-2}\). Divide by \(\delta\) and let \(\delta\downarrow0\) to get \(x_1\le x_{D-1}\), proving the assertion. Conversely the flat punctured profile is APPT since, up to scaling, it is \(I-|\psi\rangle\langle\psi|\) and the largest eigenvalue of a pure state's partial transpose is at most one. If this profile is the convex combination of APPT profiles, its zero coordinate must vanish in each; the classification just proved forces them equal. Thus it is already an unrestricted extreme point. Finally the uniform vector is extreme in the ordered simplex because every adjacent difference vanishes and all are nonnegative on that simplex. It is not unrestricted extreme: all of its pencil matrices equal \(I_m/D\), and a sufficiently small nonzero trace-zero perturbation stays strictly feasible in both directions. Any unrestricted extreme that is ordered is automatically extreme in the ordered intersection. This proves (2).

## 5. Consequence for E19 and the remaining obstruction

The asserted classification follows by combining (1) and (2) on the rectangle and the square. An initially uniform square can produce only the uniform rectangle; no unordered extreme is produced that way. Padding an initially nonuniform profile preserves nonuniformity. In particular, for fixed \(m\), the largest possible number of *distinct* coordinates of an unrestricted extreme APPT spectrum is independent of \(n\ge m\). This does not characterize the extreme profiles in \(m\times m\).

By finite-dimensional compact convexity, to show APPT implies absolute separability in \(m\times n\) it is enough, and necessary, to prove separability of every unitary orientation of the padded extreme profiles. If their two boundary values coincide, \(H=L=c\), at most \((r-1)+(s-1)=m^2-2\) eigenvectors have eigenvalue different from \(c\). For any given orientation, the joint Bob Schmidt support of these exceptional eigenvectors has dimension at most \(m(m^2-2)\). On its local orthogonal complement the state is the product scalar \(cI\). Consequently separability of the whole is equivalent to separability of its compression to this Bob support (enlarge that local support to dimension at least \(m\) if necessary). The latter compression is itself APPT, up to a trace normalization: any global unitary acting on the compressed block extends by identity on the complement, and partial transpose preserves Bob block diagonality when taken on Alice. Thus these particular profiles cannot first produce a counterexample at Bob dimension larger than \(m(m^2-2)\).

For \(H>L\), arbitrarily many eigenvectors can live at two *different* plateau values. Discarding both as if they formed a scalar background is invalid. In particular, even absolute separability of an extreme profile on the square does **not by this proof** imply absolute separability of its arbitrary rectangular paddings. Neither the square case nor this orientation-sensitive extension is solved here.

## Adversarial checkpoints

- Normalizing after truncation changes both convex coefficients; using \(\alpha,1-\alpha\) unchanged would not prove (1).
- Use the full finite permutation pencil, not only a convenient restricted family for ordered spectra; reassignment among zero-valued Schmidt slots depends on this symmetry.
- A zero quadratic form need not mean zero action for mixed off-diagonal slots. The sign-partner reassignment is the essential step, also when \(v\) has zero entries.
- PSD of each reassigned pencil is essential to pass from zero quadratic to kernel. The argument does not extend to arbitrary permutation-invariant convex bodies.
- No conclusion about entanglement follows from combinatorial padding alone.

