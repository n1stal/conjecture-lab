# Exact abelian Cayley hosts for square grids

**Jaime Nistal, with OpenAI Codex (AI research and formalization).**

## Statement and scope

For a finite graph \(G\), let \(\eta(G)\) be the minimum order of a finite abelian group whose Cayley graph contains \(G\) as an induced subgraph. Fokam Souop and Bitjoka ask in [Problem 6, Section 9](https://arxiv.org/html/2611.38607v1#S9) whether
\[
\eta(P_r\square P_r)=r(r+2)\qquad(r\ge3).
\]
Their Proposition 4.4 gives the construction for every \(r\ge3\), and their prior computations settle \(r=3,4\) (see also the authors' [certificate deposit](https://doi.org/10.5281/zenodo.24457627)). The proof below resolves **every remaining case \(r\ge5\)**. In combination with those earlier cases, it gives an affirmative answer to Problem 6 for all \(r\ge3\). The Lean theorem proves the entire previously open range, including the explicit upper construction. We credit the already-established \(r=3,4\) cases, rather than claiming to have independently formalized their certificates.

The grid vertex set is \(V=\{0,\ldots,r-1\}^2\). Assume it is embedded injectively by \(f:V\to\Gamma\) in a finite abelian Cayley graph with connection set \(S=-S\), \(0\notin S\). Two vertices are adjacent **if and only if** their image difference belongs to \(S\). This is exactly the source's model; no cyclicity, connectedness or generating-set hypothesis is imposed on the host. The Lean model uses a total function on integer pairs, but restricts all its hypotheses to V; any ordinary embedding on V extends to such a function by assigning 0 elsewhere. Conversely restriction recovers the original embedding. The choice of image difference sign is immaterial because S=-S.

## 1. Degree counting

Write \(N=|\Gamma|\) and \(d=|S|\). An interior grid vertex has four neighbours, hence \(d\ge4\). The grid has \(4r(r-1)\) ordered edges. The \(r^2d\) ordered host edges beginning at grid vertices split into internal and exterior edges. Since at most \(d(N-r^2)\) such edges end outside, we obtain
\[
2r^2d\le Nd+4r(r-1).
\]
This is the operative Erdős–Kelly condition (source Lemma 2.5(i)); it is re-proved in Lean by finite-set injections. If \(d\ge5\) and \(r\ge6\), it implies
\[
N\ge 2r^2-\frac{4r(r-1)}d\ge \frac{6r^2+4r}5\ge r(r+2).
\]
In particular \(r=6\) needs no further degree-five case, since the bound already equals the desired minimum. If \(r=5\), the condition yields \(N\ge35\) for \(d\ge6\), and \(N\ge34\) for \(d=5\). It remains to treat degree four and the sole remaining pair \(d=5,N=34\) when \(r=5\).

## 2. Degree-four affine rigidity

Assume \(d=4\) and \(r\ge5\). At each interior grid vertex \(v\), the four neighbour differences are distinct and exhaust \(S\). Choose the vertex \(c=(2,2)\), whose four neighbours are interior.

Let \(x=f(c+e_i)-f(c)\) and \(y=f(c+e_j)-f(c)\) be two distinct generators, where \(e_i,e_j\) are distinct unit grid directions. The image \(f(c)+x+y\) is adjacent to both \(f(c+e_i)\) and \(f(c+e_j)\). Saturation of those interior vertices ensures it has a preimage in the grid. If the directions are opposite, the only common grid neighbour is \(c\), so \(x+y=0\). Thus geometric opposite directions have opposite generators, and the four generators form two inverse pairs without involutions.

For two nonopposite directions, the common grid neighbour besides the centre is unique. In fact the centre argument shows there can be no nonzero common target of distinct generators other than their sum: any such target would have a grid preimage by saturation, and by the unique noncentral common-neighbour property it must coincide with their sum. This assertion concerns differences in the host, so it translates throughout the group.

Accordingly, on every elementary grid square, the opposite corner must be the sum of the two adjacent displacements. This proves the parallelogram identity. At three consecutive bottom-row vertices, let the central vertex be v, the two horizontal neighbour differences be s and t, and the inward neighbour difference be a'. These three generators are distinct by injectivity. The two squares immediately above give diagonally opposite labels f(v)+s+a' and f(v)+t+a'. Injectivity implies s+a' and t+a' are nonzero. Thus neither s nor t is -a'; as S consists of two inverse pairs, the two must be inverse to each other. The horizontal steps therefore agree on the bottom row. The square identities propagate equality of horizontal steps across rows. Exchanging coordinates proves that vertical steps agree. The precise intermediate proofs are in GridAffine.lean, in particular the lemmas common_nonzero_eq_sum, parallelogram, opposite_of_three, square_eq, bottom_hdiff, horizontal_step and vertical_step.

Consequently, with \(a=f(1,0)-f(0,0)\) and \(b=f(0,1)-f(0,0)\),
\[
f(i,j)=f(0,0)+ia+jb
\]
throughout the grid. Affineness is proved, not assumed.

## 3. Halo counting

Extend the affine expression to all integer pairs. We first show
\[
ua+vb=0,\quad -r\le u,v\le r,\quad
\bigl(|u|<r\text{ or }|v|<r\bigr)
\ \Longrightarrow\ u=v=0.
\]
When both coordinates have absolute value below \(r\), realize \((u,v)\) as the difference of two grid vertices and use injectivity. Otherwise one coordinate is \(\pm r\) and the other has absolute value less than \(r\). Reduce the extreme coordinate by one toward zero. The resulting difference can be realized between grid vertices and its label is one of \(\pm a,\pm b\in S\). Inducedness forces it to be a unit grid direction, impossible because \(r-1>1\). This proves the assertion.

Consider four exterior strips:
\[
H_L=\{(-1,j):0\le j<r\},\quad H_R=\{(r,j):0\le j<r\},\quad
H_B=\{(i,-1):0\le i<r\},\quad H_T=\{(i,r):0\le i<r\}.
\]
No halo label equals a grid label: the difference obeys the forbidden-relation lemma and is nonzero. Each strip has \(r\) distinct labels. For perpendicular strips, a common label requires coordinate differences of absolute value exactly \(r\) in **both** coordinates. Thus perpendicular-strip collisions are possible only at the diagonally opposing extreme endpoints. For example a collision of \(H_L\) and \(H_B\) requires \((-1,r-1)\) and \((r-1,-1)\), whereas a collision of \(H_L\) and \(H_T\) requires \((-1,0)\) and \((r-1,r)\).

No label can occur on three strips: three distinct strips contain an opposing parallel pair and a perpendicular strip, and the two perpendicular collision requirements force the point on that last strip to lie at both its different endpoints. Hence each of the \(4r\) halo positions contributes to a fibre of size at most two. There are at least \(2r\) distinct halo labels off the grid, giving \(N\ge r^2+2r\). GridHalo.lean verifies the fibre counting.

## 4. The remaining \(5\times5\) case

Suppose \(r=5,d=5,N=34\). Any abelian group of order 34 is cyclic: Cauchy's theorem supplies elements of orders 2 and 17, whose sum has order 34. Identify the host with \(\mathbb Z_{34}\).

Its symmetric five-element connection set not containing zero necessarily is
\[
S=\{17,a,-a,b,-b\},\qquad 1\le a<b\le16.
\]
Negation pairs the non-involutory residues. There are 120 such pairs. Multiplication by units modulo 34 gives 16 orbit representatives:

(1,2), (1,3), (1,4), (1,5), (1,6), (1,8), (1,9), (1,10), (1,12), (1,13), (1,14), (1,16), (2,4), (2,6), (2,8), (2,10).

The finite table in GridNormalize.lean maps every pair to one representative. Lean verifies that the multiplier is coprime to 34 and has exactly the claimed effect on all 34 residues, then transports any embedding by the corresponding additive automorphism.

For each representative, use this exhaustive backtracking:

1. Translate the image to put the central vertex \((2,2)\) at residue 0.
2. Enumerate the other vertices in nondecreasing Manhattan distance from the centre (the exact list is defined in GridCheck.lean).
3. If a previously assigned neighbouring vertex has label \(z\), enumerate the five candidate residues in \(z+S\); otherwise enumerate all 34 residues.
4. Retain a candidate only when it differs from every earlier label and its difference from every earlier label lies in \(S\) **if and only if** the corresponding vertices are grid neighbours.
5. Continue recursively; success is a completed assignment to all 25 vertices.

Completeness is proved by induction on the list of unassigned vertices: in any valid embedding, the next label belongs to the candidate list, satisfies every compatibility check and leaves a valid extension. The bridge from an actual induced cyclic-host embedding establishes these hypotheses and verifies that the residue arithmetic agrees with the group difference. Each of the 16 concrete searches evaluates to false, proved by Lean's kernel using decide, not native_decide. No auxiliary computational axiom is used. Thus no degree-five order-34 host exists, and Section 1 covers all other degrees and sizes when \(r=5\).

## 5. Sharpness and conclusion

The source's upper construction is reverified in Lean. Put \(N=r(r+2)\), \(\Gamma=\mathbb Z_N\), \(S=\{\pm1,\pm(r+1)\}\), and \(f(i,j)=i+(r+1)j\pmod N\). Integer labels are distinct and have range width \(r^2+r-2<N\). Their differences \(u+(r+1)v\), where \(|u|,|v|\le r-1\), have absolute value at most \(N-(r+2)\). Thus coincidence modulo \(N\) with a member of \(S\) is actual integer equality. The bounds on \(u,v\) force exactly the four unit directions. Therefore the embedding is induced and the host has order \(N\).

Sections 1–4 establish the matching lower bound for arbitrary finite abelian hosts throughout \(r\ge5\); Section 5 realizes it. The source's earlier \(r=3,4\) computations finish the two already-known cases. Problem 6 is answered affirmatively.

## Formal verification

The selected Lean declaration GridCayley.square_grid_minimum proves the universal lower bound and existence of an induced embedding of the specified size for all \(r\ge5\). It uses pinned Lean 4.36.0 and Mathlib. The Challenge contains the exact graph/group model and theorem signature. The solution depends only on the standard axioms propext, Classical.choice and Quot.sound; no sorry or additional axiom occurs. The 16 finite checks are split into separate modules only to bound checking memory; no correctness is delegated to an unverified external script.
