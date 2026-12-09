# Four-point hyperbolicity is invariant under quantum isomorphism

**Jaime Nistal · Conjecture Lab · AI-assisted research with OpenAI Codex**  
**Released 9 December 2026.** Mathematical proof independently audited twice; novelty is provisional, not externally peer reviewed. Native Lean verification is pending.

## Exact primary question and scope

Amaury Freslon, Paul Meunier and Pegah Pournajafi, *Noncommutative properties of 0-hyperbolic graphs*, arXiv:2504.13808v1 (18 Apr 2025), https://arxiv.org/html/2504.13808v1, introduction lines 66–69 explicitly asks whether two quantum-isomorphic graphs can have distinct Gromov four-point hyperbolicity and, if so, the minimum such values. Section 2.1 lines 88–98 defines graph distance between vertices and
\[
\delta(G)=\tfrac12\max_{w,x,y,z}
\Bigl(\text{largest}-\text{second-largest of }
d(w,x)+d(y,z),\ d(w,y)+d(x,z),\ d(w,z)+d(x,y)\Bigr).
\]
This is the vertex-metric four-point hyperbolicity, not a thin-triangle invariant of a continuous geodesic realization of edges. Definition 2.7 lines 169–174 is quantum isomorphism via an actual magic unitary over a nonzero unital C*-algebra intertwining adjacency.

We answer the entire yes/no question negatively: there are no connected finite graph pairs with different such hyperbolicity. In fact all joint counts of the six labeled distances on ordered quadruples are identical. This implies equality of the entire four-point-defect distribution, not only the maximum. For disconnected graphs the same result holds on finite-distance quadruples (and for any usual componentwise maximum convention); the printed expression with +∞ distances cannot be literally evaluated as ∞−∞, so no undefined convention is needed.

Prior work by Fulton shows preservation of distance in pair products, as cited in the original Lemma 2.8. Mančinska–Roberson, *Quantum isomorphism is equivalent to equality of homomorphism counts from planar graphs*, arXiv:1910.06958, Theorem 7.16, gives the broader planar hom-count framework. The complete weighted K4 argument below is an explicit elementary tensor consequence of basic magic-unitary identities; we also give a separate graph-substitution proof from the prior theorem. We do not claim the general planar theorem as new. Expanded exact author/title/question/metric searches and public-indexed Conjectures.io, TrueTuring, EvidencePress, Palomar, LTS, Hexagon and IsItSolved searches found no exact settlement of the original question. The authors' arXiv source still explicitly asks it. Provisional priority, no filing or compile.

## 1. Distance-indicator matrices intertwine

Let X,Y be finite graphs with a quantum isomorphism U, indexed by y∈V(Y),x∈V(X), so \(U A_X=A_Y U\), U is magic, and its coefficient unital C*-algebra B is nonzero. The graphs have the same order n by summing the row and column sums of U. For every m=0,1,…,n−1, \(U A_X^m=A_Y^m U\). The m=0 identity corresponds to identities on each side.

Using left multiplication by \(u_{a x}\) and right multiplication by \(u_{b y}\) on the (a,y) entry of these equations and the row/column orthogonality gives
\[
\big((A_X^m)_{xy}-(A_Y^m)_{ab}\big)u_{a x}u_{b y}=0.       \tag{1}
\]
For distinct vertices in the same component, their distance is the least positive m with the corresponding walk count positive, and this is at most n−1. The m=0 identity distinguishes equality of vertices. If none of the walk counts are positive for m≤n−1, the distance is +∞. Consequently
\[
d_X(x,y)\ne d_Y(a,b)\quad\Rightarrow\quad u_{a x}u_{b y}=0. \tag{2}
\]
For any label \(\ell\in\{0,\dots,n-1,\infty\}\), let \(D^X_\ell=(1[d_X(x,y)=\ell])_{x,y}\) and similarly for Y. Equation (2) implies exact intertwining
\[
U D^X_\ell=D^Y_\ell U.                                     \tag{3}
\]
For instance, expand the (a,y) entry of each product by using the missing column or row sum: the left side is \(\sum_{x,b}1[d_X(x,y)=\ell]u_{a x}u_{b y}\), the right side the same sum with \(1[d_Y(a,b)=\ell]\); (2) kills every term of their difference in this fixed order.

## 2. The elementary ordered tensor calculus

For each graph Z, let \(H_Z=\mathbb C^{V(Z)}\) with basis e_z. Write \(U^{[k]}\) for the matrix from \(H_X^{\otimes k}\) to \(H_Y^{\otimes k}\) over B whose coefficient at (a_1,…,a_k),(x_1,…,x_k) is the **ordered product**
\[
u_{a_1x_1}u_{a_2x_2}\cdots u_{a_kx_k};
\]
for k=0 use the scalar unit. No interchange of noncommuting factors is assumed.

We use three basic scalar maps: \(\eta_Z:\mathbb C\to H_Z,\,1\mapsto\sum_z e_z\); copy \(\Delta_Z:H_Z\to H_Z^{\otimes2},\,e_z\mapsto e_z\otimes e_z\); and merge \(m_Z:H_Z^{\otimes2}\to H_Z,\,e_z\otimes e_w\mapsto 1[z=w]e_z\). Their intertwining is immediate from the actual magic relations:
- \(U\eta_X=\eta_Y\), \(\eta_Y^*U=\eta_X^*\) from row and column sums;
- \(U^{[2]}\Delta_X=\Delta_Y U\) because \(u_{a x}u_{b x}=\delta_{ab}u_{a x}\);
- \(U m_X=m_Y U^{[2]}\) because \(u_{a x}u_{a y}=\delta_{xy}u_{a x}\).

Call paired scalar maps \(S_X:H_X^{\otimes p}\to H_X^{\otimes q}\) and \(S_Y\) intertwined if \(U^{[q]}S_X=S_Y U^{[p]}\). The just-listed maps, identities and distance matrices in (3) are intertwined. Intertwined maps are closed under composition by substitution, and under **ordered** tensor product: for S on the first p variables and T on the next r variables, expand \(U^{[q+s]}(S_X\otimes T_X)\) as the product of the coefficients of \(U^{[q]}S_X\) followed by those of \(U^{[s]}T_X\). Replace each by its intertwining RHS and move only scalar coefficients to obtain \((S_Y\otimes T_Y)U^{[p+r]}\). This proof permits no tensor flip. In particular iterated copy \(\Delta^{(3)}=(\Delta\otimes1)\Delta\), and iterated merge \(m^{(3)}=m(m\otimes1)\), are intertwined.

## 3. The full six-distance quadruple distribution

Take any six prescribed labels \(\ell_{ij}\) for 1≤i<j≤4. For either graph Z, use shorthand \(D_{ij}=D^Z_{\ell_{ij}}\). Define the scalar by the explicit composition (rightmost map first)
\[
\begin{split}
K_Z={}&\eta_Z^* m_Z^{(3)}
(D_{23}\otimes 1\otimes 1)
(m_Z\otimes 1\otimes 1)\\
&\qquad(1\otimes D_{24}\otimes D_{34}\otimes 1)
(1\otimes\Delta_Z\otimes 1)
(D_{12}\otimes D_{14}\otimes D_{13})\Delta_Z^{(3)}\eta_Z.
\end{split}                                               \tag{4}
\]
These dimensions are successively 0→1→3→3→4→4→3→3→1→0, counting tensor factors. Every map used is an intertwined scalar map under the ordered products above. Therefore their total scalar maps satisfy the intertwining with \(U^{[0]}=1\), giving \(K_X1_B=K_Y1_B\). Because B is nonzero, \(K_X=K_Y\) as numerical scalars.

We check exactly what (4) counts, rather than assume a crossing relation. Starting with \(\eta\), the first triple copy enumerates a common vertex \(x_1\) on three wires. Applying the three distance matrices creates indices for prospective vertices 2,4,3 in that order, with factors \(D_{12}(x_2,x_1)D_{14}(x_4,x_1)D_{13}(x_3,x_1)\). Copying the middle wire duplicates the prospective vertex 4, creating four wires ordered 2,4,4,3. The next two distance matrices convert these middle wires into indices for prospective vertices 2 and 3, with factors \(D_{24}(x'_2,x_4)\) and \(D_{34}(x'_3,x_4)\). The two prospective vertex-2 indices are now adjacent; merge forces \(x'_2=x_2\). The \(D_{23}\) matrix on that merged wire creates another index for vertex 3, with factor \(D_{23}(x''_3,x_2)\). The last triple merge forces the three remaining vertex-3 indices \(x''_3,x'_3,x_3\) to coincide, and \(\eta^*\) sums over their value. All matrices D are symmetric by graph distance. Expanding yields exactly
\[
K_Z=
\sum_{x_1,x_2,x_3,x_4\in V(Z)}
\prod_{1\le i<j\le4}1[d_Z(x_i,x_j)=\ell_{ij}].              \tag{5}
\]
No distinctness of the four vertices is imposed; repeated vertices are allowed in the original hyperbolicity definition, and label 0 handles equality. In particular K_Z is the exact nonnegative integer number of ordered quadruples with this complete labeled distance pattern.

Thus (5) is identical for X,Y for every six-label choice (including label infinity). This is stronger than pairwise distance preservation and does not require a common classical isomorphism, commuting U entries, or finite coefficient algebra. The use of K4 is precisely its planar vertex-4-inside-triangle contraction order, and (4) displays that order with no tensor crossings.

## 4. Hyperbolicity endpoint

For connected nonempty graphs all distance labels are finite. For each six-tuple of labels, form the three sums \(\ell_{12}+\ell_{34}\), \(\ell_{13}+\ell_{24}\), \(\ell_{14}+\ell_{23}\). The original four-point defect is their largest value minus their second-largest, a deterministic function of the six labels. Equal pattern counts therefore imply that every defect occurs equally often on ordered quadruples of X and Y, hence their largest occurring defect is identical. Dividing by two proves
\[
\boxed{\delta(X)=\delta(Y).}
\]
This includes single-vertex graphs with defect 0. It also proves equality of every statistic of the entire four-point distance distribution, including counts at each defect, and works for any finite metric spaces with a magic isometry preserving distance-indicator matrices as in (2)–(3).

For arbitrary finite graphs the stronger pattern statement (5) already includes all infinite distance labels. Connectedness is itself invariant because the existence of an unordered pair of infinite distance can be encoded in the corresponding counts; any componentwise maximum convention for hyperbolicity, namely the maximum defect over all quadruples lying in a common connected component, is invariant for the same reason using only finite labels. Alternatively the original paper's Lemma 6.1 (and its underlying component theorem) gives a component-by-component quantum isomorphism matching, so the multiset of individual component hyperbolicities is unchanged. This handles any standard meaningful disconnected version but does not assign a value to the undefined ∞−∞ expression.

## 5. Independent proof from planar graph homomorphism theorem (credited prior tool)

The same pattern-count equality can be deduced from Mančinska–Roberson Theorem 7.16, which says quantum-isomorphic graphs in the commuting-operator sense admit equal homomorphism counts from every ordinary planar graph. This encompasses Definition 2.7 by the known equivalence of magic C*-isomorphism and quantum commuting isomorphism (Lupini–Mančinska–Roberson 2020 Thm4.4).

For completeness the reduction to ordinary planar uncolored test graphs is exact, not an assumption about colored versions of that theorem. Fix common graph order n. For each m=0,…,n−1 choose a real interpolation polynomial f_m on the integer range \(0,\dots,n^m\) that is 0 at zero and 1 at each positive integer. These values include every walk count \((A_Z^m)_{xy}\) (m=0: counts 0 or1; higher m count at most n^m walks). The finite-distance indicator for label ℓ is the entrywise polynomial
\[
D_\ell(x,y)= f_\ell((A_Z^\ell)_{xy})
\prod_{m<\ell}\left(1-f_m((A_Z^m)_{xy})\right),
\]
and the infinity indicator is the product of those complements over all m≤n−1. Expand all six factors in (5) into a finite linear combination of monomials in the walk counts for their respective edges of K4.

Each entrywise power \(((A_Z^m)_{xy})^r\) for m≥1 counts extensions of endpoints x,y to r independent length-m paths between them with disjoint formal internal vertices. Thus a monomial corresponds to the homomorphism count of a graph built from the planar K4 by replacing each edge by a bundle of internally disjoint paths, allowing zero paths, preserving planarity by drawing each bundle in a narrow band around that edge. A factor \((A_Z^0)_{xy}=\delta_{xy}\) imposes equality of endpoints, so contract the corresponding original K4 edge (retain its band as an edge until contraction even when no positive-length path factor is present). Several such constraints impose the equality equivalence relation and contractions realize it exactly. If resulting edges repeat, identify duplicates since target adjacency is 0/1; loops force zero for our loopless targets. Isolated vertices remain because their free labels are counted in the sum. All remaining graphs are finite ordinary planar graphs; each term is therefore a known preserved hom count. This independently gives precisely (5).

The new endpoint is full negative answer to the authors' hyperbolicity question, with stronger exact distribution invariance. The prior planar hom-count theorem and its consequences are explicitly credited, not claimed. The direct tensor proof needs no external graph-hom-count theorem beyond its own elementary identities. Native Lean verification is pending.

Additional novelty checks: arXiv abs page has only v1 April 18, 2025, no journal reference displayed. LAIF arXiv:2612.01141v1 full HTML contains neither 'hyperbolicity' nor 'Freslon'. Public-indexed exact searches through Hexagon, EulerSolve, IsItSolved, Conjectures.io and Palomar showed no matching full settlement. Prior theorem directly implies the result once the weighted K4 expansion is observed; this is explicitly credited and not claimed as new general theory.