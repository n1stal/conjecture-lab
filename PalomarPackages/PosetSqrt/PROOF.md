# Square-root induced saturation is sharp for a fixed forbidden family of posets

**Jaime Nistal · AI-assisted mathematics (Codex)**

## 1. The problem and result

A family of subsets of \([n]\) is **induced \(\mathcal P\)-saturated** for a fixed family of finite posets \(\mathcal P\) if it contains no induced copy of any member of \(\mathcal P\), but adding any missing subset creates an induced copy of some member. Let \(\operatorname{sat}^*(n,\mathcal P)\) denote its minimum possible size.

[Freschi, Piga, Sharifzadeh and Treglown, *The induced saturation problem for posets*](https://arxiv.org/html/2207.03974v4), Combinatorial Theory 3(3), 2023, Theorem 3.3, established a general dichotomy: the induced saturation number for a forbidden family is bounded or at least of square-root order. Immediately afterward, in Section 3, they ask whether the stronger single-poset conjecture's \(n+1\) lower-bound alternative extends to families, or whether their square-root lower bound is sharp in order.

**Theorem.** There is a fixed finite forbidden family \(\mathcal P\) of posets, each on at most 45 vertices, such that
\[
 \sqrt n\le \operatorname{sat}^*(n,\mathcal P)\le 8\lfloor\sqrt n\rfloor+2
 \qquad(n\ge9).
\]
In particular the square-root order is sharp, and even the weaker alternative “bounded or linear” is false for forbidden families.

The forbidden family is independent of \(n\). This distinction is essential: choosing a new forbidden family for each size would not settle the question. The theorem does **not** settle the open conjecture for a single forbidden poset.

## 2. The fixed infinite reference order

Let the base labels be
\[
 \mathsf R_i,\quad \mathsf C_i,\quad \mathsf E_i\quad(i\ge0),\qquad \mathsf A.
\]
There are two reference points \(L_a,H_a\) for each base label \(a\). Define a reference relation \(U\) as follows, in addition to equality.

* Among the lower points, the only strict relations are \(L_{\mathsf A}<L_{\mathsf R_0},L_{\mathsf C_0}\).
* Among upper points, take the opposite relations: \(H_{\mathsf R_0},H_{\mathsf C_0}<H_{\mathsf A}\).
* Between lower and upper points on ordinary axes, use \(L_a<H_b\) exactly when the labels have the same axis but different indices, or their axes differ and one is \(\mathsf E\). Thus the row and column axes are mutually incomparable, while the extra axis is connected by all cross lower-to-upper relations.
* The anchor lower point \(p=L_{\mathsf A}\) is below the ordinary row/column upper points with nonzero index and all extra upper points. Dually, \(q=H_{\mathsf A}\) is above the corresponding ordinary lower points. The two anchors are incomparable.
* There are no upper-to-lower relations.

A finite poset has the **unique cover twin property (UCTP)** if for every strict cover relation \(a<b\), there exists a third element comparable with exactly one of \(a,b\).

Define \(\mathcal P\) to consist of all isomorphism types of finite posets with at most 45 elements that have UCTP and do not admit an induced order embedding into \(U\). There are finitely many relation matrices of each bounded size, so this is one fixed finite family. We do not need to enumerate them individually.

## 3. A square-root lower bound

We prove that every \(\mathcal P\)-saturated set family \(\mathcal F\) satisfies
\[
 n\le |\mathcal F|^2.
\]

The key is that every ground-set element \(i\) must be the unique element in a one-sided difference \(A\setminus B\) of two members of \(\mathcal F\).

Suppose no such pair exists. If some member contains \(i\), choose an inclusion-minimal member \(A\) containing \(i\) and set \(X=A\setminus\{i\}\). Then \(X\notin\mathcal F\), because otherwise \(A\setminus X=\{i\}\). For any \(B\in\mathcal F\setminus\{A\}\):

* \(X\subseteq B\) implies \(A\subseteq B\). Indeed, if \(i\notin B\), the former would imply \(A\setminus B=\{i\}\), which was excluded. The converse is immediate.
* \(B\subseteq A\) implies \(B\subseteq X\), because a proper member below \(A\) cannot contain \(i\) by minimality. The converse is immediate.

If no member contains \(i\), choose an inclusion-maximal member \(A\) and let \(X=A\cup\{i\}\). Again \(X\notin\mathcal F\) and the two order comparisons with every other member are unchanged. A saturated family is nonempty for our forbidden family: the empty family with one member adjoined embeds in \(U\).

In either case \(X,A\) are comparable and have the same two order-comparison profiles on all other members of \(\mathcal F\). Adding \(X\) cannot create an induced forbidden poset. If a proposed copy omits \(A\), replace \(X\) with \(A\), preserving the whole order. If it contains both, then \(A,X\) are a cover in the copy with no third point comparable to exactly one, contrary to UCTP. This contradicts saturation.

Therefore for each \(i\) choose a pair \((A_i,B_i)\) with \(A_i\setminus B_i=\{i\}\). Pairs for different elements differ, so the map into \(\mathcal F^2\) is injective. This proves the lower bound. The source's stronger general lower-bound constant is not needed here.

## 4. A grid of size \(O(\sqrt n)\)

Write \(s=\lfloor\sqrt n\rfloor\) and \(r=n-s^2\), so \(0\le r\le2s\). For \(n\ge9\), we have \(s\ge3\). Use the ground set consisting of an \(s\times s\) grid and \(r\) additional distinct elements.

Define the following blocks:

* \(R_i\): the \(i\)-th grid row, for \(0\le i<s\);
* \(C_j\): the \(j\)-th grid column, for \(0\le j<s\);
* \(E_k\): each extra singleton, for \(0\le k<r\);
* \(A=\{(0,0)\}\): a distinguished grid singleton.

Let \(\mathcal F\) consist of these blocks and their complements in the entire ground set. Its size is at most \(4s+2r+2\le8s+2\).

The assignment of each block to its lower reference point and each complement to the corresponding upper point preserves and reflects inclusion. This follows directly from:

* the only proper inclusions between blocks being \(A\subset R_0,C_0\);
* a block being contained in the complement of another exactly when the blocks are disjoint;
* different rows being disjoint, different columns disjoint, every row meeting every column in one grid cell, and extra blocks being disjoint from all grid blocks;
* no complement of a block being contained in a block, since \(s\ge3\).

Consequently \(\mathcal F\) embeds into \(U\) and contains no forbidden poset.

The grid row/column idea is inspired by the source's Example 3.1, which shows sharpness of the singleton-difference counting argument itself. We enrich it with both partitions, their complements, anchors, and extras to obtain saturation for a fixed forbidden family.

## 5. Choosing a bounded witness after adding any missing set

Fix \(X\notin\mathcal F\). We will choose a subfamily \(\mathcal H\subseteq\mathcal F\) such that \(\mathcal H\cup\{X\}\) is forbidden. All selected labels are always paired: both their blocks and complements are used.

Start with the anchor and the first three row and column labels. This gives seven base labels.

For each \(Y\in\{X,X^c\}\), consider the two partitions of the ground set into rows plus extra singletons, and into columns plus extra singletons. In each partition, select up to two distinct blocks meeting \(Y\): select all if there are fewer than two, and otherwise two, prioritizing a grid block if at least one grid block meets \(Y\). This selection has two properties: if any block meets \(Y\), a selected block does, and if a block distinct from a given block meets \(Y\), a selected such block does. Across the two partitions and two choices of \(Y\), at most eight additional labels are selected.

Finally, if \(Y\) is a nonempty proper subset of a grid row, select a column containing a missing cell of that row. It is disjoint from \(Y\). Such a containing row, if any, is unique because rows are disjoint. Do the analogous operation for a column. This adds at most four further labels over both choices of \(Y\).

At most \(7+8+4=19\) base labels are selected. Use \(\mathcal H\) consisting of their blocks and complements. Thus
\[
 |\mathcal H\cup\{X\}|\le39<45.
\]

### 5.1. The new witness has UCTP

First, \(\mathcal H\) itself has UCTP.

* A same-side strict cover must be the anchor-to-row-zero or anchor-to-column-zero relation, or its dual. The other zero-index block is a cover twin.
* A lower-to-upper relation involving the lower or upper anchor is not a cover: one of the zero-index row or column points lies strictly between.
* For a lower-to-upper relation of ordinary points \(L_a<H_b\), choose a basic lower point of a different base from \(a\) below \(H_b\). If \(b\) is a row label, choose among the first three row labels a label distinct from both \(a,b\); for columns similarly; for an extra label, choose a basic row label different from \(a\). It is incomparable with \(L_a\) but comparable with \(H_b\).

Adding \(X\) can only preserve or destroy old covers, and their existing twins still work. It remains to check new covers involving \(X\).

Consider first a selected lower block \(B\).

* If \(B\subsetneq X\), choose a selected set \(C\) strictly above \(B\) which does not contain \(X\). For the anchor, its intersection representation \(A=R_0\cap C_0\) gives one of the two zero-index blocks. For any other lower block, use its row/extra or column/extra partition. Since \(X\) strictly contains \(B\), another block in this partition meets \(X\). The hit selection provides such a different selected block \(D\); put \(C=D^c\). Then \(C\) strictly contains \(B\) and fails to contain \(X\). If \(C\subsetneq X\), the pair was not a cover; equality cannot occur because \(X\notin\mathcal F\). Otherwise \(C\) is incomparable with \(X\), providing the required twin.
* If \(X\subsetneq B\) and \(X=\varnothing\), choose a basic lower block incomparable with \(B\) (one of the nonzero-index basic rows works). This is comparable with \(X\). If \(X\ne\varnothing\), neither the anchor nor an extra singleton can properly contain it. For a row or column, use the selected opposite-partition block \(D\) disjoint from \(X\) supplied by the final step of the selection. Its complement contains \(X\) but is incomparable with \(B\), because the row and column cross in a grid cell.

Cases with an upper block follow by complementation, using the selection for \(X^c\). Thus every cover in \(\mathcal H\cup\{X\}\) has a twin.

### 5.2. The bounded witness cannot embed into \(U\)

Suppose an induced embedding exists. We show first that the restriction to \(\mathcal H\) is rigid in the features that matter.

Every strict three-point chain in \(U\) begins at \(p\) or ends at \(q\). There are two chains above the selected lower anchor with distinct terminal points, using the zero-index row and the first two nonzero-index row complements. If the lower anchor did not map to \(p\), both distinct terminals would have to map to \(q\), violating injectivity. Therefore the lower anchor is fixed. The dual argument fixes the upper anchor.

Each selected ordinary lower point has an ordinary upper neighbor; an upper point of the reference order could have a strict upper neighbor only at \(q\). As \(q\) is already fixed and used, ordinary lower points map to ordinary lower points. Likewise ordinary upper points map to ordinary upper points.

An ordinary extra-axis lower point has only one incomparable ordinary upper point, namely its paired upper point; the same holds dually. Every selected row lower point is incomparable with at least two selected column upper points, and every row upper point is incomparable with at least two column lower points. Hence row points cannot map to the extra axis. The same holds for column points.

Between different nonextra axes there are no lower-to-upper comparabilities. Within a row component, every lower point is below all its upper points except its paired one. Since at least three indices are present, these comparisons force all row points to map to the same nonextra axis: two lower points have a common upper neighbor, and every upper point has a lower neighbor. Similarly all column points map to a single nonextra axis. The two image axes are distinct, since one row lower point is incomparable with two distinct column upper points, whereas within an axis there is only one such nonneighbor.

Every selected extra point has comparisons with both nonextra axes, so it must map to the extra axis. Finally, within each image axis, the lower and upper points of a given selected label must map to the same index because they are incomparable. This is the crucial paired-index constraint.

Now consider the image of \(X\). The anchors are already used, so it is an ordinary lower or upper point. Suppose first it is a lower point.

* If it maps to the row image axis, its index differs from all selected row indices (their lower points are already used). It must therefore be below every selected row upper point. If \(X\) meets the grid, the prioritized row hit selection yields a selected row meeting \(X\); \(X\) is not contained in that row's complement, a contradiction. If \(X\) has no grid point, then it lies below every column complement; this contradicts the mandatory row-to-column incomparability. The column case is symmetric.
* If it maps to the extra axis, the paired-index constraint and cross-axis relations make it lie below every selected ordinary upper point. For nonempty \(X\), the hit selection gives a selected ordinary block meeting \(X\), so its complement does not contain \(X\), contradiction. The empty set is below the lower anchor, whereas an ordinary lower point of \(U\) is not.

If the image of \(X\) is upper, reverse the entire argument by taking complements in the Boolean lattice and switching all lower/upper reference points. The model is self-dual and the selection was made for both \(X\) and \(X^c\). This proves impossibility in every case.

Thus \(\mathcal H\cup\{X\}\) is an at-most-39-element UCTP poset which does not embed in \(U\), so its isomorphism type belongs to the fixed forbidden family. This proves saturation of \(\mathcal F\), and hence the upper bound.

## 6. Consequences and an elementary illustration

The lower and upper bounds are valid for one fixed finite family; together they give square-root growth. Therefore the general result of Freschi et al. for forbidden families cannot have its square-root order replaced by any asymptotically larger universal lower-bound order. In particular there is no bounded-or-linear dichotomy for all forbidden families.

A separate elementary illustration, included in the formalization as `ForkIllustration.lean`, is the family consisting of both dual three-point forks. The set of all singleton subsets is saturated and has size \(n\). A saturated family must distinguish all pairs of ground-set coordinates: cloning a coordinate and adding a comparable order twin would otherwise preserve fork-freeness. This already refutes the exact \(n+1\) extension, but not the bounded-or-linear growth extension. The square-root construction of the main theorem is strictly stronger.

## 7. Formal verification and novelty scope

The selected formal theorem `SatSquare.result` quantifies a fixed finite set of Boolean relation codes before all \(n\) and all saturated families. Every selected code is proved a partial order, and induced containment requires an injective order-preserving and order-reflecting map. It asserts the exact integer inequalities \(n\le |\mathcal F|^2\) and \(|\mathcal F|\le8\operatorname{Nat.sqrt}(n)+2\). The theorem `SatSquare.dichotomy_false` proves directly that no constant bound and no eventual positive linear lower bound exist for this family. All intermediate geometric, order-type, cover, finite coding, and cardinality steps are formalized.

The source's grid example and general lower bound, and the UCTP/separation literature, are credited. A focused search of the original and later induced-saturation literature through December 2, 2026 did not locate a prior affirmative answer to this forbidden-family sharpness question. The newer linearity results for single posets (including the October 2026 Ivan–Jaffe treatment of all four-point posets) concern a different scope. This result is not a claim about resolving the single-poset conjecture. Mechanical verification is not human peer review.
