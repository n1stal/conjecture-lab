# Positivity and a combinatorial model of q-hit numbers for arbitrary boards

**Result.** Lewis and Morales's Conjecture 6.3 is true. Their explicit cardinality Question 6.1 also has an affirmative answer by a canonical family of finite decorated quotient flags. More generally, the same coefficient positivity holds when the permitted entries in each row are replaced by an arbitrary linear subspace of a finite vector space.

## 1. Statement and normalization

Joel Brewster Lewis and Alejandro H. Morales, *Rook theory of the finite general linear group*, arXiv:1707.08192v2, Definition 3.1 and Conjecture 6.3 (printed pp. 7, 23), ask whether every q-hit number of every rectangular board is nonnegative. Fix a finite field \(K\) of cardinality \(q\), a board \(B\subseteq[m]\times[n]\), and \(m\le n\). Write \(m_r(B,q)\) for the number of rank-r \(m\times n\) matrices over \(K\) whose entries outside \(B\) vanish. The source defines
\[
 P(B,q,t)=q^{\binom m2}\sum_{r=0}^m
 \frac{m_r(B,q)}{(q-1)^r}\frac{[n-r]_q!}{[n-m]_q!}(-1)^r(t;q^{-1})_r,
\]
where \([a]_q=(q^a-1)/(q-1)\) and \((t;q^{-1})_r=\prod_{j=0}^{r-1}(1-t/q^j)\). Its coefficients are the q-hit numbers. Our proof handles the precise rectangular formula, not a different q-rook polynomial.

For a finite-dimensional \(K\)-space \(V\) of dimension \(n\), define
\[
 w_r^n(t)=\prod_{j=0}^{r-1}\frac{t-q^j}{q^n-q^j}.
\]
If \(U_1,\ldots,U_m\) are arbitrary subspaces of \(V\), put
\[
 Q_V(U_1,\ldots,U_m;t)=\sum_{a_i\in U_i}w_{\dim\langle a_1,\ldots,a_m\rangle}^n(t).
\]
All denominators are positive since the ranks are at most \(m\le n\).

For the board, take each \(U_i=\{a\in K^n:a_j=0\text{ for }(i,j)\notin B\}\). Its row tuples are precisely the supported matrices, and their span rank equals matrix rank. Separating q-power factors in the source expression gives
\[
 P(B,q,t)=\frac{\prod_{j=0}^{m-1}(q^n-q^j)}{(q-1)^m}\,Q_{K^n}(U_1,\ldots,U_m;t). \tag{1}
\]
Indeed, the summand indexed by r becomes \((q-1)^{-m}m_r(B,q)\prod_{j=r}^{m-1}(q^n-q^j)\prod_{j<r}(t-q^j)\). This uses \(\sum_{j=r}^{m-1}j=\binom m2-\binom r2\) and the q-factorial ratio. Thus it suffices to prove coefficient nonnegativity of Q, and we will prove it for all choices of the subspaces.

## 2. Quotients and the averaging identity

Proceed by induction on m. For m=0, the empty row tuple gives Q=1. Suppose m>0, so n>0. Let \(Q_{\rm rest}\) be the polynomial obtained by deleting the first subspace \(U_1\).

For each nonzero \(v\in V\), set \(L=Kv\) and \(\overline V=V/L\), which has dimension n-1. Denote the images of the remaining subspaces by \(\overline U_i\) for i=2,...,m, and put
\[
 G_v(t)=\sum_{a_i\in U_i,\ i\ge2}w_{\dim\langle\overline a_2,\ldots,\overline a_m\rangle}^{n-1}(t/q).
\]
Every tuple of elements of the image subspaces has the same positive number \(c_v\) of preimages: the product of the cardinalities of the kernels of the restricted quotient maps \(U_i\to\overline U_i\). Consequently,
\[
 G_v(t)=c_vQ_{\overline V}(\overline U_2,\ldots,\overline U_m;t/q).
\]
Because m-1≤n-1, the induction hypothesis says that G_v has nonnegative coefficients.

Now fix one rest tuple a and let \(S=\langle a_2,\ldots,a_m\rangle\), of rank \(r\le m-1<n\). The rank of its image in \(V/Kv\) is r-1 if \(v\in S\setminus\{0\}\), and r otherwise. Direct factorization gives
\[
 w_1^n(t)w_k^{n-1}(t/q)=w_{k+1}^n(t).
\]
There are \(q^r-1\) nonzero vectors in S and \(q^n-q^r\) vectors outside S. Multiplying the sum of quotient weights for this tuple by \(w_1^n\) therefore gives
\[
 (q^r-1)w_r^n+(q^n-q^r)w_{r+1}^n
 = (t-1)w_r^n=(q^n-1)w_1^nw_r^n.
\]
The formula includes r=0: the first term then vanishes, and there is no negative-index weight. Cancel the nonzero polynomial \(w_1^n\) and sum over all rest tuples. We obtain the crucial averaging identity
\[
 \sum_{v\ne0}G_v(t)=(q^n-1)Q_{\rm rest}(t). \tag{2}
\]

## 3. Nonnegative recursion

For full row tuples, a zero first row contributes \(Q_{\rm rest}\). A nonzero first row \(v\in U_1\) adds the rank of its own one-dimensional span to the rank of the rest tuple's quotient image. Its contribution is therefore \(w_1^n(t)G_v(t)\). Hence
\[
 Q_V(U_1,\ldots,U_m;t)=Q_{\rm rest}(t)+w_1^n(t)\sum_{v\in U_1\setminus\{0\}}G_v(t).
\]
By (2) and \((q^n-1)w_1^n=t-1\), this becomes
\[
 (q^n-1)Q_V(U_1,\ldots,U_m;t)
 =\sum_{\substack{v\ne0\\v\notin U_1}}G_v(t)
   +t\sum_{v\in U_1\setminus\{0\}}G_v(t). \tag{3}
\]
The right-hand side has only nonnegative coefficients by induction. Division by the positive constant \(q^n-1\) preserves coefficient signs. This proves the general row-subspace theorem. Equation (1) proves Conjecture 6.3 for every board, every rectangular dimension, every rank, and every finite field.

The proof neither assumes the NE/Ferrers property nor relies on checking finitely many boards.


## 4. A positive projective-line recurrence

There is also a stronger recursion for the literal q-hit normalization. Set
\[H_V(U_1,\ldots,U_m;t)=C_{m,n}Q_V(U_1,\ldots,U_m;t),\qquad C_{m,n}=\frac{\prod_{j<m}(q^n-q^j)}{(q-1)^m}.\]
The quotient polynomial \(G_v\) depends only on the line \(L=Kv\). The kernel of each restricted quotient map has q elements if \(L\subseteq U_i\), and one otherwise. Write \(e_L=|\{i\ge2:L\subseteq U_i\}|\) and \(\delta_L=1_{L\subseteq U_1}\). Grouping (3) in projective lines, each containing q−1 nonzero vectors, and using
\[C_{m,n}(q-1)=(q^n-1)q^{m-1}C_{m-1,n-1}\]
gives the exact positive recurrence
\[H_V(U_1,\ldots,U_m;t)=\sum_{L\in\mathbb P(V)}q^{m-1+e_L}t^{\delta_L}H_{V/L}(\overline U_2,\ldots,\overline U_m;t/q).\]
The q-hit coefficients therefore have an explicit positive sum interpretation over chains of quotient lines. Each contribution is a nonnegative integral power of q: at a step with m rows the degree of the quotient polynomial is at most m−1. This also explains the nonnegativity structurally. We do not identify these histories with a partition of the full-rank matrices or claim the original Question 6.1 in its stronger interpretation.

The exact line recurrence, kernel cardinality, grouping over projective lines, and equality to the original board polynomial are checked respectively in `QHitLineHistory`, `QHitFiberPower`, `QHitLineGroup`, and `QHitHistorySource`.


## 5. The explicit finite sets requested by Question 6.1

Question 6.1 asks for a combinatorially meaningful set of cardinality equal to the q-hit number. We make the projective-line recursion an explicit unweighted set. For a tuple of row subspaces \(\mathbf U=(U_1,\ldots,U_m)\) and a hit index \(i\ge0\), let \(\mathcal S(\mathbf U;i)\) have the following recursive definition.

- For \(m=0\), it has exactly one element (the empty history) when \(i=0\), and no elements otherwise.
- For \(m>0\), first choose a one-dimensional subspace \(L\subseteq V\). Put \(\delta=1_{L\subseteq U_1}\), \(e=|\{j\ge2:L\subseteq U_j\}|\), and \(j=i-\delta\). This choice is allowed only if \(i\ge\delta\) and \(j\le m-1\).
- Next choose a decorated history in \(\mathcal S((\overline U_2,\ldots,\overline U_m);j)\) in \(V/L\), and a field-element tuple in \(K^{m-1-j+e}\).

These are literal tuples of projective lines and field elements, with recursively determined quotient subspaces, and do not depend on a precomputed q-hit number. Their depth is m. Invalid ranks give empty sets; in the formal definition the redundant bound \(j\le m-1\) is automatic because the shorter history set is empty above that index. The natural number exponent \(m-1-j+e\) is nonnegative on all contributing branches.

By induction on m, the number of such histories in each branch equals the corresponding coefficient from the projective-line recurrence: the factor \(q^{m-1+e}\) contributes exactly the decoration cardinality \(q^{m-1+e-j}\) after the substitution \(t/q\). Summing over L therefore yields
\[
 |\mathcal S(\mathbf U;i)|=[t^i]H_V(\mathbf U;t).
\]
For a board B take the row-coordinate subspaces of Section 1. This is a canonical finite-set interpretation of every source q-hit number, answering the literal cardinality question. The paper also suggests obtaining such a set by partitioning full-rank matrices; that additional stronger suggestion is not claimed here.

The Lean definition `HitHistory` is direct natural recursion on m, not a set of the form `Fin H_i` whose size is defined from the desired answer. The four files `QHitHistorySet`, `QHitHistoryCard`, `QHitHistoryCoefficient`, and `QHitHistoryFinal` prove the actual finite cardinality identity. The selected theorem `QHit.lewis_morales_question_6_1` states finiteness and exact rational equality to the natural cardinality.

## 6. Exact formal proof

The selected Lean theorem `QHit.lewis_morales_conjecture_6_3` has arbitrary finite field \(K\), arbitrary natural dimensions m≤n, arbitrary finite board \(B\), and all coefficient indices. Its polynomial `boardHit` is precisely Definition 3.1, using `Matrix.rank` and finite cardinalities of matrices with prescribed support, q-factorials, and the literal q-Pochhammer product.

The stronger checked theorem is `QHit.rowPoly_nonnegative`, over every finite vector space and every admissible list of arbitrary row submodules. The quotient dimensions, uniform tuple fiber count, span cardinalities, averaging, and normalization are proved in the dependency modules. No external unformalized theorem about q-hit counts is assumed.

## 7. Prior work and provenance

Source: [Lewis–Morales, arXiv:1707.08192v2](https://arxiv.org/pdf/1707.08192v2), Definition 3.1, (3.2), Conjecture 6.3. Their Remark 6.2 gives an earlier interpretation of evaluations at powers of q that does not prove coefficientwise positivity. Ferrers-board interpretations by Garsia–Remmel and Haglund are also earlier special cases. The present proof uses the exact averaging over one-dimensional quotients to obtain a nonnegative recurrence, extending beyond those board classes.

The independent prior-work check (2 December 2026) located [Jeffrey Chen and Jesse Selover, ECA 6:3 (2026), Article S2R22](https://ecajournal.kms-ks.org/Volume2026/ECA2026_S2A22.pdf), also arXiv:2504.09300. They identify Conjecture 6.3 as unresolved and prove low-order shifted-polynomial residue positivity, not this pointwise assertion for all boards. [Morales's conjectures page](https://sites.google.com/view/ahmorales/research/conjectures) still lists the general q-hit assertion as open. No other full resolution was located in focused exact-name and formula searches.

The conjecture is credited to Lewis and Morales. The proof was developed using AI assistance under Jaime Nistal's research direction and formally checked; no human peer review or author endorsement is represented.
