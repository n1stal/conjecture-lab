# Exactly when the full generalized pancake gap equals the color-position gap

**Jaime Nistal**, with OpenAI Codex.

## Theorem and source conventions

For integers $m,n\ge2$, let (P(m,n)) be the colored-permutation Cayley graph with prefix reversals of length $1,\ldots,n$, adding (+1) or (-1) modulo $m$ to every color moved. For $m=2$ the two directions coincide, so use one distinct generator. Let (S(m,n)) be its weighted equitable quotient recording the color and position of one marked label, with multiplicities of fixed moves (loops) retained. Write $\psi_{m,n}$ and $\beta_{m,n}$ for the unnormalized Laplacian gaps of the full graph and the quotient. Then

$$
\boxed{\psi_{m,n}=\beta_{m,n}\iff (2\le m\le5)\quad\text{or}\quad(m=6,\ n\ge7).}
$$

This is the entire [Blanco Conjecture 5.1, arXiv:2608.15398v2, p. 23](https://arxiv.org/pdf/2608.15398v2), with $m,n\ge2$ as in the source. Qiyuan (Alex) Gu's earlier $m=6,n=2$ strict example and numerical work form the basis of the conjecture and are credited. We do not claim novelty for the earlier Greaves–Zhu conjecture's disproof.

In the proof, divide the unnormalized forms by $q_m=1$ for $m=2$, $q_m=2$ otherwise. Thus we average the color directions but sum the prefix lengths. The source's normalized Laplacian additionally divides by $n$; neither common factor changes equality or strict inequality. For zero-based positions the quotient action is exactly the source's $p\mapsto i+1-p$ in one-based positions. All operators below are finite Hermitian matrices with the constant vector in the kernel; the gap is the infimum over nonzero mean-zero vectors. This is the second eigenvalue counted with multiplicity. The source graph is connected (as noted in the source), and the correspondence does not postulate an unrelated spectral surrogate.

## 1. Exact Fourier decomposition

Represent a deck by a permutation and a color attached to each label. Fourier transform independently in the label colors. Fix a charge vector $r\in(\mathbb Z/m)^n$. In this sector the form is
$$
 E_r(f)=\sum_{\pi,k}\left(|f(\pi)|^2-c_r(\pi,k)\operatorname{Re}(\overline{f(\pi)}f(R_k\pi))\right),
 \quad c_r(\pi,k)=\cos\frac{2\pi}{m}\sum_{i\le k}r_{\pi_i}.
$$
Here $R_k$ reverses the first $k$ labels. The coefficient is unchanged under $R_k$. Each term has a potential contribution (1-|c_r|), with the remaining contribution the nonnegative signed squared difference. The zero charge sector is the ordinary unsigned reversal problem (gap one). Nonzero charge sectors automatically have mean zero on colored decks.

For a single marked label the position-coordinate matrix, indexed in reversed order, is $B_n(c)=D-cH$, where $D=\mathrm{diag}(1,\ldots,n)$ and $H_{ij}=1_{i+j\ge n+1}$, $c=\cos(2\pi j/m)$. The unsigned block on mean-zero has gap at least one. The zero-color block cannot undercut any nonzero-color least eigenvalue below one. In the equality cases below a nonzero-color natural eigenvector realizes the minimum; in the strict cases a lower comparison for all nonzero-color blocks and the zero-color bound one suffice. Concavity in $c$ reduces the lower bound to the two extreme nonzero-color cosine values. The full graph gap never exceeds the quotient gap because a function on the quotient pulls back with constant fibre size and equal Rayleigh quotient.

Here is a direct justification of the ordinary unsigned lower bound. For a fixed label its position matrix is $D-H$. Its quadratic form contains the unit star from the last reversed index to every other index, which already has gap one on the mean-zero subspace. Suppose a mean-zero eigenvector of the full unsigned operator had eigenvalue below one. Every label-position subspace is invariant, and its mean-zero part has gap at least one, so the eigenvector is orthogonal to each such subspace (including constants). In particular it has zero mean on each fibre with a prescribed bottom label. Dropping the full-length reversal leaves copies of the ordinary graph on one fewer label, indexed by these bottom fibres. Applying the induction hypothesis on every fibre and summing gives energy at least the squared norm, contradiction. The base of a one-label deck is immediate. This proves the ordinary gap lower bound without a representation-theoretic assumption.

## 2. Signed bond compression: $m=2$

Write signed decks as sequences $a_1,\ldots,a_n$ of distinct absolute labels. Define each internal bond as the oriented pair modulo $(a,b)\sim(-b,-a)$, and the bottom bond by the signed last label with a sentinel. Each deck contains $n$ bonds. A burnt reversal of length $k$ changes exactly the corresponding cut bond and preserves the other (n-1). For an internal bond, merge its two oriented labels into one signed superlabel. For the bottom bond delete the last fixed signed label. Both compressions identify the retaining-edge fibre with a full burnt pancake graph on (n-1) letters, exactly preserving the remaining generator incidences. Thus if $f$ has zero mean on each bond fibre,
$$
 (n-1)E_n(f)\ge n b_{n-1}\|f\|^2,
 \qquad b_j=\lambda_{\min}(D_j+H_j).
$$
More generally, each fibre has its own conditional mean correction. The elementary natural-block estimates give $n b_{n-1}\ge(n-1)b_n$, $b_n\ge1/2$, and $b_n\ge3/4$ for $n\ge5$.

For one charged label $x$ at position $p$, the ordinary marked-position subspace is invariant, with matrix (D+H). For each neutral label $y$ at position $q\ne p$, the map
$$
 T_yz(p,q)=-z_{n+1-\min(p,q)}+\mathrm{sgn}(p-q)z_{|p-q|}
$$
intertwines the actual signed reversal operator with (D+H), by summing the prefix lengths. Its image therefore has energy at least $b_n$. The span of these images and the marked-position subspace contains every Fourier-projected bond indicator: internal projected indicators are multiples of $T_ye_1$; bottom ones are supported at $p=n$. All other indicators project to zero by cancellation of a freely varying color. On the orthogonal complement the preceding fibre inequality applies. This proves the entire single-charge sector.

For two charged labels, the only nonzero projected bond indicators are multiples of the adjacency indicator $f=1_{b-a=1}$, for marked positions $a<b$. Let $g=1_{a=1}$. On the actual unordered-position signed sector the prefix count gives $Lf=f+g\$ and $Lg=ng\$. The span of $f,g$ is invariant and has eigenvalues $1,n$. Its complement has all bond means zero. For higher-charge sectors every individual projected bond indicator vanishes.

The strengthened assertion is that every sector with at least two charged labels has gap at least one. A compression can introduce an orientation-dependent phase, so one must not assume a fixed compressed parity. The proof does not assume that the compressed function lies in one Fourier sector. Instead, for every charged label outside the merging bond, toggling that label’s color commutes with insertion and changes the restricted function by its sign. A finite Fourier transform then vanishes in every sector that fails to retain any such sign. In particular, if the bond avoids two fixed charged labels, both charges persist in every nonzero Fourier component. At most four bonds per deck meet those two labels. On the complement of the projected bond span all fibre means vanish, so the good fibres use the strengthened inductive bound one and the other fibres use $b_{n-1}$. Hence for $n\ge6$
$$
 (n-1)E_n(f)\ge(n-4+4b_{n-1})\|f\|^2\ge(n-1)\|f\|^2.
$$
The finite signed base is exact: relabel charges canonically, and build the signed Fourier matrix on permutations as above. For $2\le n\le4$ verify an integral Gram identity
$$
D_0(L_r-I)=\sum_j w_j g_j g_j^{\mathsf T},\qquad D_0>0,\quad w_j\in\mathbb Z_{\ge0}.
$$
The integral vectors and coefficients are obtained by rational LDL elimination, but the exact identity and nonnegativity are the certificate. At $n=5$, $q=2,3$, choose two commuting disjoint label transpositions preserving the charge set. They act freely, so the 120 permutations split into 30 four-element orbits. The matrix commutes with this Klein four action. For its four real characters $\chi$ take the corresponding $30\times30$ signed orbit blocks $B_\chi$; character orthogonality gives $4(L_r-I)=\sum_\chi T_\chi^*B_\chi T_\chi$. Each of the eight required blocks has an exact integral Gram certificate. For $q\ge4$ at $n=5$ every retained bond avoids at least two charged labels, so fibre compression uses the already checked four-label strengthened inequality with no exceptional bond at all. This avoids any larger matrix check. This completes induction, including the orientation issue. The quotient attains $b_n$, so the full and quotient gaps are equal for every $n\ge2$.

## 3. Moduli three, four, and six

For $m=4$, purely even residues are precisely signed $m=2$ sectors by the embedding $\mathbb Z/2\to\mathbb Z/4$. Any odd mark forces an odd cumulative prefix and its cosine vanishes, contributing potential at least one. Thus the same signed gap is the least.

For $m=3$ the nonzero multiplier is (-1/2). If at least two cumulative prefixes are nonzero at every deck the potential bound is already one. The only exceptional possibilities are a single charged label or an opposite-charge pair. For the single label, the constant-on-position-fibres component is exactly the quotient; the complement has zero mean on each fibre. The actual form is one half the signed single-charge form and one half the killed-prefix form (the latter has coefficient zero on prefixes touching the marked label and coefficient one otherwise). On the orthogonal complement of the natural one-position subspace, the killed form is at least two: at a non-bottom position at least two prefixes are killed, while on the bottom-position fibre the one killed prefix is supplemented by the ordinary unsigned gap on the remaining labels. The signed bound is at least one half, so the complement is bounded below by 5/4, above the natural least eigenvalue.

For an opposite pair, group decks by their unordered marked positions and replace each fibre function by its Euclidean norm. Cauchy–Schwarz bounds each transport by its absolute multiplier. The length-one reversal fixes the permutation, so the negative multiplier gives an extra potential of one when $a=1$. With $d=b-a$, retain unit-weight stars connecting all pairs of fixed gap to ((1,1+d)), and crossing edges of weight (1/2) from ((d,d+1)) to ((1,d+1)) for $d\ge2$. All discarded squared differences are nonnegative. This gives a scalar lower bound strictly exceeding (1-1/(4n)), by eliminating the star leaves and the crossing-edge vertices; the explicit Schur residual is
$$
 {1\over2}+\epsilon+\sum_{d=2}^{n-1}{\epsilon-q_d\over1+\epsilon-q_d},
 \quad \epsilon={1\over4n},\quad q_d={1/4\over t_d+3/2+(n-d-1)t_d/(1+t_d)},\quad
 t_d=d/2-1+\epsilon.
$$
The residual is positive by exact finite rational checks and harmonic bounds in the large range. The negative natural endpoint (D+H/2) has least eigenvalue smaller than (1-1/(4n)), by its first/last $2\times2$ principal block. Hence equality holds for all $m=3$.

For $m=6$, order-two charges (multiples of three) give the exact signed sector. Reduce other charges modulo three. Two nonzero cumulative residues again give potential at least one. For a single nonzero charge modulo three, let the parity vector in Z/2 record all original residues modulo two. The actual sixth-root multiplier is half the signed multiplier for the parity vector with the marked coordinate toggled, plus half the original parity multiplier with every prefix touching the mark killed. The killed form is at least one, by one killed prefix in every deck. If the adjusted parity vector is nonzero, the first form is at least the signed gap b_n, so their average is at least b_n. If adjusted parity vanishes, the whole sector is a single positive charge with multiplier 1/2, for which the natural endpoint and its orthogonal complement are handled by the single-charge argument. Its natural least eigenvalue is at least b_n for n≥7. An opposite pair modulo three has multiplier with absolute value (1/2) on crossing prefixes, and at most one elsewhere. The norm aggregation reduces it to the positive pair operator of crossing weight (1/2). For $n\ge7$ its exact scalar lower bound is at least $b_n$, established by the two-star quadratic-form comparison with the checked small range and analytic tail. The remaining natural endpoint bounds and quotient attainment prove equality for every $n\ge7$. For $2\le n\le6$, section 5 gives strict inequality instead.

## 4. Modulus five

Set $u=(\sqrt5-1)/4$, $v=(\sqrt5+1)/4$. All nonzero cumulative cosine values are $u,-v$, and (v-u=1/2). Let $b_n^{(5)}=\min\{\lambda_{\min}(D-uH),\lambda_{\min}(D+vH)\}$. The zero-color gap is one, and the quotient gives $b_n^{(5)}<1$.

Single positive charge is handled by the position quotient and positive aggregation; the negative single charge form is the convex combination $vL_{-1}+(1-v)L_0$, with $L_0\ge2$ on the complement to the position fibres. Signed lower estimates and the exact small-size comparisons suffice. For a negative opposite pair the same mixture uses the strengthened signed two-charge bound one, plus at least one killed crossing prefix. For a positive opposite pair, aggregation to a scalar crossing operator of weight $u<0.31$, with unit fixed-gap stars and crossing edges as above, gives a lower bound (1-0.65/n) for $n\ge3$; the natural negative endpoint is strictly below this, and the $n=2$ case is exact. The finite scalar certificates and harmonic-series tail establish these inequalities without numerical eigenvalue assumptions.

For the hard charge patterns (at least three nonzero charges, or two whose sum is nonzero), replace all multipliers by their absolute values. This is a lower comparison by the elementary inequality Re(conj(z)w)≤|z||w|. Only a handful of small charge patterns need the actual signs retained:
- For $2,2,3$ and $2,2,3,3$, including their conjugates, use 0.65 times the signed form marking all nonzero charges. For odd numbers of touched marks the actual multiplier is -v, and for even numbers it is either u or 1. The residual transfer has magnitude at most 0.35. At least two prefixes (with exactly one and exactly three marks) give residual potential 1-v each, so the lower bound is 0.65+2(1-v)>1.
- For $1,2,2$ and its conjugate at n≤4, use 0.55 times the signed form marking the two negative charges. Again all odd marked counts have multiplier -v and other counts u or 1. Prefixes with exactly one and two total marks each give residual potential at least 1-v, so the total is 0.55+2(1-v)>0.93, above the finite natural upper bound.
- For $1,2$ and its conjugate at n=2,3, keep the sign of the length-one selfloop and bound all other transfers by their magnitudes. A positive supersolution on ordered positions of the two labels proves a lower bound one: in lexicographic order of distinct positions, the vector is $2,1$ at n=2 and $5,3,3,4,3,7$ at n=3. Replace u,v by rational outward bounds .31,.81 and the negative selfloop -v by -.8. The row inequalities are exact; the weighted squared-difference argument converts them into the claimed lower quadratic-form bound.

Here the decisive recurrence comes from actual adjacency bonds, including the bottom sentinel. One may use an auxiliary signed-port deck solely to encode orientation; the absolute multiplier depends only on the position permutation, and the amplitude is lifted independent of these auxiliary signs. For a retained internal bond, merge its two labels, assigning the sum of their charges modulo five to the surviving label. On every allowed prefix both labels are touched or neither is touched, so this assignment preserves the entire cumulative prefix charge exactly. For a bottom bond delete the last label; no allowed prefix touches it. After compression, take the norm over the auxiliary sign fibres. All permitted prefix moves compress exactly to the smaller word moves. Sum all retained-bond forms: each vertex is counted $n$ times and each prefix energy (n-1) times, including the length-one loop (the corresponding cut is still omitted). If a deck has $q$ nonzero charges, at most $q$ of its bonds can decrease the charge count; each such compression decreases by at most two. For $q\ge5$ all compressions retain at least three nonzero charges. For $q=2,3,4$ the few exceptional fibres are bounded by the positive opposite-pair scalar gap $g_{n-1}$ with crossing weight $v$, or the natural bound.

The positive pair gap $g_n$ is nondecreasing: retain the first (n-1) reversals; a bottom marked label leaves a one-charge natural block with gap at least $g_{n-1}$, otherwise the same smaller pair operator. Thus the induction is closed by
$$
 (n-4)b_{n-1}^{(5)}+4\min\{b_{n-1}^{(5)},g_{n-1}\}
 \ge(n-1)b_n^{(5)}.
$$
Analogous stronger estimates cover the high-charge branches.

Exact smaller-size positive supersolutions certify the finite range. Crucially these are not a check of millions of full deck states: retain selected labels and choose those prefix cuts that end just before the next retained label (or at the bottom). Such a cut is invariant under the reversal, and projects to the appropriate selected-word prefix reversal; omitted energy terms are nonnegative. This reduces the certificate to the actual finite selected words. Each positive weight vector $z$ is checked coordinatewise in rational arithmetic against the corresponding transfer matrix; the ground-state positive supersolution principle makes it a quadratic-form lower bound for all functions, not just for the checked vector. The verification uses an exhaustive finite table of charge-count signatures and admissible selected-word lengths. For each signature the certificate is a positive integral lookup function $V$ and a rational target $t/10^8$. At each admissible word $w$ the exact integer inequality checked is
$$
 \sum_{k=1}^{m_0} W(\mathrm{prefix}_k(w)) V(R_k w)
 \le (m_0 10^8-t)V(w),
$$
where $m_0$ is the number of retained positions and $W$ is $10^8$, $30901700$, or $80901700$ according as the cumulative residue is $0$, $\pm1$, or $\pm2$. These are outward upper bounds for the absolute cosines (the residue-zero multiplier bound is exact). A positive witness can be found by a numerical eigensolver, but the proof checks its exact integer row inequalities and positivity, not the numerical eigenvalues. A recursive trie or packed-mask checker is proved sound by induction over all words of the fixed multiset, and its closed Boolean evaluations reduce in the Lean kernel. Conjugation preserves every weight, so mirrored signatures share a certificate; the balanced $2,2,3,3$ cases need only check the orientation whose first nonzero charge is 2. For the first-five-charge certificates a constant weight works except ten multisets; five representative nonconstant certificates and conjugation cover these. No approximate eigenvalue or external verifier is assumed.

For n≥31, the natural Schur estimate gives b^$5$_(n-1)≥1-0.87/n, the first/last principal-block Rayleigh trial gives b^$5$_n<1-0.65/n, and a finite positive-pair certificate at size 19 together with monotonicity gives g_(n-1)≥161/200=.805. Substitution in the recurrence yields the strictly positive margin 2.83/n. The remaining scalar range n=9,...,29 uses a sharper analytic Schur estimate rather than matrix enumeration: with H_l the harmonic sum, a rational lower bound for the negative endpoint at size N is 1-.66/[N-.2-.66 H_(N-2)]. Its strict proof uses the exact inverse-vector identity for D+H and the diagonal completion of squares. The positive endpoint is at least 1-1/(4N) in this range. Exact rational outward-rounded values and the gamma16 lower bound .74768 verify all remaining recurrence inequalities for n=17,...,30; for n=10,...,16 only the high-charge recurrence (every compressed sector remains hard) is needed. The low-charge hard sectors at n≤16 and all hard sectors at n≤9 are handled by the selected-word checker. This proves every sector has at least the quotient gap, hence equality for $m=5$.

## 5. Strict inequality outside these cases

Fix charges $+1,-1$ on two labels. In the unordered pair of positions ((a,b)), an averaged prefix reversal multiplies the transfer by $c=\cos(2\pi/m)$ for the (b-a) crossing lengths and by one otherwise. Any Rayleigh quotient of this operator is an upper bound for the full gap, by explicit lifting to the colored deck space.

For every $0<c<1$ the pair gap is strictly less than the natural endpoint $\lambda=\lambda_{\min}(D-cH)$. Let $x>0$ be its positive eigenvector and use trial $x_{b-a}$. Put $T_d=\sum_{j=n+1-d}^n x_j$ and
$$
 W_d=\sum_{j=1}^{n-1}\min(d,j,n-d,n-j)x_j.
$$
The eigenvector equation is $(d-\lambda)x_d=cT_d$. The difference $F_d=W_d-(n-d)T_d$ vanishes at the endpoints and is strictly discretely concave:
$$
 F_{d+1}-2F_d+F_{d-1}=-(1-c)x_d+\lambda(x_{n-d+1}-x_{n-d})<0.
$$
The inequality follows from the successive eigenvector equations and $\lambda\le(1-c)(n+1)/2$; on the first half $x_{j+1}\le x_j$ by the mirrored recurrence. Thus $F_d>0$, and the pair operator applied to $x_d$, averaged at fixed $d$, is $d x_d-cW_d/(n-d)<\lambda x_d$. Weighted Rayleigh comparison proves strictness.

For $m\ge7$, $c>623/1000$. The negative endpoint is bounded below by (D+H) via concavity of the least eigenvalue over the full interval ([-1,c]). The exact Schur/completion-of-squares comparison in the proof gives a nonnegative pair trial strictly below the least eigenvalue of (D+H) at crossing weight (623/1000); increasing the crossing weight only decreases its energy. The comparison uses an explicit harmonic sum and an exact rational tail estimate, with finite small-size checks. The unsigned quotient block has gap at least one, already higher than the positive endpoint. Thus the full gap is strictly less than the quotient for all $m\ge7,n\ge2$.

For $m=6$ the positive endpoint comparison also holds. On $2\le n\le6$, exact rational trial vectors and positive-definiteness certificates for $D+H-\lambda_n I$, with thresholds (27/50,63/100,7/10,3/4,1583/2000), show strict comparison to the negative endpoint. Concavity yields strict inequality to the quotient. This completes all cases.

## 6. Verification and scope

The written argument uses only finite Fourier orthogonality, exact generator combinatorics, Hermitian quadratic forms, explicit induction, elementary inequalities and finite exact certificates. No floating-point eigenvalues are used as logical evidence. The Lean theorem `Pancake.blanco_conjecture_5_1` in `BlancoFinal.lean` states the source equality directly for the infima of the actual unnormalized Rayleigh sets. The separate theorem `Pancake.source_strict_outside_cases` gives strict inequality outside the specified range. Both final theorem declarations have passed the Lean 4.36.0 kernel check; the axiom audit is exactly `[propext, Classical.choice, Quot.sound]`. The canonical standalone package and fresh clean replay are the publication verification gate.


For complete explicit scalar estimates, see [SCALAR_PROOF.md](SCALAR_PROOF.md), including the natural matrix harmonic inverse, two-star Schur inequalities, exact rational finite brackets and the all-size strict pair comparison. The exact signed finite-base certificate construction and row verification are in [SIGNED_FINITE_BASE.md](SIGNED_FINITE_BASE.md), and the selected-word finite verifier is described in [FINITE_M5_CERTIFICATES.md](FINITE_M5_CERTIFICATES.md). These supplements form part of the written proof.
