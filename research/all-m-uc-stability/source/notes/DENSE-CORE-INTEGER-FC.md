# A dense pure-cube configuration forces exact Frankl

Private mathematical addendum, 3 Dec 2026. Independently audited IDP Max. This is the strengthened dense-core (uniform-weight Frankl-complete) criterion used as a corollary of the proposed all-cardinality UC minimum-weight stability theorem. It is not a solution of general Frankl. The proof below removes logarithms and entropy inequalities from the previous derivation; all scalar counting is integral.

## Theorem

Let \(J\) be a nonempty finite set, \(M=2^{|J|}\). Suppose a union-closed family \(F\) on a larger finite ground contains some \(\mathcal C\subseteq 2^J\) of cardinality at least \(3M/4\). Then
\[
\sum_{A\in F}|A\cap J|\ge \frac{|J|}{2}|F|.
\]
In particular some element of \(J\) is in at least half the members of \(F\). No density or cardinality condition on the exterior part of \(F\) is imposed.

Equivalently, if \(\mathcal C\subseteq2^J\) is union-closed with \(|\mathcal C|\ge3M/4\), and nonempty \(D\subseteq2^J\) is union-closed and satisfies \(A\cup S\in D\) for all \(A\in D,S\in\mathcal C\), then \(2w(D)\ge |J|\,|D|\). To obtain the first statement, take \(\mathcal C=F\cap2^J\) (which is union-closed and contains the originally supplied configuration), split \(F\) by its exact exterior trace, strip that trace, and apply the second statement to every nonempty fibre. Each fibre is genuinely union-closed and \(\mathcal C\)-stable.

## 1. Exact fair covering coupling of an arbitrary upset

For a nonempty upset \(U\subseteq2^J\), there exist two random subsets \(S,T\), each marginally uniform on the entire cube \(2^J\), whose union \(V=S\cup T\) is uniform on \(U\). The two inputs need not be independent.

Proof is induction on \(|J|\). Split \(U\) into the absent/present sections \(U_0\subseteq U_1\) at a fixed coordinate. Their cardinalities \(a\le b\) give \(p=b/(a+b)\ge1/2\). Give the two input bits the four pair probabilities
\[
\Pr(00)=1-p,\quad \Pr(10)=\Pr(01)=p-\tfrac12,\quad
\Pr(11)=1-p.
\]
Both input marginals are fair and the union bit has probability \(p\). Conditional on the chosen pair, use the inductively constructed coupling for the tail upset \(U_{\mathrm{OR}}\). If \(U_0\) is empty, its pair branch has probability zero and can be omitted. Conditional on every positive-weight bit pair, each tail marginal is uniform on the full smaller cube. Thus each complete input is uniform on the full cube, and the union has exactly the required uniform section mixture. The zero-dimensional case is deterministic. This is a finite rational coupling, and can equivalently be represented by an explicit nonnegative rational matrix on pairs of cube rows.

Consequently, for any union-closed \(\mathcal C\) with at most \(M/4\) missing cube rows,
\[
|U\setminus\mathcal C|\le |U|/2.                       \tag{1}
\]
Indeed if \(V=S\cup T\notin\mathcal C\), at least one input is outside \(\mathcal C\), each of probability at most \(1/4\).

## 2. Rising interval costs for a stable fibre

Let \(n=|J|\), \(m=|D|>0\), and perform the standard Reimer rise \(A\mapsto u(A)\), a bijection from \(D\) into an upset \(U\) of size \(m\), with \(A\subseteq u(A)\). The intervals \([A,u(A)]\) are pairwise disjoint. Their only \(D\)-member is \(A\) itself: any other \(D\)-member \(B\) in the interval also lies in its own interval, contradiction. These are the standard disjoint rising intervals for genuinely union-closed families, as used by Reimer and Balla–Bollobás–Eccles (2011/2013).

Write \(r_A=|u(A)\setminus A|\), \(d=\sum_A r_A\), \(s=\#\{A:r_A>0\}\), and \(H=\sum_A(2^{r_A}-1)\). For every noninitial interval row \(B\in[A,u(A)]\setminus\{A\}\), membership in \(\mathcal C\) would imply \(A\cup B=B\in D\), impossible by the interval property. Therefore
\[
H\le M/4.                                             \tag{2}
\]
If \(r_A>0\), in particular \(u(A)\notin\mathcal C\). By (1) and the rise bijection,
\[
2s\le m.                                             \tag{3}
\]
Also \(w(D)=w(U)-d\) exactly, and \(d\le H\) because \(2^r-1\ge r\).

## 3. Small density \(m\le M/2\): pure integer budget

Let \(q=2^r\) be the largest dyadic power at most \(m\), so \(m=q+c\) with \(0\le c<q\). Set \(k=n-r-1\). Since \(m\le M/2\), \(k\ge0\). If \(k=0\), then \(m=q=M/2\), \(d\le H\le M/4=m/2\).

If \(k\ge1\), every positive integer \(r_A\) satisfies
\[
2^k r_A\le (k-1)2^k+2^{r_A}.
\]
For \(r_A<k\) this is immediate; for \(r_A\ge k\) it follows from \(2^{r_A-k}\ge1+r_A-k\). Sum only over shifted rows. Using (2), (3), and \(M=2^{k+1}q\),
\[
2^k(2d)
\le ((k-1)2^k+1)m + 2H
\le ((k-1)2^k+1)m +2^k q
\le 2^k((k-1)m+2q),
\]
since \(m<2q\le2^kq\). Divide by \(2^k>0\).

The complement *under bitwise reflection* of the upset \(U\) is a downset of size \(m\), so \(w(U)\ge nm-W(m)\) by the colex edge bound. Also
\[
W(m)=W(q)+W(c)+c
\le rq/2+rc/2+c=rm/2+c,
\]
since \(W(c)\le rc/2\) for \(c\le2^r\) (every coordinate of a downset is present in at most half its rows). Thus
\[
nm-2W(m)\ge(k+1)m-2c=(k-1)m+2q.
\]
This pays \(2d\) in the \(k\ge1\) case. When \(k=0\) the same margin is exactly \(m\), which pays the earlier bound. Hence \(2w(D)=2w(U)-2d\ge nm\) throughout the small band.

## 4. Middle density \(M/2<m<2M/3\)

Let \(b=M-m\); then \(M/3<b<M/2\). The *set complement* \(2^J\setminus U\) is a downset of size \(b\), hence \(w(U)\ge nM/2-W(b)\). Write \(b=M/4+c\) with \(0\le c\le M/4\) (these strict density inequalities cannot occur in dimension below two). Using the exact colex concatenation and ordinary downset half-coordinate bound,
\[
nb-2W(b)=M/2+(n-2)c-2W(c)\ge M/2.
\]
Therefore \(2w(U)-nm\ge M/2\), and \(2d\le2H\le M/2\) pays the entire displacement.

## 5. Large density \(m\ge2M/3\)

For \(b=M-m\le M/3\), the integer colex inequality \(2W(b)\le(n-2)b\) holds (for \(n<2\), necessarily \(b=0\); handle separately). Induct in dimension by two: if \(b\le M/4\), apply the ordinary downset half-coordinate bound in \(n-2\) dimensions; otherwise write \(b=M/4+c\) with \(c\le M/12=2^{n-2}/3\) and use the induction bound \(2W(c)\le(n-4)c\) together with \(W(b)=W(M/4)+W(c)+c\).

The actual complement \(2^J\setminus D\) is simply rooted, so its weight is at most \(W(b)+b\) by the standard rooted downcompression bound. Consequently its weight is at most \(nb/2\), and subtracting from the cube weight \(nM/2\) yields \(2w(D)\ge nm\).

## Scope, priority and implementation

The three density bands are now entirely integer arithmetic; the sole noninteger object is the rational finite covering coupling in §1, which can be implemented by an elementary induction of pair-weight matrices or via an existing finite-law formalism. The upper-density argument is the known Balla–Bollobás–Eccles averaging proof, repurposed inside stable fibres. The use of the actual pure cube as a uniform-weight Frankl-complete configuration, and the exact disjoint-hole plus shifted-count budget, are the relevant structural result. No full Frankl claim, no formal verification claim. Prior review was bounded (Morris/Pulaj FC literature, BBE, Eccles, Gendler and Karpas dense family results); no exact matching 3/4 dense configuration theorem was located, but priority is not asserted before broader review.

For the general near-minimal size theorem, the canonical minimizer contains a complete pure cube of size at least half its rows. If the entire family is within \(O(E)\) rows of that minimizer and \(E\le c|F|\) for a sufficiently small absolute constant, at least 3/4 of that nonempty pure cube survive in the genuine family. The theorem above then proves exact half-frequency in this whole near-minimum-weight class.

