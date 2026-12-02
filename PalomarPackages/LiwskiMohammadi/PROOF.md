# A fixed point that is not submodular: a counterexample to Liwski–Mohammadi Conjecture 6.11

Jaime Nistal (research direction); AI-assisted derivation and formalization with OpenAI Codex.

## Source and scope

Emiliano Liwski and Fatemeh Mohammadi, *Minimal matroids in dependency posets: algorithms and applications to computing irreducible decompositions of circuit varieties*, [arXiv:2502.00799v1](https://arxiv.org/html/2502.00799v1), Section 6, Definition 6.3, Definition 6.6 and Conjecture 6.11. For a family \(\mathcal X\) of prescribed circuits whose \(\mathcal X\)-matroids exist, the conjecture states that the refined valuation is submodular precisely when there is a unique minimal \(\mathcal X\)-matroid in dependency order (equivalently, a unique maximal one in the weak order of inclusion of independent sets).

The example below disproves the reverse implication, with the additional feature that **the initial proper-sequence valuation is already a fixed point of all three refinement rules**. This is the full stated general conjecture; its family is allowed to contain circuits of different cardinalities. We do not assert a counterexample under an additional restriction that all prescribed circuits be triples.

Jackson and Tanigawa's earlier criterion conjecture, in *Maximal matroids in weak order posets* ([arXiv:2102.09901](https://arxiv.org/abs/2102.09901)), is distinct: Liwski and Mohammadi already refute its original converse in their Example 6.5. Our example addresses the authors' new refinement, not that previously known disproof.

## Explicit circuit family

Let
\[
E=\{u,v,a,b,c,d\},\quad U=\{u,v\},\quad
A=\{u,v,a,b\},\quad B=\{u,v,c,d\}.
\]
Take
\[
\mathcal X=\{\{u,a,b\},\{v,a,b\},\{u,c,d\},\{v,c,d\},\{a,b,c,d\}\}.
\]

These are all circuits of an explicit rank-three matroid \(M\): use the columns
\[
u=v=e_1,\quad a=e_2,\quad b=e_1+e_2,\quad
c=e_3,\quad d=e_1+e_3
\]
in \(\mathbb Q^3\). The first four prescribed sets are triples on the two rank-two planes spanned by \(e_1,e_2\) and \(e_1,e_3\), and are minimally dependent. The four points \(a,b,c,d\) span three dimensions and every three of them are independent.

Write \(r\) for its rank function. Explicitly,
\[
r(D)=
\begin{cases}
0&D=\varnothing,\\
1& D\ne\varnothing\text{ and }(|D|\le1\text{ or }D\subseteq U),\\
2& D\subseteq A\text{ or }D\subseteq B,\text{ except the preceding cases},\\
\min(3,|D|)&\text{otherwise}.
\end{cases}
\]
Indeed any pair other than \(U\) is independent; a triple containing both \(u,v\) lies in one of the planes, and every triple outside the two planes consists of three linearly independent columns.

## Unique maximality

Let \(N\) be *any* matroid on \(E\) of which the five members of \(\mathcal X\) are circuits. Denote its rank by \(s\).

The circuits \(uab,vab\) have rank two and intersect in the independent pair \(ab\). Submodularity gives
\[
s(A)+2\le2+2.
\]
It follows that \(s(A)\le2\), and similarly \(s(B)\le2\). The circuit \(abcd\) has rank three, so \(s(E)\ge3\). Therefore
\[
s(E)+s(U)\le s(A)+s(B)\le4
\]
implies \(s(U)\le1\). Each singleton is independent because it is a proper subset of a prescribed circuit, so \(s(U)=1\) and \(s(E)=3\).

These bounds imply \(s(D)\le r(D)\) for every \(D\subseteq E\): use monotonicity if \(D\subseteq U,A,B\), the cardinality bound if small, and the ground rank bound otherwise. Consequently every independent set of \(N\) is independent in \(M\). Thus \(M\) is the greatest \(\mathcal X\)-matroid in weak order, and in particular is its unique maximal element. This argument does not assume representability or simplicity of \(N\).

## Initial valuation

Define an integer function differing from \(r\) on just one set:
\[
g(D)=\begin{cases}2&D=U,\\r(D)&D\ne U.\end{cases}
\]
We will show that \(g\) is exactly the initial valuation of Definition 6.3.

A proper sequence \(C_1,\ldots,C_k\) consists of prescribed circuits, with each contributing at least one new element to the union. Write \(T_i=\bigcup_{j\le i}C_j\). Since \(C_i\) is a circuit and \(C_i\cap T_{i-1}\) is a proper subset, submodularity gives
\[
r(T_i)\le r(T_{i-1})+|C_i\setminus T_{i-1}|-1.
\]
Inductively \(r(T_k)\le |T_k|-k\). Adding \(D\) raises rank by at most \(|D\setminus T_k|\), so
\[
r(D\cup T_k)\le |D\cup T_k|-k.
\]

The function \(g\) is monotone: increasing the rank of the pair \(U\) to 2 preserves monotonicity since every strict superset has rank at least 2, while all proper subsets have rank at most 1. If \(k>0\), \(D\cup T_k\) contains a prescribed circuit and is not \(U\). Hence
\[
g(D)\le g(D\cup T_k)=r(D\cup T_k)\le |D\cup T_k|-k.
\]
The same lower bound on the sequence value holds for the empty sequence, since \(g(D)\le|D|\). Thus \(g(D)\) lower-bounds the minimum over all proper sequences.

Conversely, this minimum is attained at \(g(D)\). If \(g(D)=|D|\), use the empty sequence. Otherwise, if \(g(D)=2\) with \(D\subseteq A\) or \(D\subseteq B\), use the two indicated triple circuits whose union is that four-element set, yielding value 2. In all remaining cases \(g(D)=3\), and the proper sequence
\[
uab,\;ucd,\;vcd
\]
has union \(E\) and gives value \(6-3=3\).

Therefore the initial valuation equals \(g\) on all subsets.

## All refinement rules are already satisfied

The second and third rules of Definition 6.6 enforce monotonicity and the upper bound on increments by elements. Monotonicity was established above. Also
\[
g(D)\le g(C)+|D\setminus C|\quad(C\subseteq D).
\]
For \(D\ne U\), this follows from the usual rank bound and \(r(C)\le g(C)\). For \(D=U\), it follows because \(g(C)=|C|\) for every \(C\subseteq U\), including \(U\) itself.

The first rule uses pairs \(P,Q\) whose intersection lies in a prescribed circuit \(C\). For such an intersection,
\[
r(P\cap Q)=\min(|P\cap Q|,|C|-1).
\]
If \(P\cup Q\ne U\), submodularity of \(r\) and \(g\ge r\) give
\[
g(P\cup Q)=r(P\cup Q)
\le r(P)+r(Q)-r(P\cap Q)
\le g(P)+g(Q)-\min(|P\cap Q|,|C|-1).
\]
If \(P\cup Q=U\), the cardinality function agrees with \(g\) throughout the subsets of \(U\), and the same bound follows from the cardinality inclusion–exclusion identity.

So no decrease is triggered by any refinement rule. The initial function is already terminal, and the refined valuation is \(v_{\mathcal X}=g\). This conclusion is independent of any choices at intermediate steps.

## Failure of submodularity

For the two planes,
\[
v_{\mathcal X}(A)=v_{\mathcal X}(B)=2,
\qquad
v_{\mathcal X}(A\cap B)=v_{\mathcal X}(U)=2,
\qquad
v_{\mathcal X}(A\cup B)=v_{\mathcal X}(E)=3.
\]
Consequently submodularity would require
\[
3+2\le2+2,
\]
which is false.

Thus there is a unique maximal \(\mathcal X\)-matroid but the refined valuation is not submodular. **Conjecture 6.11 is false.**

## Formalization notes

The Lean development uses actual Mathlib `Matroid (Fin 6)`, full-ground quantification, Mathlib circuit predicates, and actual rank submodularity. The explicit object is constructed from its finite independence predicate; no representability assumption is made for its competitors. The selected statement certifies existence of a greatest \(\mathcal X\)-matroid, uniqueness in the maximal weak-order class, existence of an initial terminal valuation, existence of the refined output, and non-submodularity of every refined output.

Finite elementary computations are verified with Lean's kernel reduction, without `native_decide`, user axioms, or `sorry` in the solution. The source sequence is stored in reverse order so that the right-recursive proper-sequence condition checks against the preceding union. A list's union and length are invariant under reversal. The minimum is characterized by universal lower-bounding and attainment, not by a potentially partial minimization algorithm. All three update rules are modeled with integer values, explicit strict decreases, and the prescribed priority.
