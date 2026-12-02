# The Euler centralizer in the enveloping algebra of the one-sided Witt algebra is neither left nor right Noetherian

Jaime Nistal, with Codex (OpenAI) assistance.

## Result

We refute Conjecture 3.4 of Tuan Anh Pham and James Timmins, [*The Kernel and Image of Orbit Homomorphisms for the Witt Algebra*](https://arxiv.org/abs/2510.00756v1) (2025), in its general characteristic-zero scope. In fact the degree-zero subalgebra of the universal enveloping algebra of polynomial vector fields on the affine line over **every** characteristic-zero field has infinite strictly ascending chains of both left and right ideals.

The proof uses a representation on a pair consisting of a one-variable polynomial and a two-variable polynomial. One family of weight-zero elements isolates individual coefficients in the second component after specialization. Its coefficients distinguish consecutive members of the chain.

## Grading and source fidelity

Let \(K\) be a field of characteristic zero. Write
\[
 W=\operatorname{Der}_K(K[t]),\qquad e_i=t^{i+1}\frac{d}{dt}\quad(i\ge -1),
 \qquad U=U_K(W).
\]
Every derivation is determined by its value on \(t\), and hence is a finite linear combination of these vector fields. Their brackets are \([e_i,e_j]=(j-i)e_{i+j}\), interpreting the zero bracket in the case \(i=j=-1\).

Put \(E=e_0\). For a word \(w=e_{i_1}\cdots e_{i_r}\) in \(U\),
\[
 [E,w]= (i_1+\cdots+i_r)w
\]
because \([E,e_i]=i e_i\) and \([E,-]\) is a derivation of \(U\). The grading in Definition 2.12 of Pham–Timmins is the direct \(\mathbb Z\)-grading by these total word degrees (equivalently, the PBW grading induced by \(W\)). Each element \(a\) has a unique finite decomposition \(\sum_m a_m\), with \(a_m\) homogeneous of degree \(m\). Thus
\[
 [E,a]=0 \quad\Longleftrightarrow\quad a_m=0\text{ for every }m\ne0,
\]
by directness of the grading and characteristic zero. The degree-zero subalgebra \(U_0\) is therefore precisely the centralizer of \(E\).

The Lean formalization uses the actual Mathlib universal enveloping algebra and this centralizer, not a quotient representation as the object whose Noetherianity is disproved. The paper's stated grading and the elementary identification above are used to align that centralizer with the original conjecture. The Lean theorem itself is unconditional and does not assume any grading property.

## A representation with an off-diagonal term

Use \(M=K[t]\oplus K[t,s]\). For \(F\in K[t]\), the vector field \(D_F=F(t)\partial_t\) acts as
\[
 \rho(D_F)(p,q)=
 \left(F(t)p'(t),\ F(t)\partial_tq+F(s)\partial_sq+p(t)F'(s)\right).
\]
The first component is the usual action on \(K[t]\). The diagonal action on the second is the sum of the actions on the two variables. To verify that \(\rho\) is a Lie representation, it remains to examine the lower-left component of the commutator. For \(D_F,D_G\), this component is
\[
 F(t)p'(t)G'(s)-G(t)p'(t)F'(s)
 +p(t)(F(s)G''(s)-G(s)F''(s))
 +G(t)p'(t)F'(s)-F(t)p'(t)G'(s).
\]
The four terms containing \(p'\) cancel. The remaining term equals
\[
 p(t)(FG'-GF')'(s),
\]
which is the lower-left component of the action of \([D_F,D_G]=D_{FG'-GF'}\). Therefore the universal property gives a unital algebra homomorphism \(\rho:U\to\operatorname{End}_K(M)\).

The Lean representation is the same construction with \(K[t,s]=K[t]\otimes_K K[t]\); its Lie law is verified on pure tensors.

## Isolating a coefficient

For \(v=(p,q)\), write \(P=p(0)\) and \(Q(s)=q(0,s)\). Let \(\operatorname{sp}(v)=Q\). When \(i\ge0\), the first component of \(\rho(e_i)v\) vanishes at \(t=0\), and
\[
 \operatorname{sp}(\rho(e_i)v)=s^{i+1}Q'(s)+(i+1)Ps^i.
\]
Consequently, for \(i,j\ge0\),
\[
 \operatorname{sp}(\rho(e_i e_j)v)=
 s^{i+j+2}Q''(s)+(j+1)s^{i+j+1}Q'(s)+j(j+1)Ps^{i+j}.
\]
Indeed, the specialized first component is zero after \(e_j\), so only the \(s\)-derivative term from \(e_i\) acts on the specialized output of \(e_j\).

For every integer \(d\ge4\), define
\[
 N_d=e_{d-1} e_1-e_{d-2} e_2+e_d.
\]
All three terms have degree \(d\). The displayed formulas give
\[
 \operatorname{sp}(\rho(N_d)v)=(d-3)Ps^d.
\]
The coefficient of \(Q''\) cancels, that of \(Q'\) is \(2-3+1=0\), and that of \(P\) is \(2-6+(d+1)=d-3\).

Put
\[
 R_d=N_d e_{-1}^d\in U_0 .
\]
Since the first component of \(\rho(e_{-1})\) is differentiation, we obtain
\[
 \operatorname{sp}(\rho(R_d)(p,q))=(d-3)p^{(d)}(0)s^d .
\]
This polynomial has no coefficient above degree \(d\), regardless of input. Its coefficient of \(s^d\) is nonzero on \((p,q)=(t^d,0)\), where it equals \((d-3)d!\). Characteristic zero is used here.

## A strictly ascending chain

For \(n\ge0\), define
\[
 I_n=\{a\in U_0:\ \forall v\in M,\ \forall k\ge n+4,\ 
 [s^k]\operatorname{sp}(\rho(a)v)=0\}.
\]
This is a right ideal. Additivity follows from linearity. If \(a\in I_n\) and \(b\in U_0\), then \(\rho(ab)v=\rho(a)(\rho(b)v)\); as the vanishing condition for \(a\) holds on every input, \(ab\in I_n\).

Clearly \(I_n\subseteq I_{n+1}\). For \(d=n+4\), the formula for \(R_d\) shows that \(R_d\in I_{n+1}\) but \(R_d\notin I_n\). Thus
\[
 I_0\subsetneq I_1\subsetneq I_2\subsetneq\cdots .
\]
The right ascending chain condition fails.

## Transferring to left ideals

The Lie map sending each vector field \(D\) to \(-D\) in the opposite enveloping algebra is compatible with brackets, since reversing multiplication negates the commutator. The enveloping universal property gives an algebra homomorphism \(U\to U^{\mathrm{op}}\) sending each generator to its negative. Applied twice (using the opposite homomorphism on the second pass), it is the identity on generators and hence on all of \(U\). It is therefore an anti-involution of \(U\). In particular, it sends the Euler element \(E\) to \(-E\) and preserves its centralizer. Thus it restricts to an anti-isomorphism of \(U_0\) with itself. The right-ideal chain transports to a strictly ascending left-ideal chain, and left Noetherianity fails as well. This proves that neither of the two assertions in Conjecture 3.4 holds, over every characteristic-zero field.

## Formal verification and provenance

* `WittEuler.not_left_noetherian` proves the additional left-sided failure via the canonical enveloping antipode.
* `WittEuler.not_right_noetherian` proves the stronger universal statement for every characteristic-zero field.
* `WittEuler.conjecture_false` explicitly negates the conjunction of the two Noetherianity assertions, for every such field.
* The earlier concrete complex-field proof was independently replayed from [Open Math Agents PR #177964](https://github.com/lefttosolve2/open-math-agents/pull/177964), head `53b23b4ec5c326f1cff3949aa1da74771dcb636f`. We credit Sudharsan Rajendiran for the original OMA statement and Jaime Nistal's Codex-assisted submission for the original proof. The present formalization is the characteristic-zero generalization of that construction; it is not an independent priority claim against the earlier PR.
* Lean 4.36.0, Mathlib commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The solution uses only the standard axioms `propext`, `Classical.choice`, and `Quot.sound`; no additional mathematical axioms or admitted lemmas.
* The paper was checked against its exact 2025 version. We also found Pham's subsequent [doctoral thesis](https://era.ed.ac.uk/items/742bdcfe-8a99-4e55-b447-e28daf5a31cf/full), which still poses the question. No earlier resolution was located in our limited literature search. This is not a claim of human review, author endorsement, or exhaustive novelty verification.
