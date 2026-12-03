# Frankl: an equivalent simultaneous certificate over projections

**3 December 2026 · Jaime Nistal with Codex · research notebook**

Frankl's one-half abundance conjecture is still open. This entry gives an equivalent minimax formulation at every real abundance threshold, not a proof of that threshold.

## Exact theorem

Let \(H\) be a finite union-closed family on its actual, nonempty ground set \(U\). For any mask \(B\subseteq U\), write

\[
H_B=\{A\cup B:A\in H\}.
\]

The sets in \(H_B\) are counted as distinct sets, not with the multiplicities of their preimages. Fix a real number \(c\). The following universal assertions are equivalent:

1. Every nontrivial finite union-closed family has an element occurring in at least a fraction \(c\) of its sets.
2. For every such \(H\), there is a single probability vector \((\lambda_x)_{x\in U}\) such that, for every mask \(B\subseteq U\) and every nonempty upper ideal \(W\) of \(H_B\),

   \[
   \frac{1}{|W|}\sum_{A\in W}\sum_{x\in A}\lambda_x\ \ge c.
   \]
3. The same certificate \(\lambda\) works simultaneously for **every** isotone probability law \(\mu\) on **every** \(H_B\):

   \[
   \sum_{A\in H_B}\mu(A)\sum_{x\in A}\lambda_x\ \ge c,
   \qquad \mu(A)\le\mu(A')\ \text{if}\ A\subseteq A'.
   \]

The upper-ideal and monotone-law assertions are equivalent by mixing the uniform distributions of positive probability superlevels. The theorem holds with either convention on excluding the empty row, independently. The same certificate covers all masks, including those not themselves members of \(H\).

## Proof idea: cyclic rank equalization

The substantive implication is from (1) to (2). By finite minimax, if (2) fails, there is a probability mixture of uniform distributions on nonempty upper ideals of the masked images whose **every** coordinate frequency is strictly below \(c\). Assume \(0<c\le1\); the other threshold ranges are immediate. Each rank-one ideal consists of the full ground set \(U\), so rank-one profiles can be removed from this mixture without increasing any frequency.

Approximate the mixture by a sufficiently large finite multiset of upper ideals \(W_0,\ldots,W_{r-1}\), each of rank greater than one, except for one deliberately appended rank-one marker \(\{U\}\). The single marker has negligible effect on the empirical means. Choose \(r\) large enough that \(1/r<c\) and all empirical means including the marker remain below \(c\).

The key contraction is that for \(W_i\subseteq H_{B_i}\) upward closed and \(W_j\subseteq H_{B_j}\),

\[
W_i\vee W_j:=\{X\cup Y:X\in W_i,\ Y\in W_j\}
\subseteq\{Z\cup B_j:Z\in W_i\}.
\]

Indeed, write \(Y=A\cup B_j\) with \(A\in H\). The union \(X\cup A\) remains in \(W_i\) by union closure of \(H\) and the upper-ideal property. The same argument applies to a multiway join; its cardinality is no greater than any participating ideal's cardinality.

Introduce \(r\) selector coordinates and \(r\) disjoint private copies of \(U\), indexed cyclically. For a nonempty selector set \(S\), its private fibre is the product over slots \(t\) of

\[
\bigvee_{i\in S} W_{t+i},
\]

where subscripts are modulo \(r\). This is a genuine union-closed family of sets: a union from branches \(S,T\) lands in branch \(S\cup T\). Every singleton selector branch has exactly the same number \(M=\prod_i |W_i|>1\) of rows. Every nonsingleton branch has strictly fewer: in at least one slot one of its selectors places the unique marker against a nonmarker, making that slot have rank one instead of a strictly larger rank. All other slots obey the weak contraction above.

Take \(k\) copies with the same selector set and independent private coordinates. Branch sizes are now raised to the \(k\)-th power. All nonsingleton branches vanish in relative frequency as \(k\) grows. In the limit each selector has frequency \(1/r\), and each private coordinate has exactly its prescribed empirical mixture frequency, by cyclic symmetry. These are all strictly below \(c\), and the estimates are uniform over the \(k\) copies. Sufficiently large **finite** \(k\) therefore gives an ordinary union-closed counterexample to threshold \(c\). This proves the implication. The converse simply uses the unmasked image, uniform law.

## Formal verification and scope

The exact all-real-threshold theorem is `FranklJoinImage.uniform_iff_projected_monotone` in `ProjectedMonotoneWF.lean`; the all-upper-ideals interface is `FranklJoinImage.uniform_iff_projected_certificate_all` in `JoinImageEquivalenceWF.lean`. The Lean development realizes the amplified family as actual finite sets, checks union closure and nonempty support, counts its distinct rows and every occurrence, proves a finite rank-gap bound and empirical sampling for arbitrary real weights, and uses geometric Hahn–Banach to establish the finite minimax certificate. It uses Lean 4.36.0 and mathlib revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, with only the standard axioms `propext`, `Classical.choice`, and `Quot.sound`.

Historical context: [Poonen's 1992 *Union-closed families*](https://doi.org/10.1016/0097-3165(92)90068-6) characterizes Frankl-complete families with weights testing **all** compatible union-closed families. That is not the same criterion: compatible families can be arbitrary unions of masked images, whose overlapping upper portions get counted only once. Our tests concern each individual image or its upper ideals. [The Polymath11 FUNC4 discussion](https://gowers.wordpress.com/2016/02/22/func4-further-variants/) discussed moving centroids by joining with a fixed set (Guntram and Tobias Fritz, 7 May 2016), and separately the ordinary-to-increasing-weight implication (Fritz, 18 March 2016). This notebook records the simultaneous certificate argument without claiming historical priority.

The common abundance constant remains undetermined; in particular no new one-half lower bound or Frankl counterexample is claimed.
