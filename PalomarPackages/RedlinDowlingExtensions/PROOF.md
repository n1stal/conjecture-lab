# Asymptotic enumeration of ternary Dowling extensions

**Theorem.** Write $E_n$ for the number of single-element extensions of the rank-$n$ Dowling geometry $DG(n,\mathbb F_3^\times)$ in the sense of Redlin Hume's thesis. Then
$$
\log_2 E_n=(1/2+o(1))n2^{n-1}.
$$
This resolves Conjecture 10.0.2 in Shayla Redlin Hume, *Enumerating matroid extensions*, University of Waterloo, 2023, p. 127. The lower bound already follows from her Theorem 10.0.1 on scarce extensions. The new result is the matching upper bound for **all** extensions.

## 1. Linear subclasses and ternary normals

Represent the ternary Dowling geometry using the projective classes of nonzero vectors with at most two nonzero coordinates: the axes and signed pairs $e_i\pm e_j$. For a subspace $U\subseteq\mathbb F_3^n$, write $D(U)$ for the span of all these ground vectors in $U$. The matroid hyperplanes are exactly the subspaces $U$ with dimension $n-1$ and $D(U)=U$. In fact, every ordinary linear hyperplane is so spanned. Given a nonzero normal $f\in\mathbb F_3^n$, pick $j$ with $f_j\ne0$. The vectors $e_i-(f_i/f_j)e_j$ for $i\ne j$ span the kernel of $x\mapsto f\cdot x$. The two normals $f,-f$ define the same hyperplane.

By the classical linear-subclass theorem (Crapo; thesis Theorem 3.1.1), extensions correspond to sets $\mathcal H$ of hyperplanes closed under the following condition: if distinct members $U,V$ meet in a matroid flat of rank $n-2$, then every matroid hyperplane containing that flat is in $\mathcal H$. In the vector model the condition is exactly $\dim D(U\cap V)=n-2$, and the required hyperplanes contain $D(U\cap V)$. Each class $\mathcal H$ thus determines a sign-symmetric set $B\subseteq\mathbb F_3^n\setminus\{0\}$ of normals, injectively.

**Lemma 1.** If $f,g\in B$ and their supports are disjoint, or if their supports agree and $f\ne\pm g$, then $f+g\in B$.

**Proof.** In either case, all coordinate columns $(f_i,g_i)$ are zero or multiples of two independent columns, say those at positions $p,q$. For disjoint supports these directions are the two axes. For equal supports they are the diagonal and antidiagonal, both present because $f\ne\pm g$. The common kernel has codimension two. Write $(f_i,g_i)=c_i(f_{r_i},g_{r_i})$ with $r_i\in\{p,q\}$, allowing zero coefficients. The vectors $e_i-c_ie_{r_i}$ lie in the common kernel and have support at most two. They span it: from any vector $x$ in the common kernel subtract the combination of these vectors with coefficients $x_i$. The remainder is supported on $p,q$ and the two independent normal equations force it to vanish. Thus the hyperplanes meet in a matroid rank-$(n-2)$ flat. Their sum normal is nonzero and defines a hyperplane containing the common kernel, so the subclass condition gives the lemma. Negatives and differences follow by sign symmetry. $\square$

## 2. Atom encoding

Call $f\in B$ an atom if it is not a sum of two members of $B$ with disjoint supports. Since zero is absent, each such decomposition strictly decreases support size. Recursively, every vector of $B$ is a sum of atoms.

**Lemma 2.** At most one sign class of atoms can have a given support.

**Proof.** If $f,g\in B$ share a support but differ up to sign, both $f+g$ and $f-g$ are in $B$ by Lemma 1. Their supports are disjoint over $\mathbb F_3$ and
$$
f=-(f+g)-(f-g).
$$
Both summands belong to $B$, so $f$ is not an atom. $\square$

Record the subset $F$ of full-support vectors in $B$, using at most $2^n$ bits. Write $C$ for $F$ together with all sums $f+g$ of $f,g\in F$ such that $f\ne\pm g$. By Lemma 1, $C\subseteq B$ and it is known from the record.

**Lemma 3.** If complementary supports both occur in $B$, every vector in $B$ supported on either of them belongs to $C$.

**Proof.** Take $f,g\in B$ with complementary supports. Their sums and differences have full support and are in $F$; they are distinct up to sign since neither $f$ nor $g$ is zero. Their negatives are also in $F$. The preceding identity gives $f\in C$; swapping the roles gives $g\in C$. The argument applies to any vector on either support. $\square$

Per complementary pair of supports one needs, therefore, to record at most one sign class of atoms outside $C$. To reconstruct $B$, start with $C$ and both signs of each recorded atom. Form disjoint-support sums recursively. This produces a subset of $B$ and contains every atom (including those in $C$), hence equals $B$. The encoding is injective.

## 3. Counting and asymptotics

Choose a distinguished coordinate $p$. Each complementary pair has a unique member $S\ni p$; put $s=|S|$. The record for that pair has at most
$$
1+2^s+2^{n-s}\le 2^{\max(s,n-s)+2}
$$
possibilities (the count intentionally does not divide by sign symmetry). Consequently,
$$
\log_2 E_n\le 2^n+\sum_{S\ni p}\bigl(\max(|S|,n-|S|)+2\bigr).
$$
Among all $2^n$ subsets, the sum of $(2|S|-n)^2$ equals $n2^n$ by Bernoulli variance (or induction). Cauchy–Schwarz bounds the sum of absolute deviations by $\sqrt n\,2^n$. Since there are $2^{n-1}$ subsets containing $p$, and
$\max(s,n-s)=n/2+|2s-n|/2$, we obtain
$$
\begin{aligned}
\log_2 E_n
 &\le 2^n+(n/2+2)2^{n-1}+\tfrac12\sqrt n\,2^n\\
 &= n2^{n-1}\bigl(1/2+O(n^{-1/2})\bigr).
\end{aligned}
$$
Theorem 10.0.1 of Redlin Hume supplies the lower bound $n2^{n-1}(1/2+o(1))$ for the base-two logarithm of the number of scarce extensions alone, which cannot exceed $E_n$. Squeezing proves the claimed asymptotic. $\square$

## 4. Formal scope and attribution

Lean verifies the full new upper bound, not simply abstract closure encoding. The model uses sparse spans in finite-dimensional ZMod 3 vector spaces, and the actual hyperplanes, modular intersection dimension and linear-subclass conditions described above. Every nonzero normal gives such a hyperplane, and every such hyperplane has a nonzero normal. The selected theorem **DowlingExtensions.subclass_count** gives the finite bound, and **DowlingExtensions.subclass_log_upper** the eventual upper bound in the exact source normalization. The classical bijection with matroid extensions and the source's established lower bound are cited mathematical inputs; no new Lean proofs of those established results are claimed. Thus the complete conjecture follows from the mechanized new upper bound and the cited prior results. The result is not about coextensions, other field sizes, or a fixed rank.

## References

- Shayla Redlin Hume, *Enumerating matroid extensions*, University of Waterloo, 2023, [thesis record](https://uwspace.uwaterloo.ca/items/6beb66c9-6da5-425e-90e9-74df74e472c6), [PDF](https://dspacemainprd01.lib.uwaterloo.ca/server/api/core/bitstreams/1f9d04c8-605a-4bab-8fa4-a1b65cced5fd/content#page=137). Theorem 3.1.1 (Crapo correspondence); Theorem 10.0.1, p.126 (prior lower); Conjecture 10.0.2, p.127.
- Henry H. Crapo, *Single-element extensions of matroids*, Journal of Research of the National Bureau of Standards B, 69B (1965), 55–65.

Research and formalization used OpenAI Codex and Dot agents, directed by Jaime Nistal. No original-author endorsement or human peer review is claimed.
