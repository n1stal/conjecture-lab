# Arbitrary signed systems: exact EKR bound and strict-EKR criterion

**Private mathematical draft, 2026-12-04; independently audited mathematical proof, not a Lean-verification or priority claim.** This is grouped with the Borg hereditary cross-intersection work, rather than a separate accumulation of claims. The proof is unconditional and uses only finite rational product-space identities. The weak EKR conclusion is already a consequence of the September 2026 weighted Chvátal theorem (see provenance); the strict equality analysis is the additional point.

## Exact source and theorem

P. Borg, *Intersecting Systems of Signed Sets*, Electronic Journal of Combinatorics **14** (2007), #R41, [DOI 10.37236/959](https://doi.org/10.37236/959), [author PDF](https://staff.um.edu.mt/peter.borg/publications/v14i1r41.pdf). The primary PDF, §1 pp.2–3 including Conjecture 1.4, defines the signed system on any finite set family, ignoring empty bases, and predicts both the EKR property and its strict version except for a precisely described binary exception. The definition of O_F(i) is the equal-incidence class of i: the coordinates j with F(j)=F(i), where F(i) consists of all base sets containing i.

The later literal restatement is P. Borg, *Intersecting sub-families of hereditary families*, Journal of the London Mathematical Society **79** (2009), 167–185, [DOI 10.1112/jlms/jdn062](https://doi.org/10.1112/jlms/jdn062), [author PDF](https://staff.um.edu.mt/peter.borg/publications/jdn062.pdf), Conjecture 6.1 (PDF pp.13–14). It expressly gives the binary exception as an if-and-only-if involving three distinct coordinates with the same incidence family and a maximum star. We prove that exact statement.

Let X be a finite ground set, F a finite nonempty family of nonempty subsets of X, k an integer at least 2, and [k]={0,…,k−1}. A signed row is a set of ordered pairs
```
p = {(i,p_i): i∈A},   A∈F,  p_i∈[k].
```
Two signed rows intersect if they assign the same label at some common coordinate. They need not have the same support size. A family I of signed rows is intersecting when every pair of rows intersects. (The nonempty-row convention makes this equivalent to the version quantifying also over a row against itself.)

For i∈X and a∈[k] write S_{i,a} for all signed rows containing (i,a). Its size is independent of a and equals
```
M_i = Σ_{A∈F: i∈A} k^{|A|−1},       M = max_{i∈X} M_i .
```
We prove:
1. Every intersecting I has |I|≤M; each largest star attains M.
2. Every maximum intersecting I is a largest star, **unless and only unless** k=2 and there exist three distinct coordinates i,j,l with F(i)=F(j)=F(l) and M_i=M.
3. In that exceptional case an explicit nonstar maximum is supplied. The statement does not say every maximum is nonstar in the exceptional case; the stars remain maxima.

The empty-base convention of the 2007 source permits discarding any empty base from F without changing the signed system. As usual the assertions about a maximum star center concern a nonempty signed system; a void signed system is a trivial size-zero case and has no nontrivial strict-EKR obstruction.

## 1. Full-word extension

Work on Ω=[k]^X with the uniform probability measure. Extend I to the subset U⊆Ω consisting of full labelings x which contain at least one signed row of I. If I=∅ the size bound is immediate, so assume I nonempty. Then U is nonempty. If x,y∈U, choose rows p,q∈I they extend; p and q share a signed coordinate, hence x and y agree somewhere. Thus U is intersecting in the Hamming sense.

Write α=|U|/|Ω| and β=1−α. The k translates of U by simultaneous cyclic addition of all labels modulo k are pairwise disjoint: if x belongs to two, two original words in U differ by a common nonzero label translation and therefore disagree everywhere. Consequently
```
0<α≤1/k≤1/2 .
```
Let h=1_U−α, centered in L²(Ω). Its squared norm is αβ.

## 2. Lower bound on conditional square mass

For each A∈F let I_A be the rows of I with support exactly A, of size m_A. Identify such a row p with its partial word in [k]^A. The conditional average h_A=E(h | x_A) is identically β on each such partial word, since its cylinder lies in U.

For every nonzero cyclic translation t of the labels, the cylinder defined by p+t misses U: every q∈I meets p at some common coordinate where p and q agree. Any extension of q must have the original p-label at that coordinate, whereas an extension of p+t has a different label. This argument does **not** assume q has support A; it uses actual pairwise intersection in I.

All km_A translated partial words p+t (including t=0) are distinct. Indeed, if p+t=q+t' with t≠t', then p,q disagree at every coordinate of A, impossible; for t=t', injection is obvious.

Taking normalized squared norm on the conditional probability space,
```
k^{|A|} E h_A² ≥ m_A [β²+(k−1)α²].
```
Sum over A∈F. The supports partition I without overlap:
```
Σ_A k^{|A|} ||h_A||² ≥ |I| [β²+(k−1)α²].               (L)
```

## 3. Upper bound by orthogonal product components

Here is the finite linear algebra explicitly. For each i∈X let E_i average only the i-coordinate, leaving all others fixed. Under normalized finite uniform summation, E_i is a self-adjoint projection; distinct-coordinate averages commute. For every T⊆X put
```
P_T = (∏_{i∈T}(Id−E_i))(∏_{i∉T} E_i),     h_T=P_T h.
```
Commutativity makes the order irrelevant. Each P_T is a self-adjoint projection and P_T P_S=0 for T≠S. Expanding ∏_i[E_i+(Id−E_i)] gives Σ_T P_T=Id. Thus h=Σ_T h_T and ||h||²=Σ_T ||h_T||². The empty component h_∅ is zero, since h has mean zero. The conditional averaging onto coordinates A is ∏_{i∉A}E_i. It fixes h_T when T⊆A and annihilates it otherwise. Therefore
```
||h_A||² = Σ_{T⊆A} ||h_T||² .
```
These facts require no analytic limit or spectral theorem. Equivalently, their matrix kernels are tensor products of the rational one-coordinate kernels 1/k and 1_{a=b}−1/k, whose multiplication identities can be checked by summing a single coordinate.

Reorder the finite sums. For nonempty T and any i∈T,
```
W_T := Σ_{A∈F: T⊆A} k^{|A|} ≤ Σ_{A∈F: i∈A} k^{|A|}=k M_i≤k M .
```
It follows that
```
Σ_A k^{|A|} ||h_A||²
 = Σ_{T≠∅} W_T ||h_T||²
 ≤ kM αβ .                                              (U)
```
Combining (L) and (U), and using
```
β²+(k−1)α²−kαβ = (1−kα)(1−2α) ≥ 0,
```
gives |I|≤M, because αβ>0. Largest stars attain this bound.

### Equality implications

Suppose |I|=M>0. Every intervening inequality must be equality. In particular (1−kα)(1−2α)=0. Together with α≤1/k and k≥2 this gives α=1/k, including k=2.

For each nonempty T with h_T≠0, equality in (U) forces W_T=kM. Since the weights k^{|A|} are strictly positive, for every i∈T we obtain M_i=M and every base A containing i contains T. Hence all coordinates of T have exactly the same incidence family:
```
i,j∈T  ⇒  F(i)=F(j),   M_i=M_j=M.                         (E)
```
This is already the correct equal-incidence notion in the original conjecture. In particular it is stronger than merely asserting that T is a common subset of the bases containing a chosen coordinate before proving that its star is maximum.

## 4. Hamming operator determines the active levels

Let R be the transition operator which, independently in every coordinate, replaces its label by a uniformly chosen *different* label. As a one-coordinate operation it is
```
(k E_i−Id)/(k−1) = E_i−(Id−E_i)/(k−1).
```
By finite product multiplication, R acts on h_T by
```
λ_T = (−1/(k−1))^{|T|}.
```
It fixes constants. Since U is Hamming-intersecting, no pair x,y both belonging to U disagrees everywhere, so
```
0=⟨1_U,R1_U⟩=α²+Σ_{T≠∅} λ_T ||h_T||².
```
At α=1/k,
```
α²−αβ/(k−1)=0.
```
For nonempty T we have λ_T≥−1/(k−1). As Σ||h_T||²=αβ, equality requires λ_T=−1/(k−1) whenever h_T≠0.

* If k>2, this means |T|=1. (Even levels have positive eigenvalue; every odd level ≥3 has strictly smaller absolute eigenvalue.)
* If k=2, this means |T| odd. If no maximum-star incidence class has at least three coordinates, (E) also forces |T|≤2. Therefore in this case too every nonzero component has singleton support.

In either nonexceptional case,
```
1_U(x)=α+Σ_i g_i(x_i)
```
with a centered function g_i on the labels at i. A {0,1}-valued sum of functions of separate variables can have nonconstant dependence on at most one coordinate: if two coordinate functions have positive differences d,e between some label choices, fixing all other coordinates gives values b,b+d,b+e,b+d+e, which include at least three different real numbers (take the smaller labels in function-value order). This contradicts the Boolean range. Since 0<α<1, there is exactly one nonconstant coordinate i. Moreover α=1/k, so precisely one of its k labels belongs to U. In other words U is the full cylinder x_i=a.

Every row p∈I extends to full words only inside that cylinder. Hence p must prescribe the pair (i,a): if i is absent, one can freely set it to another label, and if the wrong label is present every extension is outside. Thus I⊆S_{i,a}. Equality |I|=M and the star size bound then give I=S_{i,a}, a largest star.

## 5. The binary exception really occurs

Let k=2 and let i,j,l be distinct coordinates in the same incidence family, with M_i=M. All bases containing any of these three contain all three.

For each such base A take all its signed labelings for which at least two of i,j,l receive label 1. Their union J is an intersecting family: any two such labelings have a label-1 coordinate in common among the three. Exactly four of the eight triple labelings qualify, giving 2^{|A|−1} rows from each A and |J|=M.

J does not have a common signed pair. For a triple coordinate, among the four accepted triple labelings it sometimes has label 0 and sometimes label 1. Any other coordinate, when present, can take either value without affecting acceptance; if absent from any selected base it cannot be common anyway. Thus no signed pair occurs in every row of J. Hence J is a maximum nonstar family. This proves both directions of the strict criterion.

## 6. Theorem scope and antecedents

The exact original statement is the complete EKR/strict-EKR conjecture for arbitrary signed systems, not the uniform-level hereditary-star conjecture. There is no assumption of compression, uniformity, hereditary base family, or multiplicity of labelings. The exceptional incidence-family condition is the one stated in the 2007 source, and the proof gives the literal iff in the 2009 restatement.

The 2007 paper proves compressed-base cases and constructs the exceptional binary maximum. Classical uniform/full-level special cases are due to Meyer, Berge, Livingston, Deza–Frankl and others, as credited there and in the 2009 restatement. In later generalizations Borg explicitly links the weak signed EKR question to Kleitman's weighted extension of Chvátal's conjecture; see P. Borg, *Conjectures on intersecting families of sets*, European Journal of Combinatorics **32** (2011), 140–145, [author PDF](https://staff.um.edu.mt/peter.borg/publications/conjectures%20gen.pdf), especially the weighted conjecture and signed-set implication. The weak bound is consequently not claimed as independently novel following the September 2026 general weighted result. Specifically Chang–Liu–Liu, [arXiv:2609.19123](https://arxiv.org/pdf/2609.19123), Proposition 5.3, proves Kleitman's weighted statement for all nonnegative decreasing weights, which together with Borg 2011, Lemma 4.3, gives this weak signed EKR conclusion for all k. The finite orthogonal-projection argument above is a new derivation in our work, inspired by the Walsh-compressed approach of EFF, arXiv:2609.28404v3. The equality-level analysis is essential to the strict result.

A bounded targeted search for the exact original and later strict conjecture, including recent Chvátal papers and signed-systems terminology, found original/restated statements, special cases and weak weighted implications, but no independent explicit general strict classification. This is **not** a comprehensive priority clearance. In particular we do not make a public novelty or record claim based on absence of a search hit.

## Status

Complete paper-and-pencil argument. Independent adversarial mathematical audit by Frankl Ultra passed all of: shifted-cylinder disjointness and outside-U implication, ANOVA lower/upper and equality incidence comparison, Hamming eigenvalue filtering, Boolean additive classification, and exceptional construction. A finite-rational Lean implementation, if staged, remains source-only until the explicitly authorized serialized kernel verification. Do not confuse this with the separately completed earlier mechanically verified union-closed work.
