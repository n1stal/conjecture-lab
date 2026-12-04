# Cross-intersecting subfamilies of hereditary families: the three Borg conjectures

Private mathematical checkpoint, 4 December 2026 UTC. Independent mathematical audit by the Frankl research worker has passed. No public priority claim, external submission, or Lean verification at this stage.

## Exact target and credit

Peter Borg, *Cross-intersecting sub-families of hereditary families*, Journal of Combinatorial Theory, Series A **119** (2012), 871–881, [DOI:10.1016/j.jcta.2011.12.002](https://doi.org/10.1016/j.jcta.2011.12.002). The author's [final manuscript](https://staff.um.edu.mt/peter.borg/publications/x-int%20fam%20her_final.pdf) includes Conjectures 3.1 and 3.2 on p.4 and Conjecture 3.5 on p.5. Their exact mathematical statements, in paraphrase, are:

Let D be a hereditary family on a finite ground X (all subsets of any member again belong to D), with m=|D| and M=max_x |{A∈D:x∈A}|, interpreted as zero for empty ground. Let F_1,...,F_k be subfamilies of D satisfying A∩B≠∅ for A∈F_i, B∈F_j, i≠j. Neither individual intersection within one family, distinctness of the families, nor their nonemptiness is required.

* Conjecture 3.5: for k≥2, the product of the k cardinalities is at most M^k, attained by k copies of a largest star.
* Conjecture 3.2: for k≥1, D nonempty and D≠{∅}, the maximum sum is max(m,kM), attained by (D,∅,...,∅) or k copies of a largest star, respectively.
* Conjecture 3.1: for k≥|X|+1 under the same nontriviality condition, the maximum sum is kM. This follows from 3.2, because m≤1+|X|M≤(|X|+1)M.

The integer inequalities stated below also cover degenerate D=∅ and D={∅}. In the star-free ground-zero case, the product optimum is zero for k≥2 and the degenerate zero-star family can be taken empty. For the sum, the single-family construction achieves m regardless of ground.

The decisive published-input idea is the spectral proof of Chvátal's conjecture by **David Ellis, Yuval Filmus and Ehud Friedgut**, [arXiv:2609.28404v3, §2](https://arxiv.org/pdf/2609.28404v3), 22 October 2026. Chvátal was first proved by **Fan Chang, Hong Liu and Miao Liu**, [arXiv:2609.19123](https://arxiv.org/abs/2609.19123), 16 September 2026. The present proof uses the asymmetric version of the EFF multiplier and then a tensor argument using the now-established Chvátal theorem (already an immediate corollary of the asymmetric proof by taking the two families equal). It is not an independent discovery or new proof of Chvátal's conjecture itself.

## 1. Exact two-family product bound

Write N=2^|X| and define the Walsh characters chi_T(S)=(-1)^|S∩T|. For an arbitrary real function f on the full cube, write fhat(T)=N^-1 sum_{S⊆X} f(S)chi_T(S). The usual finite identities are orthogonality sum_T chi_T(S)chi_T(R)=N·1_{S=R}, chi_T(S xor R)=chi_T(S)chi_T(R), and Parseval sum_T fhat(T)^2=N^-1 sum_S f(S)^2. These can be proved directly by toggling any coordinate of S xor R for orthogonality and summing.

Suppose A,B⊂D are cross-intersecting. If either is empty, the bound is immediate. Otherwise no member of either family is ∅. Let U be the upward closure of A on the full cube, let V={T⊆X:X\T∉U}, and set alpha=|U|/N, beta=1-alpha. Then 0<alpha,beta<1 (U contains X but not ∅). Every B∈B meets every A∈A, so B∈V. Define h=1_U-alpha, whose expectation is zero and whose second moment is alpha beta.

Take the real symmetric matrix H on the full cube, H(S,R)=hhat(S xor R), i.e. the Fourier multiplier with eigenvalue h(T) on each Walsh character chi_T. Write H_D for its restriction to indices in D. We prove the two bounds

    |A| beta^2 + |B| alpha^2 ≤ sum_{S,R∈D} H(S,R)^2 ≤ 2M alpha beta.     (1)

For the right bound, group the sum by T=S xor R. At T=∅ its Fourier coefficient is zero, and for T≠∅, choose any i∈T. The involution S↦S xor T swaps membership of i and preserves the collection {S∈D:S xor T∈D}. Thus its cardinality is twice the number of its members containing i and is at most 2M. Parseval now proves the right bound.

For the left bound, let p_C(S)=1_{S⊆C} for C∈D. Heredity makes each p_C supported on D. Its Fourier transform vanishes unless the frequency T is disjoint from C: if i∈T∩C, toggling i within the sum over S⊆C pairs terms of opposite sign. Define q_C(S)=chi_X(S)p_C(S); its Fourier transform therefore vanishes unless T⊇C, because multiplication by chi_X translates frequency by X. The following two statements use different source families:

* For C∈A, h(T)=beta on every T⊇C, hence H q_C=beta q_C.
* For C∈B, every T disjoint from C misses U (since C meets every member of A), hence h(T)=-alpha on the Fourier support of p_C, and H p_C=-alpha p_C.

Their restrictions to D retain these eigen-equations. Each of the two displayed families of eigenfunctions is linearly independent. Indeed, if a linear combination of distinct p_C is zero, select an inclusion-maximal C with nonzero coefficient and evaluate at S=C: only coefficients of supersets can contribute, so that coefficient vanishes. The same holds for q_C since multiplying pointwise by chi_X is invertible. The eigenvalues beta and -alpha are distinct; consequently H_D has these two multiplicities. The trace-square identity for a real symmetric finite matrix (or elementary Gram-Schmidt within eigenspaces and Bessel's inequality) yields the left bound in (1).

Divide (1) by alpha beta. The result is stronger than the desired product inequality:

    |A| beta/alpha + |B| alpha/beta ≤ 2M.

The arithmetic-geometric mean bound for these nonnegative terms yields |A||B|≤M^2. This proves the two-family case, all hereditary D including empty or trivial (handled above).

For k≥2, apply this pair theorem cyclically to (F_i,F_(i+1 mod k)) and multiply. Every family size occurs twice, even for k=2 (two directed copies), yielding (prod_i |F_i|)^2≤M^(2k), hence prod_i |F_i|≤M^k. This is Borg's Conjecture 3.5 in full. A largest star repeated k times achieves equality; when M=0 every size product is zero because two nonempty families cannot cross-intersect in D⊂{∅}.

## 2. Exact sum via a tensor of the same downset

Define W=union_i F_i, and I={A∈W: A∩B≠∅ for every B∈W}, with B0=W\I. The definition tests self-intersection too, so no empty row belongs to I. The family I is intersecting and every member of I meets every member of W. Each member C of B0 belongs to at most one of the F_i. Indeed if it belongs to two distinct ones and D'∈W is disjoint from C, choose an occurrence of D'; one of the two occurrences of C has a different family index, contrary to cross-intersection. Thus
    sum_i |F_i|≤k|I|+|B0|.                                      (2)

Use a disjoint copy X' of X. View D×D as the family {A∪B': A,B∈D}, with B' the copied row. It is an actual hereditary family of m^2 distinct rows, whose largest star has size exactly mM: in either copy any coordinate's star has cardinal m times the corresponding star in D, and those are all coordinates.

Fix a largest star S in the second copy (if M=0, set S=∅). Then
    J=(I×D) ∪ (B0×S)
is an intersecting subfamily of D×D. Two rows whose first component involves I intersect there. If both have first component in B0, they intersect in the second-copy star. Its size is m|I|+M|B0|, since the first-component sets I,B0 are disjoint. Apply the two-family product bound to J,J (equivalently the already established Chvátal theorem) to obtain
    m|I|+M|B0|≤mM.                                             (3)

If D is empty or M=0 then I is empty, (2) already gives sum≤m; so assume m,M>0. If kM≥m, multiply (3) by k and use m|B0|≤kM|B0| to obtain m(k|I|+|B0|)≤kmM. If kM≤m instead multiply (3) by 1 and use Mk|I|≤m|I| to obtain M(k|I|+|B0|)≤mM. Divide by the positive cardinal factor and combine with (2). This proves the exact sum bound max(m,kM), and two explicit configurations attain the maximum. It solves both parts of Conjecture 3.2. The elementary star cover bound at the start yields 3.1 as a corollary.

Equation (3) also identifies Borg's 2014 parameter beta(D,1)=M/m on nontrivial hereditary families (when the nonintersecting remainder is nonempty, divide by its size). His convention tests distinct rows only; the case where the union is {∅} has an empty remainder by his convention, and its beta is defined directly as M/m. Thus this convention has no effect on the stated optimum; the main proof does not rely on the parameter equality.

## 3. Bounded priority audit, 4 Dec 2026

- Original 2012 final manuscript, pp.4–5, explicitly poses all three conjectures and proves only stated special cases (Theorem 3.11 for compressed D and k≥n+1; common-base-element case; sum k=2). The original abstract gives the sharp threshold for the sum and the all-k product conjecture. Proposition 3.6 already provides the pair-to-all-k reduction, duly credited.
- The companion 2014 paper *The maximum sum and maximum product of sizes of cross-intersecting families*, Eur. J. Comb. 35, 117–130, [DOI:10.1016/j.ejc.2013.06.029](https://doi.org/10.1016/j.ejc.2013.06.029) studies the general nonstar extremal parameter but is not a direct solution of all arbitrary hereditary families. Related 2016 weighted cross theorems ([DOI:10.1112/jlms/jdw067](https://doi.org/10.1112/jlms/jdw067), [DOI:10.37236/5782](https://doi.org/10.37236/5782), [arXiv:1605.08752](https://arxiv.org/abs/1605.08752)) impose additional hypotheses or concern structured families; those do not supply the exact full target as far as this bounded check found.
- The main CLL [arXiv:2609.19123](https://arxiv.org/pdf/2609.19123), EFF [arXiv:2609.28404v3](https://arxiv.org/pdf/2609.28404v3), and Keevash [arXiv:2609.23595](https://arxiv.org/pdf/2609.23595) texts were checked: no explicit statement referring to Borg or to cross-intersecting subfamilies was located in any (document searches for “Borg” and “cross”). EFF's exact symmetric proof is the important source to credit. Its proof of Chvátal with the same trace technique is indisputably earlier.
- Targeted post-16-Sep-2026 web searches for Borg, cross-intersecting hereditary families, Chvátal implications, Conjectures 3.2/3.5, and spectral cross extensions retrieved the original papers, related uniform-level work, and an [open entry](https://magazine.gewu-lab.ai/en/problems/math-orp-2364) explicitly dated 4 Sep 2026. The latter predates Chvátal's proof, so its status is stale and cannot certify novelty. No matching post-September explicit general result was located in this bounded search. A specialist review is necessary before any first-solution or originality language.
- The new proof is an exceedingly short application of the new ideas establishing Chvátal. The sum in particular is a direct corollary of any proof of Chvátal by the tensor trick. Even if the conjectures were not explicitly recorded as settled thereafter, these should be described as grouped consequences/extensions of the Sept2026 work, not as a claim of independently resolving Chvátal itself or as separate publication entries to increase count.

This target is not the much stronger **uniform-level** Borg/Holroyd–Talbot conjecture (in which all maximal faces of a hereditary family have size at least 2k and one restricts every family to its k-th level). That distinct conjecture remains open; none of the above uses or supplies a k-level spectral trace argument.
