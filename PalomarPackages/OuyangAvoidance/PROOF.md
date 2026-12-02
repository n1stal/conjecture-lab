# Logarithmically large avoiding sets for matching-restricted sums

**Jaime Nistal**, with OpenAI Codex (AI research and formalization contributor).

## Problem and result

Minghui Ouyang, [On restricted sumsets with bounded degree relations](https://arxiv.org/html/2503.09121v3), Mathematika 71 (2025), e70045, [DOI](https://doi.org/10.1112/mtk.70045), asks in Section 5 for constructions with unbounded avoiding-set cardinality in the matching-restricted regime where the sizes of the two summands add up to more than the prime modulus. Remark 4.2 proposes extending the three-element private-translate construction of Lemma 4.1 to at least four elements, while maintaining density greater than one half.

For finite sets A,B in Z/pZ and a matching R contained in A×B, define

A +_R B = {a+b : a ∈ A, b ∈ B, (a,b) ∉ R}.

We prove the following stronger quantitative statement.

**Theorem.** For every integer k≥0 and every modulus p≥4·9^k, there are equally sized subsets A,B of Z/pZ and a bijective matching R between them such that

* |A|+|B|>p;
* |A +_R B|≤p−k−1.

Consequently, for prime p tending to infinity, the maximum possible avoiding-set cardinality in this regime grows at least logarithmically. In particular it is unbounded. We do not claim an optimal growth rate. The proof is valid for composite moduli as well.

For example, k=3 gives at least four omitted residues for every prime p≥2916. This is not merely a finite instance: the construction works for arbitrarily many shifts.

## 1. Recursive private translates

Call a translate t+F *private* for a point a in a set S if (t+F)∩S={a}.

For nonnegative integers define the predicate G_0(a)=true. Inductively put

G_{k+1}(a) iff (a≡2 mod 3) or (a≡0 mod 3 and G_k(a/3)),

where a/3 is integer division. Write S_k={a≥0:G_k(a)}, and set

F_0={0},   F_{k+1}=3F_k ∪ {1}.

Thus F_k consists of zero and the first k nonnegative integer powers of 3, so |F_k|=k+1 and F_k⊂[0,3^k).

**Lemma 1.** Every a∈S_k has a private translate t+F_k with t≥0 and t≤a.

**Proof.** For k=0, choose t=a. Suppose the assertion holds for k. If a≡2 mod 3, put t=a−1. Then t≡1 mod 3, so every element of t+3F_k is outside S_{k+1}, and t+1=a is in S_{k+1}. Otherwise a=3a' with a'∈S_k. Pick a private translate t'+F_k for a' and set t=3t'. The points of t+3F_k meet S_{k+1} exactly at a, by the induction hypothesis, while t+1≡1 mod 3 is outside S_{k+1}. Both choices satisfy 0≤t≤a. ∎

**Lemma 2.** S_k is periodic of period q=3^k and has exactly (q+1)/2 elements in each period. More generally, for every nonnegative integer N,

|S_k ∩ [0,qN)| = (q+1)N/2.

**Proof.** The base case k=0 is immediate. Periodicity follows by induction since adding 3^(k+1) preserves the remainder modulo 3 and adds 3^k to the quotient. For the cardinality recurrence at level k+1, there are exactly 3^k N points congruent to 2 modulo 3 in [0,3^(k+1)N), and the points congruent to zero are in bijection with S_k∩[0,3^k N). Thus the count is

3^k N+(3^k+1)N/2 = (3^(k+1)+1)N/2.

The two included residue classes are disjoint. ∎

The density of S_k is (q+1)/(2q)>1/2 for every k. Extending its periodic pattern to negative integers preserves the private-translate property, since one can translate any point by a multiple of q to a nonnegative representative, apply the lemma, and translate back. This answers Remark 4.2 for arbitrarily large |F|.

In concrete terms, for k=3 one period is q=27, F={0,1,3,9}, and S mod 27 is {0, 2, 5, 6, 8, 11, 14, 15, 17, 18, 20, 23, 24, 26}. The recursive definition, rather than this illustration, is the proof.

## 2. Transfer to a finite prime field or residue ring

Fix k≥0, q=3^k, p≥4q². Put d=⌊p/q⌋ and N=d−1. Since d≥4q, N≥2q.

Let A_int=S_k∩[0,qN). For each a∈A_int choose one private t(a) supplied by Lemma 1. The map t is injective on A_int: if t(a)=t(a'), the same translate has intersection with S_k both {a} and {a'}, giving a=a'.

The inequalities

0≤a<qN,   0≤t(a)≤a,   0≤f<q (f∈F_k)

imply a,t(a),f<p and t(a)+f<qN+q=qd≤p. Thus the integers involved in the following transfer never wrap in the sum t(a)+f.

Define modulo p:

A={a : a∈A_int},
B={−t(a) : a∈A_int},
R={(a,−t(a)) : a∈A_int}.

Both images are injective, because every integer before reducing is in [0,p) and t is injective. Thus R is a bijective matching between A and B, and

|A|=|B|=(q+1)N/2.

Write p=qd+r with 0≤r<q. Then

p = qN+q+r < qN+2q ≤ (q+1)N = |A|+|B|.

Now suppose an allowed pair (a,−t(a')) has sum equal modulo p to f∈F_k. It follows that a≡t(a')+f (mod p). Both sides lie in [0,p), so the equality is exact in the integers. But a∈S_k and t(a')+F_k meets S_k only at a'. Hence a=a', meaning the pair belongs to R, a contradiction.

Therefore the k+1 distinct residues from F_k are all omitted by A+_R B. This proves the theorem.

For p≥4, choose k=⌊log_9(p/4)⌋; then the avoiding-set size is at least 1+⌊log_9(p/4)⌋, which is Ω(log p). ∎

## 3. Scope and provenance

Ouyang already provided a density-greater-than-one-half construction for three shifts, and credited Lev for earlier examples. The new ingredient here is the recursive residue-class construction preserving density greater than one half for arbitrarily many shifts, coupled with the wrap-free truncation. The remaining low-total-cardinality range of Lev's conjecture is not resolved by this work. Ouyang's Conjectures 1.10 and 1.13 are likewise not addressed.

The latest version of Ouyang's preprint is dated September 4, 2025. Searches of the current literature on December 2, 2026 using the author, title, and matching-restricted avoiding-set terminology did not identify a superseding resolution. This is a documented novelty check, not a guarantee of exhaustive bibliographic coverage.

## 4. Formal verification

Solution.lean proves the finite statements directly, including the recursive cardinality count, existence and injectivity of private translates, and the modular transfer. The selected theorems are:

* OuyangAvoidance.unbounded_avoidance — for each m, all sufficiently large primes admit at least m omitted residues;
* OuyangAvoidance.logarithmic_avoidance — for every p≥4·(3^k)^2, at least k+1 omitted residues;
* OuyangAvoidance.restricted_bound — the explicit restricted-sumset cardinality bound;
* OuyangAvoidance.periodic_private — the arbitrary-size periodic private-shift construction in the natural-number model.

Checked in Lean 4.36.0 with pinned Mathlib, strict warnings-as-errors. The solution has no sorry, custom axioms, or computational assumptions; the selected theorems use only propext, Classical.choice, and Quot.sound. The separate Challenge.lean contains the intentional theorem stubs for independent comparator verification.

No human peer review or author endorsement is claimed.
