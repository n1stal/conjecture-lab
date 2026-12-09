# The Fano matroid and all simple binary matroids have classical basis quantum symmetry

**Jaime Nistal · Conjecture Lab · AI-assisted research with OpenAI Codex**  
**Released 9 December 2026.** Mathematical proof independently audited twice; novelty is provisional, not externally peer reviewed. Native Lean verification is pending.


## Exact original target and antecedents

Daniel Corey, Michael Joswig, Julien Schanz, Marcel Wack, Moritz Weber, *Quantum automorphisms of matroids*, arXiv:2312.13464v1 (2023), Journal of Algebra 667 (2025), 480–507, DOI 10.1016/j.jalgebra.2024.11.036. Primary https://arxiv.org/html/2312.13464v1 . Appendix A lines 629–631 explicitly identifies the Fano matroid as a failed noncommutative Gröbner computation, absent from both basis and circuit commutativity tables. Example 2.2 lines 119–126 defines its seven labelled points precisely as all nonzero vectors of F_2^3; Example 7.4 lines 550–564 identifies its seven nonbases 123,145,246,356,347,257,167 and exact hexadecimal encoding 3f7eefd6f.

Julien Schanz, *Quantum Symmetries of Combinatorial Structures*, 2026 publicly indexed dissertation, §6.5 printed p136 (PDF p146), https://publikationen.sulb.uni-saarland.de/bitstream/20.500.11880/40924/1/Dissertation_UdS_Schanz.pdf#page=146 confirms the Fano computation exceeded 1024 GB RAM on TU Berlin HPC. The preceding paragraph gives the wider computation times and hardware. This is a concrete unresolved named case with explicit prior failed attempts, not a numbered conjecture. Exact primary dissertation text indexed on this one page; full PDF retrieval returned inaccessible and was not bypassed.

The original Theorem 5.3 requires girth >=4, excluding Fano's seven 3-circuits; its elementary proof kills all distinct-output triple terms directly. Our stronger theorem below allows *all* simple matroids with lines of size at most three, including all simple binary matroids regardless of girth. The new step treats the previously surviving dependent triple by a second row-sum identity.

The original equations (3.1), (3.4), (4.1), Definition 4.3 and Theorem 4.5 (HTML lines133–151, 195–199, 210–245, 273–297) are algebraic quotient definitions, not merely C*-algebra generators: an arbitrary unital complex involutive algebra, selfadjoint idempotents, pairwise orthogonal distinct entries in each row/column, row/column sums 1, and ordered tuple monomial zero when one tuple has and the other lacks the designated property. Repeated tuples are explicitly dependent. Circuit tuples have no repeated entries except a length-two repeated nonloop; that exception does not apply to length-three or length-four tuples below. All proofs here use only these exact algebraic relations, no positive norm, trace, Hilbert representation or commutation assumed implicitly.

## 1. General stronger theorem

Let M be any finite simple matroid whose every rank-two flat has at most three elements. Then the universal basis and independent-set quantum automorphism involutive algebras in Corey et al are both canonically C(Aut(M)), with their original coproduct. In particular this holds for every finite simple binary matroid, so also for all binary projective geometries, all simple graphic and cographic matroids, and all simple regular matroids.

### Proof of commutativity from triple relations

Work in any unital complex involutive algebra R with a magic matrix (u_ab) indexed by E = ground set M, satisfying independent triple mismatch. This means that the ordered product u_ab u_cd u_ef is zero if the input triple (a,c,e) is dependent and the output triple (b,d,f) is independent, or vice versa. The independent tuple quotient has exactly these relations (among others).

If a=c or b=d, u_ab and u_cd commute by equality or row/column orthogonality. Thus assume a!=c and b!=d. Put p=u_ab, q=u_cd. By row sum at a,
    pq = sum_{x in E} p q u_ax.
We prove every term x!=b vanishes.

* If x=d, q u_ad=0 by column orthogonality.
* If x differs from b,d and {b,d,x} is independent, the input (a,c,a) is dependent since a is repeated, so p q u_ax=0 by the defining ordered triple mismatch.
* Otherwise b,d,x are three distinct dependent points. Since M is simple, {b,x} is independent of rank 2, and its closure L=cl({b,x}) is a rank-two flat containing d. This closure has at most three points, so L={b,d,x}. Now insert the full row sum over c between p and u_ax:
    0 = p u_ax = sum_{y in E} p u_cy u_ax.
  For y=b the first two factors are orthogonal in column b; for y=x the last two factors are orthogonal in column x. For y outside {b,d,x}, y is outside cl({b,x}), and therefore the output (b,y,x) is independent while (a,c,a) is dependent. Its summand vanishes by the same ordered triple relation. The only surviving term is y=d; hence p q u_ax=0.

Consequently pq=pqp. Since p and q are selfadjoint, taking the involution yields qp=pqp, so pq=qp. Every generator pair commutes.

This proof is valid also at rank <=2. If rank2, there are at most three elements by the hypothesis, and the third distinct point is treated by the second row sum; if rank <=1 simplicity gives at most one point. No missing tuple-length issue: for |E|<3 there is no third distinct output, and only orthogonality is used.

### Basis quotient and identification of group

Original Theorem 4.5 identifies independent-set and basis quantum automorphism quotients; self-contained argument: for a tuple of length k<r that is independent, append a completion to a basis. For a dependent tuple of length k, all appended tuples remain dependent (including repeats). In the monomial for a mismatched length-k tuple multiply on the right by the row sums indexed by the independent completion, expanding in order; each summand then has a mismatched basis tuple and vanishes. If the independent tuple is on the output side, use column sums instead. Thus every independent-tuple mismatch follows from basis relations; the reverse inclusion is immediate. For rank0 both groups on the empty simple ground set are trivial. For k>r neither tuple is independent.

After commutativity, each permutation sigma:E->E gives the idempotent e_sigma=product_{a in E}u_{a,sigma(a)}. Expanding the product of all row sums yields sum_sigma e_sigma=1: noninjective choices vanish by column orthogonality. Distinct sigma give orthogonal idempotents. Each u_ab=sum_{sigma(a)=b} e_sigma. If sigma is not a matroid automorphism then some independent tuple maps to a dependent one or vice versa; e_sigma vanishes because it contains the corresponding mismatch monomial as commuting factors. Conversely each genuine automorphism sigma gives a scalar evaluation u_ab=1_{sigma(a)=b} satisfying every defining relation, which sends e_sigma to 1 and all other e_tau to 0. Therefore the e_sigma over Aut(M) are a linearly independent basis of orthogonal primitive idempotents and give exactly the algebra of complex functions on Aut(M), preserving involution and unit.

For conventional group multiplication by composition identify u_ab with the indicator of g(b)=a, i.e. choose the inverse of the row-to-column permutation sigma if necessary. Then Delta(f)(g,h)=f(gh) on coordinates matches Delta(u_ab)=sum_c u_ac tensor u_cb, so the identification preserves the original coproduct.

For a simple binary matroid, a binary linear representation has distinct nonzero vectors. The closure of two different nonzero vectors consists only of represented vectors in their two-dimensional F_2-span; its only nonzero vectors are the pair and their sum. Every line therefore has <=3 points. This proves the stated infinite-class corollary.

The hypothesis is genuinely broader than girth>=4: all simple girth>=4 matroids have lines <=2, whereas Fano and every binary projective geometry of rank>=2 have triangles. The condition cannot be universally relaxed to line size four: the uniform matroid U_{2,4} has noncommutative basis version as recorded in the original Appendix A and rank-two formula.

## 2. Resolve both literal Fano table columns

Set E=F_2^3 minus {0}, with independence given by linear independence. E has rank3, all pair closures are the triples {b,d,b+d}. By Section 1 the basis and independent-set algebras are C(Aut(F)).

For the circuit algebra, we prove directly that every basis tuple mismatch already vanishes, so the same commutativity follows. Take an ordered independent triple (a,c,e), and an ordered dependent triple (b,d,f). If its entries are distinct, the latter is a 3-circuit (all pairs independent), and the former is not a circuit. Their product vanishes by the circuit tuple mismatch. If the latter has a repeated entry, set z=a+c+e, a nonzero vector distinct from a,c,e since the latter form a basis. The four distinct input vectors (a,c,e,z) form a circuit: their sum is zero and none of the four triples is dependent, since a,c,e are independent and z has all three basis coordinates nonzero. For every y in E the output tuple (b,d,f,y) repeats an entry and is thus not a circuit tuple, length being four. Consequently
    u_ab u_cd u_ef = sum_{y in E} u_ab u_cd u_ef u_zy = 0.
If instead the input tuple is dependent and output tuple independent, use the identical argument with the two sides exchanged and the column sum indexed by the fourth output point. This shows all basis tuple relations in the original circuit quotient. (Equivalently original Thm4.7 applies because any three pairwise-intersecting nonconcurrent Fano lines cover only six points.) Applying Section 1 gives commutativity; the partition proof identifies the circuit algebra with the same classical function algebra, because circuit-preserving permutations and matroid automorphisms coincide. For Fano this equivalence is also immediate from preservation of 3-circuits by any circuit-preserving permutation and the fact that bases are exactly distinct triples not among these circuits.

Finally a permutation preserving Fano lines is exactly GL(3,2). Extend it by sigma(0)=0. For distinct nonzero b,d, preservation of the unique triple line through them implies sigma(b+d)=sigma(b)+sigma(d). The same holds when either is zero or b=d by characteristic 2. Thus sigma is additive, hence F_2-linear and invertible. Conversely every invertible linear map preserves all matroid independence. There are 7 choices for a first basis image, 6 for the second outside its one-dimensional span, and 4 for the third outside their two-dimensional span, giving 168. Over F_2, GL(3,2)=SL(3,2)=PSL(3,2), as the multiplicative scalar group is trivial. Thus both missing Fano table columns are explicitly classical **C(GL(3,2))**, 168-dimensional over C.

The original flats version is already classical for every matroid by its Theorem 4.8. Hence all four original variants coincide for Fano. No claim is made about noncommutativity of the distinct 2025 pointed-matroid game quantum automorphism algebra, nor about all circuit versions of simple binary matroids (free matroids show why that would be false).

## 3. Priority screen and scope

Corey et al's Theorem 5.3 proof (lines 368–401) explicitly uses girth>=4 to exclude dependent distinct triples. Its Appendix A separately documents Fano as missing. Schanz 2026 thesis confirms HPC failure; no evidence of an algebraic solution in either.

Corey–Schmidt–Wack *Matroid isomorphism games*, arXiv:2507.06225v1 (July 2025), https://arxiv.org/html/2507.06225v1 , defines a different quantum symmetry using pointed structures and graph game isomorphism; no matching text for "Fano" or "incidence graph" in full indexed HTML. The paper explicitly distinguishes its quantum groups from the earlier tuple quotient. No claim about its variant is made.

Schmidt *On the quantum symmetry of distance-transitive graphs*, Adv. Math. 368 (2020), DOI10.1016/j.aim.2020.107150, arXiv:1906.06537, §5.1 proves the Heawood graph has no quantum graph symmetry. This is not the literal Fano matroid tuple quotient, and predates the original explicit unresolved computation. It is not needed in the proof.

Expanded exact-title and formula web searches "Fano matroid quantum automorphism commutative", "simple binary matroid quantum symmetry", "matroid four-point line quantum automorphism", "three-point line quantum automorphism", and targeted site queries for Conjectures.io, TrureTuring, EvidencePress, Palomar, LeftToSolve surfaced the original paper, thesis, and distinct 2025 game work only, not any exact full proof of Fano or the stronger line-size theorem. This is a provisional priority search, not exhaustive. Current source search results are ordinary indexed public pages, no restricted-service bypass. LAIF arXiv:2612.01141 targeted find pending.

No numerical experiment, solver, C*-representation, positivity or computation is used. The proof self-contained from the exact original defining relations. 
