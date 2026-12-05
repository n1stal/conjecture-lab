# Source and scope

[Benkoski and Erdős (1974), p. 620](https://www.renyi.hu/~p_erdos/1974-24.pdf#page=4) conjectures ordinary reciprocal convergence for each of two primitive sequences, and asks for stronger rapid counting decay. This package negates the first ordinary convergence conjecture itself. The first primitive sequence consists of positive integers whose full set of positive divisors admits two distinct subsets having equal sums, but every proper divisor has no such collision.

[Literal source predicates](source/BE1974Base.lean): HasP uses actual finite subsets of Nat.divisors, PrimitiveBad quantifies every smaller positive divisor via m | n and m<n, SquarefreeBad adds literal Squarefree. All reciprocal masses are on actual finite sets of literal primitive numbers; the final Summable propositions range over the literal subtypes. No divisor proxy is substituted.

[Full final module](source/BE1974OrdinaryFinal.lean):
* `ordinary_rough_tail`: for each natural prime cutoff T there is a finite set of squarefree primitive bad integers, all of whose prime factors exceed T, with ordinary reciprocal mass greater than 1/2.
* `ordinary_rough_reciprocal_unbounded`: for each T and real B there is such a finite set with ordinary reciprocal mass exceeding B.
* `ordinary_squarefree_reciprocal_diverges`: literal `¬ Summable (fun u : {u : ℕ // SquarefreeBad u} => (u.val:ℝ)⁻¹)`.
* `benkoski_erdos_1974_reciprocal_false`: literal `¬ Summable (fun u : {u : ℕ // PrimitiveBad u} => (u.val:ℝ)⁻¹)`.

The last two imply falsity of the original universal rapid-counting conjecture for the same u-sequence (by ordinary summation by parts, e.g. every k>1; the earlier counting Lean endpoint remains separately archived). The quantitative lower bounds Ω(log log log x) for reciprocal partial sums and positive limsup A(x)log x log log x/x in the manuscript are mathematical supplements only. The v-sequence for P′, primitive pseudoperfect-number question, and matching upper estimates are outside this proof. [Axiom lists](FINAL-AXIOMS.txt).
