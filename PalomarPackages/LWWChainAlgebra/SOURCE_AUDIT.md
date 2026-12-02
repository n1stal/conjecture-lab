# Source and scope audit
Gary Lazzaro, Max Wakefield, Jason Weiss, *Chain characteristic polynomials
of matroids*, arXiv:2508.04789v1 (6 August 2025), §4.2, Problem 4.2:
https://arxiv.org/html/2508.04789v1

The source asks for a multigraded algebra associated to a matroid whose
Hilbert series is the sign-adjusted chain characteristic polynomial at
negative reciprocal variables, possibly generalizing the Orlik–Solomon
algebra. The printed expression lacks the rank-reversing monomial factor
even in its immediately preceding k=1 classical formula. The ordinary
normalized polynomial is the displayed subset-chain expansion in
PROOF.md. SourceNormalization.lean proves the precise correction over
nonzero rational variables. We do not claim the printed Laurent expression
itself is an ordinary Hilbert polynomial, and the selected theorem is
explicitly named corrected.

Search by exact identifier, title, all author names with Problem 4.2,
chain characteristic Hilbert/Orlik–Solomon algebra, and recent related
preprints did not locate an exact prior construction. This is evidence
of novelty, not a guarantee; classical NBC counting and classical
Orlik–Solomon Hilbert polynomials are foundational prior work and credited.
The construction uses genuinely nontrivial multiplication and a proof
of algebra associativity; it does not simply assign the desired graded
dimensions to an arbitrary square-zero vector space.
