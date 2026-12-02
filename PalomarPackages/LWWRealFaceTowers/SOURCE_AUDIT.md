# Source and novelty audit

Gary Lazzaro, Max Wakefield, Jason Weiss, *Chain characteristic polynomials of matroids*, arXiv:2508.04789v1, 6 August 2025, Definition 1.1, §4.1 Problem 4.1: https://arxiv.org/html/2508.04789v1

The paper asks for a face interpretation of the higher polynomials, especially their evaluation at all −1. The selected theorem gives a concrete nonnegative count, with the necessary sign (-1)^(kr), for all real-representable matroids and all k. The sign is essential already for the classical odd-rank, k=1 case. The additional theorem proves the dimension-refined interpretation for all even chain lengths with every second variable -1; it is not a claim for all arbitrary variable placements.

The source's k=2 face polynomial follows from Zaslavsky's classical theorem and is prior work. The k=1 chamber count is likewise classical. This package derives a higher face-tower interpretation with an elementary finite sign-partition and Boolean cancellation proof, not a claim of discovery of those base cases.

Searches for the exact problem, source title/identifier/author names, higher face counts, suffix parity and characteristic arrangement flags returned the original article, known Zaslavsky formulas and unrelated face-enumeration references. No prior general tower interpretation was located. The search is not absolute proof of novelty. Source authors have not been contacted.

The proof uses the literal chain expansion over weakly nested subsets, and Mathlib Matroid's rank of actual represented vector spans. Ground set = univ means indexing the type by the finite matroid ground elements. The face model is genuine realized linear sign vectors, including sign equalities and strict inequalities, not synthetic cardinality data. Loops and repeated forms are handled by the same proofs; arbitrary unessential ambient representations are reduced to the dual of their full span. The two-step recurrence uses the same ambient space for all subarrangements.
