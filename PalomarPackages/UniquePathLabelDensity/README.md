# Unique-path labeling maximum density: a counterexample

The proposed equality f(n)=b(n) of Mehrabian, Mitsche and Prałat (2013, Section 3) is false: the four perfect matchings with shifts 0,1,3,7 on the two sides of Z/9 give a good labeling on 18 vertices with 36 edges, whereas b(18)=35. More strongly, for all d ≥ 4, our cyclic matching family establishes f(2^d+2)−b(2^d+2) ≥ d−3. Even stronger, f(n)−b(n) ≥ n/18 when n=18·2^t. All three assertions are checked in Lean.

* [Full mathematical proof and infinite family](PROOF.md)
* [Source and novelty audit](PRIOR_ART.md)
* [Exact original proposition](Challenge.lean)
* [Complete kernel proof](Solution.lean)
* [Verification](verification.md)

After installing the pinned Lean and Mathlib dependencies, run `lake build Solution`. The comparator checks the exact selected theorem in the two independently compilable modules. The solution contains no admitted theorems. The Challenge deliberately leaves the problem unproved.
