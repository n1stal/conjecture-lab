Derived source files under D5/ retain upstream notices; all are from the Omega Institute trureturing, pinned commit 421806efbc64ae57be75f35f051c07e8327d8b36, Apache-2.0 (copy: thirdPartyLicense.txt). See https://github.com/the-omega-institute/trureturing/tree/421806efbc64ae57be75f35f051c07e8327d8b36. Upstream Lean 4.35.0, this port Lean 4.36.0. Changed imports, removed sections unused by the separability-ball theorem, removed proof presentation anti-simp guards, and adapted local API details as documented. The original Gurvits–Barnum theorem is by Leonid Gurvits and Howard Barnum, Phys. Rev. A 66, 062311 (2002), https://doi.org/10.1103/PhysRevA.66.062311. This legacy proof is the lower bound only; do not credit it as a new result. No endorsement or affiliation implied. The original upstream root had no NOTICE file at this commit.

The port of GurvitsBarnumBall design_trace_product uses named coefficient matrices and two explicit finite-sum interchanges to fix a Lean 4.36 elaboration change; the same finite fourth moment is unchanged. Inherited modules suppress linter notices only for deprecated or style-identical syntax in the upstream 4.35 proofs. Every result uses the kernel, no placeholders. The spectral bridge in ConeBridge, scalar radius normalization in RadiusIdentity, and IsGLB/nonattainment theorems in BallInfimum are separate supporting work in this artifact, not attributed back to the older formalization.

Clarisse II.2 package application: the credited prior Gurvits–Barnum
separable-ball theorem and the earlier complete Schmidt-two white-noise
formal proof provide nonemptiness of the physical feasible-noise slice.
The earlier k2 proof also supplies the strict exclusion of the printed
factor-sixteen normalization in the exact k3 counterexample. The new
diagonal-filter disproof and all-k counterexample family are in the
ClarisseII2-prefixed modules. Statement definitions kBP and diagVec and
the exact II.2 endpoint definitions were relocated verbatim to a shared
independent interface for structural verification; proof content and
prior source attribution are unchanged.
