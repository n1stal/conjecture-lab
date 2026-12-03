# Proof and exact scope

The complete written proof is the [eight-page mathematical paper](paper/paper.pdf),
with reproducible [TeX source](paper/paper.tex). It proves the entire universal
Schmidt-number-two white-noise interval of Clarisse's 2005/2006 Conjecture II.1,
both χ=2 spectral conditions of Abellanet-Vidal et al.'s 2026 Conjecture 1, the
sharp constant for every system whose two local dimensions are at least four,
and the strict one-copy distillability criterion including an equality
counterexample. Neither conjecture is claimed resolved for all k or χ.

Here is the construction in outline. For a unit pure state in Schmidt bases,
first write the diagonally correlated identity plus α times its projector
as a finite sum of rank-at-most-two diagonal-support rays, using a scaled
diagonal-dominance criterion. For the remaining coefficient b=14−α, construct
unit qubit vectors with averaged squared overlaps small enough that the actual
complex rank-two Gram amplitudes spend at most one unit of every offdiagonal
identity population. A positive semidefinite real correlation matrix provides
the finite Bloch ensemble for at most nine active amplitudes. A direct
independent-azimuth ensemble handles arbitrarily many. The exact scalar budget
estimates and all singular cases appear in the paper.

A finite local fourth-root phase twirl preserves Schmidt rank and yields
exactly the desired coherent diagonal block plus its individual offdiagonal
populations. Nonnegative leftover populations are product rays. Actual local
Schmidt-support isometries are derived from the rectangular amplitude's
Gram matrix spectral decomposition. The result therefore extends to all
arbitrary rectangular systems and all mixed states. The negative interval
uses the classical Gurvits–Barnum theorem, explicitly attributed.

For the spectral criteria, write the eigenvalue vector as λ_i=t+p_i−n_i,
where p_i,n_i are the positive and negative deviations from a threshold t.
The condition 1≤(D+14)t−15Σn_i allows a nonnegative identity remainder
a=t−Σp_i/14−Σn_i. In any actual global eigenbasis with rank-one projectors
E_i, the exact decomposition
    ρ = a I + Σ_i (p_i/14)(I+14 E_i) + Σ_i n_i(I−E_i)
proves the absolute Schmidt-number-two bound. The two published inequalities
are obtained by choosing t=1/(D+14) or t=λ_c, respectively, with the exact
published integer cut c.

The four-level maximally entangled state supplies the sharp witness
I−2|Φ₄><Φ₄|, which is nonnegative on all Schmidt-rank-at-most-two vectors and
has trace 14. Local isometric embedding and compression establish the same
sharp upper endpoint in every pair of local dimensions at least four. At
partial-transpose eigenvalue −1/14, the normalized equality Werner state is
one-copy undistillable; the strict inequality in the corollary is essential.

The 21 Clarisse-specific modules verify the entire mathematical proof and
consequences, with 93 reused proof-interface/infrastructure modules. All
114 modules and the final Solution wrapper passed strict fresh replay.
The original, immutable mathematical draft PROOF-MATHEMATICAL.md records
the exact text independently audited before formalization; any earlier
"candidate" status wording there is historical. See PRIOR-ART.md for exact
source provenance and verification for the independent replay and structural
comparison receipts. No human peer review or registry acceptance is claimed.

