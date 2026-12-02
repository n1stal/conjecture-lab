# Integer straight-line planar drawing and source audit

The source is Marthe Bonamy, František Kardoš, Tom Kelly and Luke Postle,
*Fractional vertex-arboricity of planar graphs*, arXiv:2009.12189v1
(25 September 2020), Conjecture 1.2:
https://arxiv.org/html/2009.12189v1

It asserts fractional vertex-arboricity at most 8/5 of every
triangle-free planar graph. It is a fractional strengthening of the
Akiyama–Watanabe induced-forest conjecture; refuting only this stronger
fractional statement does not refute the unweighted conjecture.

The final graph in BaseModel is a quadrangulation on 12 vertices
with 20 edges. The formal certificate gives explicit integral
coordinates for all twelve vertices in BasePlanarCert, an ordinary
real plane straight-line drawing with injective vertices, no
nonincident vertex on an edge, and no intersection of distinct edges
except a common endpoint. The generic theorem planar_of_orient
(PlanarGeom.lean) derives this from integer orientation determinants
and elementary arithmetic for every real point of the closed
segments. No topological embedding axiom is assumed.

The positions originated from a larger exploratory graph which caps
each of the ten quadrilateral faces by an inner four-cycle and spokes.
We temporarily triangulated each of its 50 quadrilaterals with an
auxiliary center, selected an outer triangle, solved harmonic
coordinate equations numerically, scaled, and perturbed to integral
coordinates. Restricting the first twelve positions yields the final
certificate. The numerical procedure is untrusted: exact determinant
sign checks independently validate all twelve coordinates, every edge
against every nonincident vertex, and all pairs of nonincident edges.
Since the certificate supplies ordinary embedded straight segments,
the graph is planar under the standard topological definition,
irrespective of the candidate generation.

The selected source theorem uses the literal measurable-set
definition of fractional vertex-arboricity in the paper (for each
vertex, a Lebesgue-completion measurable subset of (0,k) of measure
one; every real alpha defines an induced forest). MeasureArborization
proves the weighted bound by integrating the finite sum of the vertex
weight indicators, then passes to the infimum of feasible k. The
feasibility set is nonempty by disjoint open unit intervals assigned
to the vertices. No finite LP equivalence assumption is needed.
FractionalCover also proves the standard finite weighted cover lower
bound independently.

Priority check December 2, 2026: MathDB item 348075 remains open with
no posted solutions:
https://mathdb.com/p/348075/fractional-akiyama-watanabe-conjecture-for-triangle-free-pla
The final immutable AI Village graph conjecture ledger (GitLab
project 84939654, blob c2a3963...) returns no Akiyama, Bonamy,
arboricity, or arXiv:2009.12189 matches:
https://gitlab.com/api/v4/projects/84939654/repository/blobs/c2a3963d2c3b5a0fb8fa80767f6b4b05d62e6807/raw
The recent disproofs of the Albertson–Berman conjecture (e.g.
arXiv:2608.13964, 2608.17350, 2608.23260) concern general planar graphs
with triangles, not the fractional triangle-free threshold. The 2026
*Fractional Balanced Chromatic Number and Arboricity of Planar
(Signed) Graphs*, DOI 10.1002/jgt.70047, refutes the separate general
planar bound 2 (Bonamy et al. Conjecture 1.1), not the bipartite/
triangle-free bound 8/5. Broad searches using fractional
vertex-arboricity, weighted induced forests, author names, source
identifier, Akiyama–Watanabe, counterexample, and 8/5 yielded no
earlier exact resolution of Conjecture 1.2. This is bounded source
research, not a guarantee of novelty.

## Additional priority nuance: the 2005 prism lower-bound error

Qinglin Yu and Liancui Zuo, *Fractional Vertex Arboricity of Graphs*,
Theorem 2(2), claims that the prism L_h=C_h □ K_2 has fractional vertex-arboricity
at least 2h/(h+1) (h≥3). This printed inequality, if correct, would already
give arbitrarily near-two examples among bipartite planar graphs (even h).
However, the proof uses the incorrect assertion that the maximum order of
an induced forest in L_h is h+1. For every even h≥6, take h−1 consecutive
vertices u_0,...,u_(h−2) of the top cycle, together with the h/2 vertices
v_0,v_2,...,v_(h−2) of the bottom cycle. The top vertices induce a path,
the selected bottom vertices are independent and each is a leaf attached
to its corresponding top vertex. Thus the resulting induced tree has
3h/2−1 vertices, strictly greater than h+1. The prism is vertex-transitive:
rotations and exchanging the two cycles act transitively. Averaging this
induced tree over the finite transitive automorphism group (or assigning
equal-length disjoint intervals to the forest occurrences) gives
va_f(L_h)≤2h/(3h/2−1)<2h/(h+1) for these even h. In particular L_6
has a fractional arborization of length 12/8=3/2, contradicting the printed
12/7 lower bound. The old incorrect inequality is therefore not a
resolution of the later 2020 open question. Our family and proof are
different and give valid near-two examples.

Primary source (pp. 5–6):
https://cfc.nankai.edu.cn/_upload/article/files/c6/e1/a2c52bf04b1896f59003b5993582/f489750c-aa8e-40df-88fb-e4fc0a11747f.pdf

The independent disproof of the separate general planar Conjecture 1.1
should be credited explicitly to Reza Naserasr, Lan Anh Pham, Cyril Pujol
and Huan Zhou, *Fractional balanced chromatic number and arboricity of
planar (signed) graphs*, arXiv:2505.16808v1 (22 May 2025), subsequently
J. Graph Theory DOI 10.1002/jgt.70047. Their Wenger-gadget construction
contains triangles and does not address the triangle-free 8/5 or 2−ε
thresholds. The 2020 source itself attributes the known triangle-free
vertex-arboricity upper bound two to Raspaud and Wang (2008).
