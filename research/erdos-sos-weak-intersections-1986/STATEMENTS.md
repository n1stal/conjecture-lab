# Source and scope crosswalk
[Primary 1986 paper, pp.61,64,66–68](https://users.renyi.hu/~sos/1986_Problems_and_Results_on_Intersections_of_Set_Systems_of_Structural_Type.pdf). The original defines weak intersections on vertex *subsets*, not a family of graph-edge subsets.

| Question | Lean endpoint | Scope |
|---|---|---|
| Problem 5: minimum number of prescribed r-edges to beat the fixed-edge family | [ESWeakFinal](source/ESWeakFinal.lean) | Six for all r≥2, with augmentable ground; the proof supplies all smaller-edge upper bounds and a universal padded construction. Rank one admits no improvement. |
| Problem 1: four-chromatic K4-free graphs, and Remark 4’s numerical value | [ESWeakFourWheel](source/ESWeakFourWheel.lean) | Actual pentagonal wheel on six sites: exactly 17 of 64, larger than 1/4. |
| Problem 1: the smallest number of edges in a K4-free counterexample | [ESWeakWheelMinimum](source/ESWeakWheelMinimum.lean) | At least 10 edges and a concrete wheel with 10. |
| Problem 4: a nonstandard critical graph | [ESWeakWheelCritical](source/ESWeakWheelCritical.lean) | The actual pentagonal wheel is critical under every single permitted addition/deletion; not a classification of critical graphs. |
| Problem 4: small critical structures | [ESWeakCriticalMinimum](source/ESWeakCriticalMinimum.lean) | For nonempty simple graphs with ≤9 edges, critical-from-above implies complete multipartite; critical-from-below implies a single edge or an actual K4 on active vertices. Together with the wheel this proves the sharp 10-edge first nonstandard example. |
| Problem 6: proposed clique-free identification | [ESWeakP6Final](source/ESWeakP6Final.lean) and [comparator](source/ESWeakP6Comparator.lean) | The conjectural comparison is false in every rank r≥3 for n≥r+8. This does not determine the true maximum or classify all optimizers. |
| Supremum and lower endpoint of the value spectrum | [Mathematical manuscript](papers/paper.pdf) | Analytic sharp 5/16 supremum, its nonattainment without a K4, and right accumulation at 1/4. Not among the displayed replayed Lean endpoints. Density of the entire interval remains open here. |

[All literal endpoint names](ENDPOINTS.txt) · [Recorded axiom lists](FINAL-AXIOMS.txt).
