# What is proved

| Historical question | Exact statement verified | Limit or caveat |
|---|---|---|
| Can the exponent 5/3 for families of entirely nonprogression rows be decreased? 1980 §5.2(ii), and 1981 Theorem 2, displayed (3). | [SSFinal](source/SSFinal.lean): an absolute C works for every finite interval and every such family with complete pair intersections progressions of at least 2 points: size at most C(n+1)(⌊√n⌋+1). Also the 5/3 ratio tends uniformly to zero. | 3/2 is an improvement, not asserted to be best. |
| Do largest mixed families have only progressions when pair intersections must have at least k≥2 sites? 1980 §5; 1981 closing Problem 2 is textually ambiguous. | [SSUnifFinal](source/SSUnifFinal.lean): a single N works simultaneously for every n≥N, every 2≤k<n and every maximum family; a maximizing family exists. [Fixed-k corollary](source/SSExtFinal.lean). | No numerical threshold or exact extremal cardinality. k=n and small n need not have purity. Not the all-n k=1 question (Erdős #272). |

| When are ordinary intervals enough? | [Exact eventual transition](source/SSPhaseExactAll.lean): for every 2≤k<n and all sufficiently large n, a signed integer discriminant decides whether every maximizer is made of ordinary intervals, no interval-only maximizer exists, or both pure and mixed maxima exist. The last case occurs infinitely often. [Exact maximum in the transition band](source/SSPhaseExactFinal.lean). | Gives a uniform irrational slope 3−2√2 with exact parity rounding, not the cardinality for all k away from the band or a solution to k=1. |
| How close is the maximum to its π²n²/24 benchmark? | [Uniform sharp order](source/SSOrderFinal.lean): its deficit has order n^(3/2)√(k−1), uniformly for all 2≤k<n and sufficiently large n. | Sharp order up to absolute factors, not a sharp coefficient; for fixed k the loss has order n^(3/2). |

Every assumption concerns the entire intersection of distinct members, not merely containment of the prescribed shape. For the second arithmetic result the maximizing competitors are unrestricted admissible families.

[Exact endpoint names](ENDPOINTS.txt) · [Primary 1980 source](https://real.mtak.hu/110466/1/simonovits1980.pdf) · [1981 source](https://real.mtak.hu/110468/1/simonovits1981.pdf)
