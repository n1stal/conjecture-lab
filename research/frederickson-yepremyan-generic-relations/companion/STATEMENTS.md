# Source and scope

The source accompanying this manuscript proves new prescribed generic-relation bounds related to the work of Bryce Frederickson and Liana Yepremyan (arXiv:2610.02177v1). It is separate from the earlier proof package answering their two numbered questions and does not claim to answer their Question 8.3.

[Literal upper theorem](source/FYPrescribedEndpoint.lean): for any finite field K, every finite subset A of K^n and full-support affine coefficient word b of length ℓ≥4 possessing at least one opposite pair, |A|²>((ℓ−2)q^(ℓ−1)+1)·q^n guarantees an actual tuple of members of A with the only linear relations scalar multiples of b (not merely among affine relations).

[Characteristic-two and lower theorems](source/FYPrescribedFourth.lean): the upper applies to every characteristic-two field and ℓ≥q, where q=|K|; involutive field maps provide actual simple vector configurations obstructing prescribed words not fixed projectively. For q=4 and every nonconstant full-support affine b of length at least four the upper order is attained up to constants, as the matching square-root obstruction is literal.

[All-dimension padding](source/FYPrescribedPadding.lean): the lower construction in each ambient dimension n≥1 has exactly 4^floor((n−1)/2) vectors and preserves simplicity and avoidance of the same coefficient relation. All theorem names and exact axioms are in ENDPOINTS.txt and FINAL-AXIOMS.txt.
