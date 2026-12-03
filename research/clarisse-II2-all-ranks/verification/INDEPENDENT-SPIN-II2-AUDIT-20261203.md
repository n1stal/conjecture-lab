# Independent Clarisse II.2 mathematical and source audit — 2026-12-03

Audited exact manuscript SHA256 e1a031a2f473f8558acd7db34fb84f84d1aa0cb419d1e6208a4fd30a302dc667. **PASS**, no mathematical gap identified. This is an independent AI-assisted mathematical audit, not a new kernel replay or priority guarantee.

## Source fidelity

Checked Clarisse arXiv:quant-ph/0512012v1, J Phys A39 (2006) 4239–4249, DOI 10.1088/0305-4470/39/16/010, §II.B Eq22, isotropic-state example and Eqs37–40. Eq22 and the stated isotropic values use the unnormalized noise coefficient R in Pψ+R I; a positive overall factor does not affect the cone. Eq38 applies symmetric diagonal filters A=B=diag(√a_i) with ∑a_i²=1, Eq39 divides by the actual witness trace. Thus the substantive conjecture is that the optimized symmetric diagonal filtered reduction witness gives the actual random Schmidt robustness. Eq40 prints an inconsistent additional d² factor (Eq37 also has apparent max/min and normalization mistakes). The counterexample addresses the substantive equality rather than exploiting typographical mistakes.

## Exact proof checks

For b=(2,2,1,1)/√10 the numerator and denominator split under pair means A,C and squared deviations V,Z as manuscript states: N_sym=−4A²/5+8AC/5−C²/5, D_sym=10A²+24AC+10C²; deviations are N_sym−6V/5−3Z/10, D_sym−V−Z. The positive root t of 44t²+15t−26=0 lies strictly between 3/5 and 5/8. λ=2(1−t)/(5(6+5t)) is positive and <1/40. The displayed exact identity λD−N=(10λ+4/5)(A−tC)²+(6/5−λ)V+(3/10−λ)Z follows from the defining quadratic and coefficient equality. All coefficients positive; D>0 for nonnegative nonzero a. Equality at (t,t,1,1) gives the true global optimum. Homogeneous normalization ∑a_i²=1 preserves the ratio.

W(a) has trace D/3 and expectation −N/3 in ψ. For any complex rank≤3 coefficient M after invertible local filtering, column-space projector Q satisfies QM=M. Hilbert–Schmidt Cauchy–Schwarz |Tr M|²≤rank(Q)||M||²_F≤3||M||²_F, with equality for nonzero M only at rank(Q)=3 and M=cQ. Thus a hypothetical decomposition of X=I+(1/λ)Pψ (zero expectation against optimal W) lies entirely on that equality face after filtering. Every conic summand has coefficient cQ, since nonnegative individual expectations sum to zero and optimal filtering is invertible.

For rank-three orthoprojector Q on C⁴, I−Q is vv* rank1. For i≠j, |Q_ij|²=(1−q_i)(1−q_j), so q_iq_j−|Q_ij|²=q_i+q_j−1. Alternating pair sum (01)+(23)−(02)−(13) vanishes. This identity is linear in vec(Q)vec(Q)* entries, taking real correlated entries; it persists under all conic mixtures including scalar c. Actual filtered X entries are precisely β a_i b_i a_j b_j off-diagonal ii,jj and a_i a_j on ij,ij for i≠j. The alternating expression therefore equals β(2t−1)²/10−(t−1)². Vanishing forces λ=(2t−1)²/[10(1−t)²]>1/40 because t>3/5. Contradiction. No hidden separability or rank surrogate.

The finite-dimensional cone of Schmidt number at most three is closed, from compact normalized rank≤3 ray set and compact convex hull, with trace normalization controlling scale. Since I is separable and a sufficiently noisy ball is separable, the noise feasible set is nonempty, upward closed, and closed. Failure at ε=λ yields a strictly larger actual robustness R3>λ.

## Optional literal-typo exclusion

The same t<5/8 gives λ>6/365. Hence 16λ>96/365>1/14. The separately verified Clarisse k=2 white-noise theorem gives R3≤R2≤1/14 for this unit pure ψ, since SN2⊆SN3. Thus λ<R3<16λ. This excludes both the intended diagonal-family optimum and the literal additional d²=16 multiplier in printed Eq40, while making clear that the significant disproof is the former. No claim to solve II.1 for k≥3, nor to compute the exact value of R3.
