# Exact determinant-constrained projective simplex bound (Fincher–Olney–Cherry Conjecture 12)
**Jaime Nistal · Conjecture Lab · AI-assisted research with OpenAI Codex**  
**Released 9 December 2026.** Mathematical proof independently audited twice; novelty is provisional, not externally peer reviewed. Native Lean verification is pending. The scalar minimization mechanism is credited to Aliyev (2024).

## 1. Exact source and prior
Mark Fincher, Heather Olney, William Cherry, “Some projective distance inequalities for simplices in complex projective space”, arXiv:1407.5850v2 (2014), https://arxiv.org/pdf/1407.5850, p.8 Conjecture 12. Refereed version Involve 8(4) (2015), 707–719, DOI 10.2140/involve.2015.8.707, https://msp.org/involve/2015/8-4/involve-v8-n4-p12-s.pdf, p.715 Conjecture 12, repeats the same exact statement: among n+1 linearly independent unit vectors u_0,...,u_n∈C^{n+1} with fixed determinant modulus 0<D≤1, maximize the minimum of the projective distances from a vertex to its opposite hyperplane; the conjecture predicts a regular simplex. The paper's distance normalization is precisely |v∧w| for unit representatives, i.e. the sine of the usual angular projective distance, and the distance to hyperplane is the minimum of this over its unit vectors. Proposition6 p.710–711 gives the determinant/wedge ratio used below. Thus our endpoint is exactly the stated metric quantity, not an angular substitute. The paper's Theorem11 only gives d_min^n≤D (and notes strictness for regular simplex if D<1).

Important exact prior scalar mechanism: Y. Aliyev, “The best constant for inequality involving the sum of the reciprocals and product of positive numbers with unit sum”, Journal of Inequalities and Applications (2024) 2024:29, DOI 10.1186/s13660-024-03107-3, https://link.springer.com/content/pdf/10.1186/s13660-024-03107-3.pdf, pp.8–9 (PDF pages 7–8), proves that the minimum of the sum of reciprocals of a positive triple with fixed sum/product occurs at two equal smaller entries, and uses replacement of arbitrary triples to deduce all-but-largest equal. This is precisely the scalar minimization pattern required here and is credited; the present self-contained cubic-root perturbation is an alternative shorter argument. Aliyev cites earlier symmetric-polynomial optimization methods Mitev (2003) and Sato (2001). No novelty is claimed for the scalar principle itself; the contribution is the sharp projective geometric application and exact rigidity. Targeted searches by original title, authors, arXiv identifier, exact Conjecture12 wording, newest 2026 work and Conjectures.io/Palomar/Delphi/Trureturing/Hexagon/aiXiv/LTS found no direct proof of this conjecture. MathDB p328389 lists it open, https://mathdb.com/p/328389/the-regular-simplex-maximization-conjecture-for-minimum-proj. Registry coverage not exhaustive; priority provisional. Do not describe it as a new scalar inequality or ignore Aliyev's prior.

## 2. The exact theorem
Let n≥1, m=n+1, and D∈(0,1]. There is a unique ρ∈[0,1) such that

(1−ρ)^n(1+nρ)=D².   (1)

Among all linearly independent unit vectors u_0,...,u_n∈C^{n+1} with |det(u_0,...,u_n)|=D, the exact maximum of d_min is

d_min,max = sqrt[(1−ρ)(1+nρ)/(1+(n−1)ρ)].   (2)

It is achieved by the (real realizable) regular simplex whose Gram matrix has diagonal 1 and off-diagonal entries ρ. Every maximizer is of that form after multiplying individual vectors by complex phases, a common unitary transformation, and relabeling. Consequently all projective pairwise distances equal sqrt(1−ρ²), and the vertices are the projective image of an ordinary Euclidean regular simplex of unit representatives. If D=1, this is the orthonormal simplex (ρ=0). This proves and sharpens the exact original full Conjecture 12, not merely a real-vector or n2 case.

## 3. A scalar reciprocal minimization
We give an elementary self-contained proof of the scalar result used in Aliyev (2024). Let m≥2, 0<P≤1. On the positive vectors λ=(λ_1,...,λ_m) with Σ λ_i=m and ∏ λ_i=P, minimize S(λ)=Σ_i 1/λ_i.

Existence: the set of nonnegative vectors with the stated sum and product is compact, and because P>0 all entries are positive (indeed λ_i≥P/m^{m−1}). Hence S is continuous there and attains a minimum. Nonemptiness follows either from the underlying Gram matrix in our application, or from the explicit spectrum below. If P=1, AM-GM forces all λ_i=1. Assume P<1, then not all entries are equal.

For three positive numbers x,y,z, put T=x+y+z, E=xy+xz+yz, Q=xyz. Their reciprocal sum is E/Q and their monic cubic is p(t)=t³−Tt²+Et−Q. Any cubic p_ε(t)=p(t)−ε t with three positive real roots has the same T,Q and a smaller reciprocal sum if ε>0, by Vieta. The following two cases show which triples cannot occur at a global minimum.

(i) If x<y<z, choose disjoint small closed intervals around all three positive simple roots, with positive endpoints and no root at an endpoint. On either endpoint of each interval p has opposite signs. For sufficiently small ε>0, all these finitely many endpoint signs are unchanged (e.g. choose ε smaller than min|p(t)|/t at the endpoints). The intermediate value theorem gives one positive root of p_ε in each interval. Being a cubic, it has exactly these three roots with multiplicity1. Their reciprocal sum is (E−ε)/Q<E/Q. Thus no minimizing vector has three distinct coordinate values.

(ii) If x<y=z, p(t)=(t−x)(t−y)^2. Choose δ>0 with x−δ>0 and x+δ<y−δ. Then p(x−δ)<0, p(x+δ)>0, p(y−δ)>0, p(y+δ)>0. For sufficiently small ε>0 the positive endpoint signs persist, the negative sign persists as well, and p_ε(y)=−ε y<0. Hence the intermediate value theorem gives a positive root in each of (x−δ,x+δ),(y−δ,y),(y,y+δ). Again three positive real roots with the same sum and product but smaller reciprocal sum. Thus no minimizing vector has a triple with one smaller and two equal larger entries.

Applying such triple replacements while holding all other coordinates fixed preserves the overall sum and product and strictly improves S. Therefore at a minimum there are at most two distinct values, and if two distinct, the larger value occurs exactly once. This conclusion is automatic for m=2; no triples needed then. Since P<1, the spectrum is
(a,...,a,b), with m−1=n copies of a and one b>a.
The sum forces a<1<b and lets us write a=1−ρ, b=1+nρ, ρ∈(0,1). Then P=(1−ρ)^n(1+nρ). The polynomial on the right is continuous, equals1 at ρ=0, 0 at ρ=1, and strictly decreases on (0,1) because its derivative is −n(n+1)ρ(1−ρ)^{n−1}<0. Thus a,b uniquely determined and genuinely positive for P>0. This proves
Σ_i 1/λ_i≥n/(1−ρ)+1/(1+nρ), with equality precisely the displayed multiset.
The same formula includes P=1 by ρ=0. This proves the complete scalar minimum, not just the necessary stationarity pattern.

## 4. The geometric determinant-to-distance reduction
Let U be the square matrix with the unit representatives as columns. Define G=U*U, a Hermitian positive-definite Gram matrix. It has diagonal1, trG=m, detG=|detU|²=D². Write G_{(j)} for the principal submatrix deleting row and column j. It is the Gram matrix of the other n vectors, so its determinant is the squared norm of their wedge product (source Corollary2). Source Proposition6 gives
d_j²=D²/det G_{(j)}=1/(G^{-1})_{jj},
where the second identity is the cofactor formula for the inverse (detG=D²). All denominators are positive from positive definiteness.
Therefore
d_min²=1/max_j (G^{-1})_{jj} ≤ m/tr(G^{-1}).
This is precisely the paper's projective chordal metric, with no assumption about angles or phase alignment.

Let λ_i be the positive eigenvalues of G. The spectral theorem gives tr(G^{-1})=Σ1/λ_i, Σλ_i=m and ∏λ_i=D². The scalar result gives
d_min² ≤ m/[n/(1−ρ)+1/(1+nρ)]
= (1−ρ)(1+nρ)/[1+(n−1)ρ], as claimed.   (3)
The simplification uses n(1+nρ)+(1−ρ)=(n+1)[1+(n−1)ρ].

## 5. Attainment and regularity
Let e=(1,...,1)^T∈C^m and G_ρ=(1−ρ)I+ρ ee*. It is positive definite, with eigenvalue b=1+nρ along e and a=1−ρ on e⊥. Diagonal entries1, determinant D² by (1).
An explicit square unit-vector realization is the real symmetric matrix
U_ρ=√a I+(√b−√a)(ee*/m).
Because ee*/m is an orthogonal projection, U_ρ*U_ρ= a I+(b−a)ee*/m=G_ρ. Consequently the columns have unit norms, are linearly independent, and determinant modulus D. Their pairwise inner products are all ρ (even as real vectors), so they realize an ordinary regular Euclidean simplex, hence equal projective distances
|u_i∧u_j|=sqrt(1−|<u_i,u_j>|²)=sqrt(1−ρ²).
Their inverse Gram diagonal entries are all the same, namely (n/a+1/b)/m, because
G_ρ^{-1}=a^{-1}I+(b^{-1}−a^{-1})(ee*/m).
Thus both inequalities in (3) are equalities and all opposite hyperplane distances coincide with (2). This gives actual configuration for every D∈(0,1], not merely an abstract spectrum.

## 6. Equality classification
If D<1 and a configuration achieves the bound, its Gram eigenvalues must attain the scalar minimum, i.e. the preceding unique multiset (a repeated n times, b simple). Thus G=a I+(b−a)ww* where w is a unit vector spanning the b-eigenspace. Each diagonal G_ii=1 forces
|w_i|²=(1−a)/(b−a)=ρ/[(n+1)ρ]=1/m.
Let E be the diagonal unitary with entries √m w_i of modulus1. Then E* w=e/√m and E*GE=G_ρ. Multiplying U's columns by these phases (right multiply E) does not change the projective points or determinant modulus and gives Gram G_ρ. If U'=UE, then W=U' U_ρ^{-1} satisfies W*W=(U_ρ^{-1})* G_ρ U_ρ^{-1}=I. Hence U'=W U_ρ differ only by common unitary, exactly the stated uniqueness. D=1 forces all eigenvalues1 by AM-GM; G=I and U unitary, same classification with ρ=0.

The same bound applies for the dual version in source Corollary14, because source Proposition13 gives exactly the same determinant/wedge distance formula for vectors representing hyperplanes; the positive-real Gram model also produces a regular dual projective simplex. No change of geometric convention needed. The original conjecture is the vertex version, already fully proved.

End.