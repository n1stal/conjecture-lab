# Independent mathematical audit: Clarisse II.2 at Schmidt rank two

3 December 2026. Exact manuscript SHA256
3655adc17e62b4fd870339d95e354f137f15bc7945ec4f42247a43ca8b5e7252.
PASS, no mathematical gap. This extends the same intended II.2 failure
to every k>=2 together with the previously independently audited k>=3
family. This is not an extra paper count, nor a claim on II.1.

For b=(x,x,y,y) normalized and 7/2<x/y<7, write A,C for pair
averages and V,Z=(within-pair differences)^2/2. Independently
N=8xy AC-2x^2 V-2y^2 Z, D=6A^2+16AC+6C^2-V-Z.
With lambda=2xy/7, 16lambda-8xy=-12lambda, giving exactly
lambda D-N=6lambda(A-C)^2+(2x^2-lambda)V+(2y^2-lambda)Z.
Both last coefficients strictly positive by x/y<7 and x>y.
The all-one vector realizes equality and nonnegative nonzero filters
have D>0, so this is the exact normalized witness optimum.

At X=P_psi+lambda I, the unfiltered witness I-|Omega><Omega|/2
has trace pairing zero. The prior column-space Cauchy--Schwarz
equality argument gives each nonzero Schmidt-rank<=2 constituent
matrix C equal to a complex scalar times a rank-two orthogonal
projector P. For any distinct i,j, P_ii P_jj-|P_ij|^2>=0
by PSD. Under vectorization this is exactly the real linear
functional Re Y_(ii),(jj)-Y_(ij),(ij), scaled by |scalar|^2
on each constituent projector. Hence it is nonnegative on their
conic mixtures. At X for the two small amplitudes i=2,j=3
it equals y^2-lambda<0, using x/y>7/2. In the explicit example
x=4/sqrt34,y=1/sqrt34, lambda=4/119, y^2-lambda=-1/238.
Closedness and nonempty upward feasible-noise ray imply R2>lambda.

Source normalization is the intended witness ratio already audited
against the primary 2006 equations. If the printed Eq40 d^2 factor
is interpreted literally, the new d=4 k2 example also excludes that:
R2<=R1=x^2=16/34 by the cited Vidal--Tarrach formula, whereas
16lambda=64/119>16/34. This additional bound needs only that established
prior formula. For k=1, N/D is indeed the weighted average of b_i b_j
over i<j, excluding zero denominator; its maximum is max pair product,
as stated, and there is no new k1 result.

No independent Lean replay of the new k2 extension or novelty claim.
