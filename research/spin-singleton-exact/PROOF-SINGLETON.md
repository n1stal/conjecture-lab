# Exact spin alignment with at most one noisy qubit per branch

Use natural logarithms. Let i have distribution p on n distinct qubits. Let r be the probability any qubit is replaced by common qubit noise, with lower eigenvalue q∈[0,1/2]. Each branch may use an arbitrary joint retained density on the remaining qubits, including an arbitrary common spectator. The no-erasure branch of weight 1−r is unrestricted. The entropy minimum is h(rq)+rq H(p).

## White one-erasure case

First set r=1 and q=1/2. Concavity reduces the retained densities to pure program rays f_i, without requiring mutually compatible marginals. Let M be the physical amplitude matrix whose column (i,b) is √(p_i/2)|b〉_i f_i for b=0,1. The physical density MM* and label Gram G=M*M have the same nonzero spectrum. In label space ⊕_iℂ², every diagonal block of G is p_i I₂/2.

Measure the physical qubits in a sequentially adaptive orthonormal product basis. At each depth pair opposite prefixes; choose one axis perpendicular to the Bloch vectors of both conditional physical amplitude arrays. Such a real direction exists because at most two vectors in ℝ³ impose constraints. The two local measurement outcomes are fair for both conditional states. Recursion gives a tree invariant under global sign reversal, every path has probability 2⁻ⁿ, and paired paths z,−z use orthogonal local spinors at every site. The complete measurement basis is unitary by recursively summing its orthonormal columns.

Let F_z be the normalized conditional label Gram after path z. A common spectator is simply traced within this Gram; no rank-one conditional assumption on spectators is needed. In its block i, the conjugated measured row is a fixed spinor times a remaining amplitude, because the original erased coordinate's basis value was independent of the retained program. Define D_z as the direct sum over i of reflections fixing the selected conjugated row at that site and negating its orthogonal row. Thus D_z²=I, D_z*=D_z, D_{−z}=−D_z, and D_z F_z=F_z=F_z D_z. The antipodal label Gram F_{−z} lives in the opposite eigenspace, so their product vanishes. Set K_z=(F_z+F_{−z})/2. It is a trace-one PSD matrix with eigenvalues ≤1/2 and entropy ≥log 2. It is fixed under conjugation by D_z, and its average is G.

The uniform twirl of G by D_z is D=⊕_i p_i I₂/2. Diagonal blocks are unchanged by the unitary reflection. For offdiagonal block i,j with i≠j, flip the outcome at the later of the two sites: both axes at these sites depend only on their earlier prefix and hence remain the same, but exactly one reflection changes sign. Thus the uniform offdiagonal average is zero. Every D_z fixes D.

Joint convexity of quantum relative entropy gives
    D_rel(G||D) ≤ E_z D_rel(K_z||G).
It follows by applying the corresponding controlled unitary to each input pair and then mixing. To avoid any undefined singular logarithm, add ε I on both inputs and outputs before applying convexity, derive the trace-log identity, and let ε→0 using scalar continuity of −x log x. As D and log D are fixed by every D_z, the left side is S(D)−S(G), and the right side is S(G)−E_z S(K_z). Therefore
    2 S(G) ≥ H(p)+log 2+log 2.
This is the required entropy lower bound. For mixed retained states, decompose independently into spectral ray ensembles and apply the same matrix entropy concavity; no assumption of compatible choices or identical marginals.

## Bias and no-erasure branch

A useful actual-matrix entropy increment inequality is as follows. Write F(A)=−Tr A log A for PSD matrices, not necessarily normalized, and f(x)=−x log x. Let B be any density, u≥0, and c≥Tr BA with c≥0. Then
    F(A+uB)−F(A) ≥ f(c+u)−f(c).
For c>0, regularized Klein positivity gives, for 0≤s≤t, the lower step (t−s)(−1−log(c+t)). Indeed Tr B(A+tB)≤c+t since Tr B²≤1, and the bound for Tr B log(A+tB) follows from the scalar log tangent inequality averaged over the spectral weights. The scalar f increment exceeds this lower step by at most (t−s)²/c (use log x≤x−1). Sum N equal steps between 0 and u; the error is at most u²/(Nc), tending to zero. Handle c=0 by c↓0. This proves the sharp increment without assuming matrix derivatives.

The white density A has trace one and maximum eigenvalue ≤1/2, because each white tensor branch does. Write Q=2q I₂/2+(1−2q)P_top. In the full state collect all pure-noise contributions, and the weight-1−r unrestricted branch, into density B of total weight 1−α, where α=2rq. Thus it is αA+(1−α)B. The entropy scaling formula is F(αA)=α S(A)+f(α). Apply the increment with c=α/2 and u=1−α, and the white entropy bound. Since α log 2+f(α)=2 f(α/2), we get exactly
    S(αA+(1−α)B)≥f(1−α/2)+f(α/2)+(α/2)H(p).
The aligned retained product and aligned empty state attain this with spectrum 1−rq, rqp₁,...,rqpₙ and zeros.

## Mathematical scope and remaining gap

This proves the finite-dimensional subsingleton mask regime of the original entropy conjecture, not the whole spin-alignment conjecture. In particular the Song–Chen strong-majorization counterexample is not an obstruction here, because the proof uses relative entropy rather than asserting an eigenvalue majorization that those authors refuted. Multiple simultaneously noisy sites per branch are not covered.

An operational consequence (not a formalized quantum-channel theorem): in n uses of the symmetric qutrit platypus channel, restrict input to sectors with at most one distinguished |0〉. Published block pinching (§5, equations 75–83 of the original paper) then reduces the conditional output entropy to the above theorem. The maximum one-block coherent information on this exact subspace is log₂((1+√(1+4n))/2). For general q∈[0,1/2], it is log₂ λ with λ⁻¹+n λ^(−1/(1−q))=1. This is not a statement of unrestricted or regularized quantum capacity. The analytic Gibbs-law optimization is in MAX-SPARSE-PLATYPUS-INFORMATION.md in the private research notebook.
