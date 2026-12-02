# Elementary Moore product and finite-field slope identity

This note gives the exact proof used by the Lean files MooreRecurrence.lean, MooreBasis.lean and MooreProduct.lean. In particular no unformalized Moore determinant theorem, representation theorem for linearized polynomials, or root-count theorem is invoked.

Let R be any commutative ring of characteristic two, and write
M(v)_{ij}=v_j^{2^i} for an n-tuple v. Define P(v) as the product of all nonzero-binary-vector combinations of the v_j (with the zero coefficient vector contributing the neutral factor one).

The identity det M(v)=P(v) follows by induction, including rings with zero divisors. For n+1, let a=v_0 and w_j=v_{j+1}²+a v_{j+1}. For each row i≥1, add a^{2^{i-1}} times the old row i−1. Applying these operations from the last row towards the first leaves the determinant unchanged. Characteristic two gives

    v_j^{2^i}+a^{2^{i-1}} v_j^{2^{i-1}}
    = (v_j²+a v_j)^{2^{i-1}}.

The first column of the resulting matrix is (a,0,…,0), and its lower-right block is M(w). Thus det M(v)=a det M(w). For the binary-vector product, split a coefficient vector into its first coefficient and tail. The zero tail contributes a. For every nonzero tail s, the two factors have product

    S(a+S)=S²+aS=Σ_{j:s_j=1} (v_{j+1}²+a v_{j+1}),

where S=Σ_{j:s_j=1} v_{j+1}. This is exactly the same recurrence a P(w), proving the identity.

Now specialize to a finite field K of characteristic two and a basis b_j over F₂. Nonzero binary combinations are exactly all x∈K×, each once. Therefore det M(b)=∏_{x∈K×} x ≠0. For F₂-linear f, the same product in R=K[X] for v_j=f(b_j)+X b_j is

    det M(v)=∏_{x∈K×}(f(x)+Xx)
      = (det M(b))∏_{x∈K×}(X+f(x)/x).

Put A=M(f∘b) M(b)⁻¹ and D=diag(X^{2^i}). By additive Frobenius,

    (D+A)M(b)=M(v)

(over the polynomial ring, with constants embedded), hence cancellation of the nonzero determinant of M(b) yields

    det(D+A)=∏_{x∈K×}(X+f(x)/x).

Finally, if |K|=2^n then every x∈K satisfies x^{2^n}=x. Entrywise squaring of M(b) and M(f∘b) cyclically shifts their rows by one. Write R for this row-index permutation. Applying Frobenius to AM(b)=M(f∘b) gives

    A^{[2]} (M(b) with shifted rows) = M(f∘b) with shifted rows.

Reindexing the original product simultaneously in its middle contracted index gives the same equation with A replaced by A whose rows and columns are both shifted. The shifted M(b) is invertible, since its determinant equals the Frobenius of a nonzero determinant. Right cancellation therefore proves A^{[2]}_{ij}=A_{R(i),R(j)}. In particular A_{i+1,i+1}=A_{ii}² for any consecutive pair.

All of these exact identities were strictly kernel-checked independently of the later coefficient and grid argument. The theorem exists_moore_slope_matrix has only the standard three axioms (propext, Classical.choice, Quot.sound).

# Restricting the principal minors

If n≥6 and all proper principal minors obey the power-sum identities
det A[S,S]=Σ_{r=0}² a_r^{Σ_{i∈S}2^i},
choose the first five row/column indices, all of whose subsets are proper in the original n-element set. Reindexing the square submatrix by the canonical bijection between a subset and its embedded image preserves its determinant. Define a_{r,i}=a_r^{2^i}; products over selected indices are the appropriate powers. Each map r↦a_{r,i} is injective by Frobenius injectivity on a field and distinctness of a_0,a_1,a_2. This yields exactly the hypotheses of principal_sum_impossible on the 5×5 principal submatrix, via the strict module FivePrincipalBridge.lean.
