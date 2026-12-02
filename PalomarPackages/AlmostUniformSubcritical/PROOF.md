# Almost-uniform q-matroids at subcritical matrix widths

**Source:** Alfarano–Degen, *Representability of q-matroids via rank-metric codes*, arXiv:2605.15780v1, Definition 4.4, Theorem 4.6 and Section 7(c). We settle the specific parameter question in §7(c): given an almost-uniform q-matroid of rank k on F_q^n, precisely when does it admit a matrix-code representation with width n−1? In fact, we classify every positive width m<n.

**Theorem.** Let F be any finite field, n≥2, 0<k<n, and X a k-dimensional subspace of F^n. Its almost-uniform rank is rho(U)=min(k,dim U), except rho(X)=k−1. For 0<m<n a matrix rank-metric representation exists if and only if m=n−1 and k=1 or k=n−1. At the two boundary ranks the representation is already a scalar extension-field representation of degree n−1; in particular it is not purely multilinear. For 1<k<n−1 no matrix code of any positive width below n works.

This generalizes the paper's exclusion of smaller widths and its example over F_2^4 (Proposition 6.5). No statement is made here about pure multilinearity of almost-uniform q-matroids at widths m≥n; the paper's Remark 4.7 explicitly leaves that range unresolved.

## 1. Rank restrictions imposed on the code

Suppose C is an F-linear subspace of n×m matrices whose rank function is rho. View its elements as linear maps A:F^m→F^n. The source equation is
   dim C − dim C(U^perp)=m rho(U).
At U=F^n this gives dim C=km. Put d=n−k and W=X^perp (dimension d).

Every nonzero A∈C has rank at least d. Indeed let U=(im A)^perp; then A belongs to the shortened subcode C(U^perp), which is therefore nonzero, hence rho(U)<k. If rank A<d then dim U>k, a contradiction. Moreover if rank A=d then dim U=k and U must be exactly X, so im A=W. These conclusions use only the literal source formula and ordinary dot-product duality, not any assumed MRD classification.

## 2. A score functional on maps vanishing on a fixed kernel space

Let V be any subspace of F^m of dimension m−d (we first assume m≥d). Denote by C_V the subspace of code maps vanishing on V. Restricting maps to V is a linear map into Hom(V,F^n), so rank-nullity gives
   dim C_V ≥ km−n(m−d)=d(n−m).
Every nonzero A∈C_V has rank at most d by kernel dimension and at least d by Section 1. It follows that its kernel is exactly V and its image is exactly W.

Choose a fixed linear functional w:F^n→F that is nonzero on W. Define a linear score map
   C_V → Ann(V),  A ↦ w∘A,
where Ann(V) is the space of functionals on F^m vanishing on V, of dimension d. This map is injective: if A and A' have equal scores, then A−A' is in C and has image contained in W∩ker(w), whose dimension is d−1. The minimum rank property then forces A−A'=0. Hence dim C_V≤d.

If m<n−1, the earlier lower bound is at least 2d, contradiction. If m<d, existence of a nonzero code map (dim C=km>0) already contradicts rank at least d. Therefore m≥n−1 is necessary for every 0<k<n.

## 3. The remaining width n−1 is impossible at interior ranks

Assume m=n−1 and 1<k<n−1. Then 0<k−1<m−1 and d≥2. The previous dimension bounds are equal, so for every V of dimension k−1 the score map is bijective onto Ann(V), and nonzero elements of C_V have kernel exactly V.

Choose two distinct (k−1)-dimensional subspaces V,V' lying in a common hyperplane H of F^m; this is possible because k−1≥1 and k−1<m−1. Choose a nonzero functional lambda annihilating H. It lies in both Ann(V) and Ann(V'). Surjectivity gives maps A∈C_V and A'∈C_V' with
   w∘A=lambda=w∘A'.
They are nonzero, so their kernels are exactly V and V', and their images both W. As in Section 2, A−A' has image inside W∩ker(w), forcing A=A'. Their kernels must then equal, contradicting V≠V'. This proves the full interior obstruction, with no enumeration and over any field.

## 4. The boundary ranks

When k=1, the exceptional one-dimensional space X is a loop. Let K/F be a finite field extension of degree n−1 and choose an F-linear surjection f:F^n→K with kernel X by identifying the quotient F^n/X with K. Its one-row extension-field representation has rank zero exactly for U≤X and rank one otherwise, which is exactly rho. Equivalently, use its one-dimensional K-linear vector code; the source rank is the rank of its restriction to U. Flatten a K-basis of K to n−1 base-field coordinates to obtain the actual matrix code of width n−1, with rank numerator (n−1)rho(U).

For k=n−1, take the dual of the rank-one construction for the exceptional line X^perp. The extension-field orthogonal vector-code dual satisfies the exact source dual formula
   rho^*(U)=dim U − rho(F^n)+rho(U^perp).
Substituting the loop-line rank gives rho(U)=min(n−1,dim U), except rho(X)=n−2. The same flattening yields an actual scalar-derived matrix code at width n−1.

Thus the two boundary cases are representable, but not purely multilinear at width n−1; together with the full interior obstruction, this answers the explicitly specified parameter question.
