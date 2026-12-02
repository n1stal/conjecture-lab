module
public import AdaptedImage
public import Mathlib.Algebra.MvPolynomial.Funext
@[expose] public section
namespace QFreeProduct
noncomputable section
open Set Submodule Module Matrix MvPolynomial
set_option linter.unusedSectionVars false
universe u
variable {F K L:Type u}[Field F][Field K][Field L]
variable {E1 E2:Type*}[Fintype E1][DecidableEq E1][Fintype E2][DecidableEq E2]
variable (U:Submodule F ((E1→F)×(E2→F))) {r1 r2:ℕ}
variable (f:F→+*K)(a:E1→Fin r1→K)(b:E2→Fin r2→K)

def polyAdapted : Matrix (Fin r1⊕Fin r2) (LIx U⊕RIx U) (MvPolynomial (E2×Fin r1) K) :=
  fun i j => let v := adaptedVector U j
    Sum.elim
      (fun i => (∑ e1:E1,C (a e1 i * f (v.1 e1))) +
        ∑ e2:E2, X (e2,i)*C (f (v.2 e2)))
      (fun i => ∑ e2:E2,C (b e2 i * f (v.2 e2))) i

theorem polyAdapted_eval (g:K→+*L)(T:E2→Fin r1→L) :
    (polyAdapted U f a b).map (eval₂Hom g (fun p=>T p.1 p.2)) =
      adaptedMatrix U (g.comp f) (fun e i=>g (a e i)) (fun e i=>g (b e i)) T := by
  ext i j
  cases i with
  | inl i =>
    simp [polyAdapted, adaptedMatrix, adaptedImages, blockImage, matrixImage,
      embedded, Matrix.mulVec, dotProduct, map_mul]
  | inr i =>
    simp [polyAdapted, adaptedMatrix, adaptedImages, blockImage, matrixImage,
      embedded, Matrix.mulVec, dotProduct, map_mul]

#print axioms polyAdapted_eval
end
end QFreeProduct
