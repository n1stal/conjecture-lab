module
public import Closure
public import FreeMatrixFidelity
public import EvasiveSource
@[expose] public section
namespace QFreeProduct
noncomputable section
open Set Module Submodule Matrix QMatroidConnectivity
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
universe u v w
variable {F K1 K2:Type u}[hF:Field F][hK1:Field K1][hK2:Field K2]
variable [hFiniteF:Fintype F][hFinite1:Finite K1][hFinite2:Finite K2]
variable {E1:Type v}{E2:Type w}[hE1:Fintype E1][hDec1:DecidableEq E1]
variable [hE2:Fintype E2][hDec2:DecidableEq E2]
variable {n1 n2:ℕ}

/-- Full answer to the representability closure question for q-matroid free
products, with literal source matrices. The chosen triangular block matrix
has the correct rank on all subspaces simultaneously, and full row rank. -/
theorem alfarano_byrne_fulcher_free_product_matrix
    (f1:F→+*K1)(f2:F→+*K2)(a:E1→Fin n1→K1)(b:E2→Fin n2→K2)
    (r1:Submodule F (E1→F)→ℕ)(r2:Submodule F (E2→F)→ℕ)
    (h1:∀ U,representedRank f1 a U=r1 U)(h2:∀ U,representedRank f2 b U=r2 U)
    (hfull1:n1=r1 ⊤)(hfull2:n2=r2 ⊤) :
    QRank (freeRank r1 r2) ∧
    ∃ (L:Type u) (hL:Field L), letI : Field L:=hL
      Finite L ∧ ∃ g1:K1→+*L,∃ g2:K2→+*L,
        g1.comp f1=g2.comp f2 ∧
        ∃ T:E2→Fin n1→L,
          representedRank (g1.comp f1) (combinedColumns (fun e i=>g1 (a e i))
            (fun e i=>g2 (b e i)) T) ⊤=n1+n2 ∧
          ∀ U:Submodule F ((E1→F)×(E2→F)),
            representedRank (g1.comp f1) (combinedColumns (fun e i=>g1 (a e i))
              (fun e i=>g2 (b e i)) T) (U.comap inputSplit.toLinearMap)=
                freeRank r1 r2 U := by
  obtain ⟨hQ,L,hL,hFin,g1,g2,hEq,T,hTop,hT⟩:=
    alfarano_byrne_fulcher_free_product f1 f2 a b r1 r2 h1 h2 hfull1 hfull2
  let : Field L:=hL
  refine ⟨hQ,L,hL,hFin,g1,g2,hEq,T,?_,?_⟩
  · simpa [Submodule.comap_top] using
      ((blockRank_matrix_fidelity (g1.comp f1) (fun e i=>g1 (a e i))
        (fun e i=>g2 (b e i)) T ⊤).symm.trans hTop)
  · intro U
    exact (blockRank_matrix_fidelity (g1.comp f1) (fun e i=>g1 (a e i))
      (fun e i=>g2 (b e i)) T U).symm.trans (hT U)

#print axioms alfarano_byrne_fulcher_free_product_matrix
end
end QFreeProduct
