module
public import Main
public import FreeRankFidelity
@[expose] public section
namespace QFreeProduct
noncomputable section
open Set Submodule Module Matrix QMatroidConnectivity
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
universe u v w
variable {F K1 K2:Type u}[hF:Field F][hK1:Field K1][hK2:Field K2]
variable [hFiniteF:Fintype F][hFinite1:Finite K1][hFinite2:Finite K2]
variable {E1:Type v}{E2:Type w}[hE1:Fintype E1][hDec1:DecidableEq E1]
variable [hE2:Fintype E2][hDec2:DecidableEq E2]
variable {n1 n2:ℕ}

theorem freeRank_top (r1:Submodule F (E1→F)→ℕ)(r2:Submodule F (E2→F)→ℕ):
    freeRank r1 r2 ⊤=r1 ⊤+r2 ⊤ := by
  have h1:firstSlice (⊤:Submodule F ((E1→F)×(E2→F)))=⊤:=by simp [firstSlice]
  have h2:secondProjection (⊤:Submodule F ((E1→F)×(E2→F)))=⊤:=by
    rw [secondProjection,Submodule.map_top]
    apply LinearMap.range_eq_top.mpr
    intro x
    exact ⟨(0,x),rfl⟩
  rw [freeRank,h1,h2]
  simp

/-- Full finite-extension closure, including the actual q-rank axioms and
the full rank of the resulting block representation. -/
theorem alfarano_byrne_fulcher_free_product
    (f1:F→+*K1)(f2:F→+*K2)(a:E1→Fin n1→K1)(b:E2→Fin n2→K2)
    (r1:Submodule F (E1→F)→ℕ)(r2:Submodule F (E2→F)→ℕ)
    (h1:∀ U,representedRank f1 a U=r1 U)(h2:∀ U,representedRank f2 b U=r2 U)
    (hfull1:n1=r1 ⊤)(hfull2:n2=r2 ⊤) :
    QRank (freeRank r1 r2) ∧
    ∃ (L:Type u) (hL:Field L), letI : Field L:=hL
      Finite L ∧ ∃ g1:K1→+*L,∃ g2:K2→+*L,
        g1.comp f1=g2.comp f2 ∧
        ∃ T:E2→Fin n1→L,
          blockRank (g1.comp f1) (fun e i=>g1 (a e i)) (fun e i=>g2 (b e i)) T ⊤=n1+n2 ∧
          ∀ U:Submodule F ((E1→F)×(E2→F)),
            blockRank (g1.comp f1) (fun e i=>g1 (a e i)) (fun e i=>g2 (b e i)) T U=
              freeRank r1 r2 U := by
  obtain ⟨L,hL,hFin,g1,g2,hEq,T,hT⟩:=free_product_representable f1 f2 a b r1 r2 h1 h2 hfull1
  let : Field L:=hL
  have heq:blockRank (g1.comp f1) (fun e i=>g1 (a e i)) (fun e i=>g2 (b e i)) T=freeRank r1 r2:=funext hT
  refine ⟨?_,L,hL,hFin,g1,g2,hEq,T,?_,hT⟩
  · rw [←heq]
    exact blockRank_qrank _ _ _ _
  · rw [hT,freeRank_top]
    omega

#print axioms alfarano_byrne_fulcher_free_product
end
end QFreeProduct
