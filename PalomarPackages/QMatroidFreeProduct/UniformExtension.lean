module
public import PerSubspace
public import FreePoly
public import FreeSpecialization
@[expose] public section
namespace QFreeProduct
noncomputable section
open Set Module Submodule Matrix QMatroidConnectivity MvPolynomial
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
universe u
variable {F K:Type u}[Field F][Field K][Fintype F][Finite K]
variable {E1 E2:Type*}[Fintype E1][DecidableEq E1][Fintype E2][DecidableEq E2]
variable {n1 n2:ℕ}

theorem uniform_extension (f:F→+*K)(a:E1→Fin n1→K)(b:E2→Fin n2→K)
    (r1:Submodule F (E1→F)→ℕ)(r2:Submodule F (E2→F)→ℕ)
    (h1:∀U,representedRank f a U=r1 U)(h2:∀U,representedRank f b U=r2 U)
    (hfull:n1=r1 ⊤) :
    ∃ L:IntermediateField K (AlgebraicClosure K),Finite L ∧
      ∃ T:E2→Fin n1→L,∀ U:Submodule F ((E1→F)×(E2→F)),
        blockRank ((algebraMap K L).comp f) (fun e i=>algebraMap K L (a e i))
          (fun e i=>algebraMap K L (b e i)) T U=freeRank r1 r2 U := by
  classical
  let I:=Submodule F ((E1→F)×(E2→F))
  let : Fintype I:=Fintype.ofFinite I
  let P:=E2×Fin n1
  let J:I→Type:=fun U=>LIx U⊕RIx U
  let : ∀U:I,Fintype (J U):=fun _=>inferInstanceAs (Fintype (_⊕_))
  have h:∀ U:I,∃t:P→K,freeRank r1 r2 U≤((polyAdapted U f a b).map (MvPolynomial.eval t)).rank:=by
    intro U
    obtain ⟨T,hT⟩:=blockRank_attains_free f a b r1 r2 h1 h2 hfull U
    let t:P→K:=fun p=>T p.1 p.2
    refine ⟨t,?_⟩
    change freeRank r1 r2 U≤((polyAdapted U f a b).map (eval₂Hom (RingHom.id K) t)).rank
    rw [polyAdapted_eval U f a b (RingHom.id K) T]
    simp only [RingHom.id_comp,RingHom.id_apply]
    rw [adaptedMatrix_rank,hT]
  obtain ⟨L,hL,t,hRank⟩:=finite_matrix_rank_specialization
    (J:=J) (fun U:I=>polyAdapted U f a b) (fun U:I=>freeRank r1 r2 U) h
  let : FiniteDimensional K L:=hL
  have hfinite:Finite L:=Finite.of_injective (Module.finBasis K L).equivFun
    (Module.finBasis K L).equivFun.injective
  let T:E2→Fin n1→L:=fun e i=>t (e,i)
  let g:K→+*L:=algebraMap K L
  refine ⟨L,hfinite,T,?_⟩
  intro U
  have h1':∀X,representedRank (g.comp f) (fun e i=>g (a e i)) X=r1 X:=by
    intro X
    rw [representedRank_basechange,h1]
  have h2':∀X,representedRank (g.comp f) (fun e i=>g (b e i)) X=r2 X:=by
    intro X
    rw [representedRank_basechange,h2]
  apply le_antisymm
  · exact blockRank_le_free (g.comp f) _ _ r1 r2 h1' h2' hfull U T
  · have hm:=hRank U
    change freeRank r1 r2 U≤((polyAdapted U f a b).map (eval₂Hom g (fun p=>T p.1 p.2))).rank at hm
    rwa [polyAdapted_eval U f a b g T,adaptedMatrix_rank] at hm

#print axioms uniform_extension
end
end QFreeProduct
