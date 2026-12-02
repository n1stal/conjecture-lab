module
public import LinearComponents
public import DirectBases
public import MixedDeterminant
public import Normalize
public import FreeMatrixFidelity
@[expose] public section
namespace QDirectSum
noncomputable section
open Set Submodule Module QMatroidConnectivity QFreeProduct
set_option linter.unusedSectionVars false
universe u
variable {F K:Type u}[hFieldF:Field F][hFieldK:Field K] {V W:Type*}
variable [hAddV:AddCommGroup V][hModuleFV:Module F V][hDimFV:FiniteDimensional F V][hFiniteV:Fintype V]
variable [hAddW:AddCommGroup W][hModuleFW:Module F W][hDimFW:FiniteDimensional F W][hFiniteW:Fintype W]
variable (f:F→+*K)(r:Submodule F V→ℕ)(s:Submodule F W→ℕ)

/-- Set of all actual representations of just one factor, recorded in its
finite-dimensional row-feature space. -/
def factorFeatures (f:F→+*K)(r:Submodule F V→ℕ):Set (RowFeature K V (r ⊤)) :=
  {x|∃a:V→ₛₗ[f](Fin (r ⊤)→K),(∀U,dim (semilinearImage a U)=r U) ∧ x=rowFeature a}

/-- All ordered full q-bases obtained directly from the two rank functions. -/
abbrev BasisTest (r:Submodule F V→ℕ)(s:Submodule F W→ℕ):Type _ :=
  {v:RowIndex (r ⊤) (s ⊤)→V×W //
    directRank r s (span F (range v))=r ⊤+s ⊤}

def DirectRep :Prop :=
  ∃n:ℕ,∃L:V×W→ₛₗ[f](Fin n→K),
    ∀U,dim (semilinearImage L U)=directRank r s U

theorem exists_test_tuple (U:Submodule F (V×W))(h:dim U=r ⊤+s ⊤):
    ∃v:RowIndex (r ⊤) (s ⊤)→V×W,span F (range v)=U := by
  classical
  let b:=Module.finBasis F U
  let e:RowIndex (r ⊤) (s ⊤)≃Fin (dim U):=
    Fintype.equivFinOfCardEq (by simp [h])
  let v:RowIndex (r ⊤) (s ⊤)→V×W:=fun j=>(b (e j)).val
  refine ⟨v,le_antisymm ?_ ?_⟩
  · apply span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact (b (e j)).property
  · intro x hx
    let a:U:=⟨x,hx⟩
    have he:∑j:Fin (dim U),(b.repr a j) • (b j).val=x := by
      have hh:=congrArg U.subtype (b.sum_repr a)
      rw [map_sum] at hh
      simp only [map_smul] at hh
      exact hh
    rw [←he]
    apply Submodule.sum_mem
    intro j hj
    apply smul_mem
    apply subset_span
    exact ⟨e.symm j,by simp [v]⟩

theorem all_test_det_iff (hr:QRank r)(hs:QRank s)
    (a:V→ₛₗ[f](Fin (r ⊤)→K))(b:W→ₛₗ[f](Fin (s ⊤)→K))
    (ha:∀U,dim (semilinearImage a U)=r U)(hb:∀U,dim (semilinearImage b U)=s U):
    (∀v:BasisTest r s,mixedForm v.val (rowFeature a) (rowFeature b)≠0) ↔
    (∀U,dim (semilinearImage (pairMap a b) U)=directRank r s U) := by
  constructor
  · intro h
    apply rank_eq_of_full_bases (directRank_qrank hr hs) (semilinear_qrank (pairMap a b))
      (pair_rank_upper a b r s ha hb)
    intro U hU hI
    have htop:(directRank r s ⊤)=r ⊤+s ⊤:=by
      have ht:(⊤:Submodule F (V×W))=(⊤:Submodule F V).prod (⊤:Submodule F W):=by ext; simp
      rw [ht,directRank_prod hr hs]
    rw [htop] at hU
    obtain ⟨v,hv⟩:=exists_test_tuple r s U hU
    have hvT:directRank r s (span F (range v))=r ⊤+s ⊤:=by rw [hv,hI,hU]
    have hdet:=h ⟨v,hvT⟩
    rw [mixedForm_features] at hdet
    exact ((mixedMatrix_det_iff_rank a b U v hv).mp hdet).trans hU.symm
  · intro h v
    rw [mixedForm_features,mixedMatrix_det_iff_rank a b (span F (range v.val)) v.val rfl,h]
    exact v.property

/-- Finite-field or arbitrary common-extension characterization: only the
finite linear hull signatures of the individual summands and bilinear
tests obtained from their rank functions are needed. -/
theorem direct_rep_component_iff (hr:QRank r)(hs:QRank s)
    (C:Finset (Submodule K (RowFeature K V (r ⊤))))
    (D:Finset (Submodule K (RowFeature K W (s ⊤))))
    (hC:LinearComponentCover (factorFeatures f r) C)
    (hD:LinearComponentCover (factorFeatures f s) D):
    DirectRep f r s ↔
      ∃L∈C,∃M∈D,∀v:BasisTest r s,∃x∈L,∃y∈M,mixedForm v.val x y≠0 := by
  classical
  let : Fintype (BasisTest r s):=Fintype.ofFinite _
  have hc:=component_bilinear_test (factorFeatures f r) (factorFeatures f s) C D hC hD
    (I:=BasisTest r s) (J:=fun _=>Unit) (fun v _=>mixedForm v.val)
  simp only [exists_const] at hc
  rw [←hc]
  constructor
  · rintro ⟨n,L,hL⟩
    obtain ⟨a,b,ha,hb,hab⟩:=normalize_representation r s hr hs L hL
    exact ⟨rowFeature a,⟨a,ha,rfl⟩,rowFeature b,⟨b,hb,rfl⟩,
      (all_test_det_iff f r s hr hs a b ha hb).mpr hab⟩
  · rintro ⟨x,⟨a,ha,rfl⟩,y,⟨b,hb,rfl⟩,ht⟩
    have hab:∀U,dim (semilinearImage (pairMap a b) U)=directRank r s U :=
      (all_test_det_iff f r s hr hs a b ha hb).mp ht
    let E:((Fin (r ⊤)→K)×(Fin (s ⊤)→K))≃ₗ[K](Fin (r ⊤+s ⊤)→K):=
      (QFreeProduct.outputSplit (K:=K)).symm
    refine ⟨r ⊤+s ⊤,E.toLinearMap.comp (pairMap a b),?_⟩
    intro U
    rw [semilinearImage_dim_comp _ _ E.injective,hab]

/-- In particular, the two separate signature families always exist. -/
theorem direct_rep_finite_signature (hr:QRank r)(hs:QRank s):
    ∃ (C:Finset (Submodule K (RowFeature K V (r ⊤))))
      (D:Finset (Submodule K (RowFeature K W (s ⊤)))),
      LinearComponentCover (factorFeatures f r) C ∧
      LinearComponentCover (factorFeatures f s) D ∧
      (DirectRep f r s ↔
        ∃L∈C,∃M∈D,∀v:BasisTest r s,∃x∈L,∃y∈M,mixedForm v.val x y≠0) := by
  obtain ⟨C,hC⟩:=finite_linear_component_cover (K:=K) (factorFeatures f r)
  obtain ⟨D,hD⟩:=finite_linear_component_cover (K:=K) (factorFeatures f s)
  exact ⟨C,D,hC,hD,direct_rep_component_iff f r s hr hs C D hC hD⟩

#print axioms direct_rep_component_iff
#print axioms direct_rep_finite_signature
end
end QDirectSum
