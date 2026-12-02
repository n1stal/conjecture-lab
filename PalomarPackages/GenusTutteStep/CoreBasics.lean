module
public import CoreCount
@[expose] public section
namespace GenusTutteStep
open Classical Finset Matroid
noncomputable section
set_option linter.unusedSectionVars false
variable {E:Type*} [Fintype E][DecidableEq E]

def basisCore (M:Matroid E)(B:Finset E):Finset E:=B∩coreElements M
def outsideCore (M:Matroid E)(B:Finset E):Finset E:=coreElements M \ B

lemma core_class_eq_iff {M:Matroid E}{e f:E}
    (he:e∈coreElements M)(_hf:f∈coreElements M):
    classOf M e=classOf M f↔M.closure {e}=M.closure {f}:=by
  constructor
  · intro h
    have hm:e∈classOf M e:=mem_classOf.mpr ⟨he,rfl⟩
    rw [h] at hm
    exact (mem_classOf.mp hm).2
  · intro h
    ext x
    simp [mem_classOf,h]

lemma core_pair_indep_iff {M:Matroid E}{e f:E}
    (he:e∈coreElements M)(hf:f∈coreElements M):
    M.Indep {e,f}∧e≠f ↔ classOf M e≠classOf M f := by
  rw [ne_eq,ne_eq,core_class_eq_iff he hf,
    (mem_coreElements.mp he).1.closure_eq_closure_iff_eq_or_dep (mem_coreElements.mp hf).1]
  tauto

lemma core_card_le (M:Matroid E)(B:Finset E) :
    (coreClasses M).card ≤ (basisCore M B).card + ((outsideCore M B).image (classOf M)).card := by
  have he:coreElements M=basisCore M B∪outsideCore M B:=by
    ext x
    simp [basisCore,outsideCore,mem_coreElements]
    tauto
  unfold coreClasses
  rw [he, image_union]
  exact (card_union_le _ _).trans (Nat.add_le_add_right card_image_le _)

lemma exists_finset_base (M:Matroid E):∃ B:Finset E,M.IsBase (B:Set E) := by
  obtain ⟨B,hB⟩:=M.exists_isBase
  refine ⟨B.toFinite.toFinset,?_⟩
  rwa [Set.Finite.coe_toFinset]

lemma baseCount_pos (M:Matroid E):0<baseCount M := by
  obtain ⟨B,hB⟩:=exists_finset_base M
  unfold baseCount
  have :Nonempty {B:Finset E // M.IsBase (B:Set E)}:=⟨⟨B,hB⟩⟩
  exact Nat.card_pos

def baseComplEquiv (M:Matroid E)(hM:M.E=Set.univ):
    {B:Finset E // M.IsBase (B:Set E)} ≃ {B:Finset E // M✶.IsBase (B:Set E)} where
  toFun B := ⟨univ \ B.val,by
    rw [coe_sdiff,coe_univ,←hM]
    exact B.property.compl_isBase_dual⟩
  invFun B := ⟨univ \ B.val,by
    rw [coe_sdiff,coe_univ,←hM]
    exact B.property.compl_isBase_of_dual⟩
  left_inv B:=Subtype.ext (by ext x; simp)
  right_inv B:=Subtype.ext (by ext x; simp)

theorem baseCount_dual (M:Matroid E)(hM:M.E=Set.univ):baseCount M✶=baseCount M :=
  (Nat.card_congr (baseComplEquiv M hM)).symm

lemma basisCore_dual_compl (M:Matroid E)(B:Finset E):
    basisCore M✶ (univ \ B)=outsideCore M B := by
  ext x
  simp [basisCore,outsideCore,coreElements_dual, and_comm]

lemma outsideCore_dual_compl (M:Matroid E)(B:Finset E):
    outsideCore M✶ (univ \ B)=basisCore M B := by
  ext x
  simp [basisCore,outsideCore,coreElements_dual, and_comm]

lemma diff_base_cover (M:Matroid E)(B:Finset E)(hB:M.IsBase (B:Set E))
    (I:Finset E)(hI:M.Indep (I:Set E))(hIB:Disjoint I B):
    ∃ C:Finset E,M.IsBase (C:Set E) ∧ C \ B=I := by
  obtain ⟨C,hC,hIC,hCB⟩:=hI.exists_isBase_subset_union_isBase hB
  let F:=C.toFinite.toFinset
  have he:(F:Set E)=C:=Set.Finite.coe_toFinset _
  refine ⟨F,by rwa [he],?_⟩
  ext x
  rw [mem_sdiff]
  have hx:x∈F↔x∈C:=by rw [←he];rfl
  rw [hx]
  constructor
  · rintro ⟨hxC,hxB⟩
    exact (hCB hxC).resolve_right hxB
  · intro hxI
    exact ⟨hIC hxI,fun hxB=>Finset.disjoint_left.mp hIB hxI hxB⟩

end
end GenusTutteStep
