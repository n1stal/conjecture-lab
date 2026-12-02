module
public import FacePartition
@[expose] public section
namespace LWWReal
open Finset Submodule Module Classical
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {E V:Type*} [Fintype E] [DecidableEq E]
variable [AddCommGroup V] [Module ℝ V] [Module.Finite ℝ V]

theorem zeroSpace_restrict (L:E→V→ₗ[ℝ]ℝ)(S:Submodule ℝ V)(D B:Finset E)(h:D⊆B) :
    zeroSpace L (zeroSpace L S D) B = zeroSpace L S B := by
  ext x
  simp only [mem_zeroSpace]
  constructor
  · rintro ⟨⟨hS,_⟩,hB⟩; exact ⟨hS,hB⟩
  · rintro ⟨hS,hB⟩; exact ⟨⟨hS,fun e he=>hB e (h he)⟩,hB⟩

theorem faces_restrict (L:E→V→ₗ[ℝ]ℝ)(S:Submodule ℝ V)(A D:Finset E)(h:D⊆A) :
    faces L (zeroSpace L S D) A = (faces L S A).filter (fun f=>D⊆zeros A f) := by
  ext f
  simp only [faces,mem_filter,mem_univ,true_and,realized]
  constructor
  · rintro ⟨hout,x,hx,hxA⟩
    have hmem := (mem_zeroSpace L S D x).mp hx
    refine ⟨⟨hout,x,hmem.1,hxA⟩,?_⟩
    intro e he
    exact mem_filter.mpr ⟨h he,(hxA e (h he)).symm.trans ((sign3_zero_iff _).2 (hmem.2 e he))⟩
  · rintro ⟨⟨hout,x,hx,hxA⟩,hD⟩
    refine ⟨hout,x,(mem_zeroSpace L S D x).mpr ⟨hx,?_⟩,hxA⟩
    intro e he
    have hzero := mem_filter.mp (hD he)
    exact (sign3_zero_iff _).1 ((hxA e hzero.1).trans hzero.2)

theorem signed_faces_superset (L:E→V→ₗ[ℝ]ℝ)(S:Submodule ℝ V)(A D:Finset E)(h:D⊆A) :
    (∑ f∈(faces L S A).filter (fun f=>D⊆zeros A f),weight L S (zeros A f))=weight L S D := by
  have hw:=signed_faces L (zeroSpace L S D) A
  rw [faces_restrict L S A D h] at hw
  unfold weight
  rw [←hw]
  apply sum_congr rfl
  intro f hf
  exact congrArg (fun Z:Submodule ℝ V => (-1:ℤ)^(finrank ℝ ↥Z)) (zeroSpace_restrict L S D (zeros A f) (mem_filter.mp hf).2).symm

end
end LWWReal
