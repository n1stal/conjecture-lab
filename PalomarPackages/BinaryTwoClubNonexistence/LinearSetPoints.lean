module
public import LinearSetGraph
@[expose] public section
namespace BinaryTwoClub
open Module Classical Finset Polynomial
noncomputable section
set_option linter.unusedSectionVars false
variable {K:Type*} [hField:Field K] [hFinite:Fintype K] [hChar:CharP K 2] [hAlg:Algebra (ZMod 2) K]

theorem pointWeight_map (e:(K×K)≃ₗ[K](K×K))(U:Submodule (ZMod 2) (K×K))
    (P:Submodule K (K×K)) :
    pointWeight (U.map (e.restrictScalars (ZMod 2)).toLinearMap) (P.map e.toLinearMap)=pointWeight U P := by
  unfold pointWeight
  let eF:=e.restrictScalars (ZMod 2)
  have heq:(P.map e.toLinearMap).restrictScalars (ZMod 2)=(P.restrictScalars (ZMod 2)).map eF.toLinearMap:=rfl
  change finrank (ZMod 2) ↥(U.map eF.toLinearMap ⊓ (P.map e.toLinearMap).restrictScalars (ZMod 2)) = _
  rw [heq,←Submodule.map_inf _ eF.injective]
  exact (eF.submoduleMap _).finrank_eq.symm

theorem point_map_inverse (e:(K×K)≃ₗ[K](K×K))(P:Submodule K (K×K)) :
    (P.map e.toLinearMap).map e.symm.toLinearMap=P := by
  rw [Submodule.map_equiv_eq_comap_symm,Submodule.map_equiv_eq_comap_symm]
  ext p; simp

theorem linearSetCount_map (e:(K×K)≃ₗ[K](K×K))(U:Submodule (ZMod 2) (K×K)) :
    linearSetCount (U.map (e.restrictScalars (ZMod 2)).toLinearMap)=linearSetCount U := by
  let W:=U.map (e.restrictScalars (ZMod 2)).toLinearMap
  have hW:W.map (e.symm.restrictScalars (ZMod 2)).toLinearMap=U:=by
    unfold W
    rw [Submodule.map_equiv_eq_comap_symm,Submodule.map_equiv_eq_comap_symm]
    ext p; simp
  let E : {P:Submodule K (K×K) // finrank K P=1∧0<pointWeight U P} ≃
    {P:Submodule K (K×K) // finrank K P=1∧0<pointWeight W P} := {
      toFun:=fun P=>⟨P.val.map e.toLinearMap,((e.submoduleMap P.val).finrank_eq).symm.trans P.property.1,by simpa only [W,pointWeight_map] using P.property.2⟩
      invFun:=fun P=>⟨P.val.map e.symm.toLinearMap,((e.symm.submoduleMap P.val).finrank_eq).symm.trans P.property.1,by
        have he:=pointWeight_map e.symm W P.val
        rw [hW] at he
        rw [he]; exact P.property.2⟩
      left_inv:=fun P=>Subtype.ext (point_map_inverse e P.val)
      right_inv:=fun P=>Subtype.ext (point_map_inverse e.symm P.val) }
  exact (Nat.card_congr E).symm

theorem nonScattered_map (e:(K×K)≃ₗ[K](K×K))(U:Submodule (ZMod 2) (K×K))
    (h:NonScattered U):NonScattered (U.map (e.restrictScalars (ZMod 2)).toLinearMap) := by
  obtain ⟨P,hP,hw⟩:=h
  exact ⟨P.map e.toLinearMap,((e.submoduleMap P).finrank_eq).symm.trans hP,pointWeight_map e U P ▸ hw⟩

theorem pointWeight_vertical_zero (W:Submodule (ZMod 2) (K×K))(f:K→ₗ[ZMod 2] K)
    (hg:∀p:K×K,p∈W↔p.2=f p.1):pointWeight W (projectiveLine none)=0 := by
  unfold pointWeight
  have he:W⊓(projectiveLine (none:Option K)).restrictScalars (ZMod 2)=⊥:=by
    ext p
    constructor
    · intro hp
      have h0:=(mem_vertical p).mp hp.2
      rw [Submodule.mem_bot]
      ext
      · exact h0
      · rw [(hg _).mp hp.1,h0,map_zero];rfl
    · intro hp
      rw [Submodule.mem_bot] at hp
      rw [hp];exact Submodule.zero_mem _
  rw [he,finrank_bot]

theorem pointWeight_slope (W:Submodule (ZMod 2) (K×K))(f:K→ₗ[ZMod 2] K)
    (hg:∀p:K×K,p∈W↔p.2=f p.1)(a:K) :
    fiberSize f a=2^(pointWeight W (projectiveLine (some a)))-1 := by
  rw [fiberSize_eq,slopeFiber_card W f hg]
  rfl

#print axioms linearSetCount_map
end
end BinaryTwoClub
