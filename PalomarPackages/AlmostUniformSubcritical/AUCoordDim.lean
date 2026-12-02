module
public import AUCoords
@[expose] public section
namespace PureMulti
open Module Submodule Set
noncomputable section

theorem au_kernel_of_dim (F:Type*) [Field F] (m s:ℕ)(hs:s≤m) :
    ∃ V:Submodule F (Fin m→F),finrank F V=s:=by
  let e:Fin s ↪ Fin m:= ⟨fun i=>⟨i.val,i.isLt.trans_le hs⟩,by
    intro a b h
    apply Fin.ext
    exact congrArg (fun i:Fin m=>i.val) h⟩
  let S:Finset (Fin m):=Finset.univ.map e
  let V:=Pi.spanSubset F (S:Set (Fin m))
  refine ⟨V,?_⟩
  dsimp only [V]
  rw [Pi.dim_spanSubset]
  rw [Set.ncard_coe_finset]
  simp [S]

#print axioms au_kernel_of_dim
end
end PureMulti
