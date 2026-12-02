module
public import LiftModel
@[expose] public section
namespace JiangPolyanskii
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

lemma same_color_ne_index {u v:Base}(h:baseAdj u v)(he:u.1=v.1) : u.2≠v.2 := by
  rcases h with ⟨_,h,_⟩|⟨h,_⟩
  · exact h
  · exact False.elim (h he)

lemma diff_color_eq_index {u v:Base}(h:baseAdj u v)(he:u.1≠v.1) : u.2=v.2 := by
  rcases h with ⟨h,_,_⟩|⟨_,h⟩
  · exact False.elim (he h)
  · exact h

def liftNeighborCode {N:ℕ}(σ:LiftSample N)(x:Vertex N)
    (y:{y:Vertex N // (liftGraph σ).Adj x y}) :
    Option {i:Fin 2002 // i≠x.1.2} :=
  if h:y.val.1.1=x.1.1 then
    some ⟨y.val.1.2,(same_color_ne_index y.property.choose h.symm).symm⟩
  else none

lemma liftNeighborCode_inj {N:ℕ}(σ:LiftSample N)(x:Vertex N) :
    Function.Injective (liftNeighborCode σ x) := by
  intro y z h
  have hy:=y.property.choose
  have hz:=z.property.choose
  have heq : y.val.1=z.val.1 := by
    unfold liftNeighborCode at h
    split at h <;> split at h
    · rename_i h1 h2
      have hi:y.val.1.2=z.val.1.2:=congrArg Subtype.val (Option.some.inj h)
      exact Prod.ext (h1.trans h2.symm) hi
    · contradiction
    · contradiction
    · rename_i h1 h2
      have hi:y.val.1.2=z.val.1.2:=
        (diff_color_eq_index hy (Ne.symm h1)).symm.trans (diff_color_eq_index hz (Ne.symm h2))
      have hb:y.val.1.1=z.val.1.1:=by
        cases hX:x.1.1 <;> cases hY:y.val.1.1 <;> cases hZ:z.val.1.1 <;> simp_all
      exact Prod.ext hb hi
  apply Subtype.ext
  apply Prod.ext heq
  have h1:=y.property.choose_spec
  have h2:=z.property.choose_spec
  rw [←h1,←h2]
  congr

theorem lift_degree_le {N:ℕ}(σ:LiftSample N)(x:Vertex N) :
    (liftGraph σ).degree x≤2002 := by
  have h:=Fintype.card_le_of_injective _ (liftNeighborCode_inj σ x)
  rw [Fintype.card_option] at h
  have hc:Fintype.card {i:Fin 2002 // i≠x.1.2}=2001:=by
    rw [Fintype.card_subtype]
    have he:(Finset.univ.filter (fun i:Fin 2002=>i≠x.1.2))=Finset.univ.erase x.1.2:=by ext i;simp
    rw [he,Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin]
  rw [hc] at h
  rw [←SimpleGraph.card_neighborSet_eq_degree]
  exact h

#print axioms lift_degree_le
end
end JiangPolyanskii
