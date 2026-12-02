module
public import CoordinateFlag
@[expose] public section
namespace QMatroidConnectivity
noncomputable section
theorem both_flags (l a:Fin 4)(hl1:l≠1)(hl2:l≠2)(ha1:a≠1)(ha2:a≠2)(hal:a≠l):
    ¬ (∀ x y z,rel (flagRank (line (axis l)) (standardDot.orthogonal (line (axis a)))) x y →
      rel (flagRank (line (axis l)) (standardDot.orthogonal (line (axis a)))) y z →
      rel (flagRank (line (axis l)) (standardDot.orthogonal (line (axis a)))) x z) := by
  let v:V:=axis 1 + axis l
  have hl1':(1:Fin 4)≠l:=Ne.symm hl1
  have hl2':(2:Fin 4)≠l:=Ne.symm hl2
  have hv1:v 1=1:=by simp [v,axis_eval,hl1']
  have hvl:v l=1:=by simp [v,axis_eval,hl1]
  have hv2:v 2=0:=by simp [v,axis_eval,hl2']
  have hv0:v≠0:=by intro h; rw [h] at hv1; contradiction
  have hxy:line (axis 1)≠line (axis 2):=by
    intro h
    have hh:axis 1∈line (axis 2):=h ▸ mem_line _
    have hz:=axis_coordinate_zero (show (1:Fin 4)≠2 by decide) hh
    simp [axis_eval] at hz
  have hxz:line (axis 1)≠line v:=by
    intro h
    have hh:v∈line (axis 1):=h.symm ▸ mem_line _
    have hz:=axis_coordinate_zero hl1 hh
    rw [hvl] at hz
    contradiction
  have hyz:line (axis 2)≠line v:=by
    intro h
    have hh:v∈line (axis 2):=h.symm ▸ mem_line _
    have hz:=axis_coordinate_zero hl2 hh
    rw [hvl] at hz
    contradiction
  apply flag_nontransitive (x:=line (axis 1)) (y:=line (axis 2)) (z:=line v)
    (line_axis_dim l) (line_axis_dim 1) (line_axis_dim 2) (finrank_span_singleton hv0) hxz
    (line_join_dim (axis_nonzero _) (axis_nonzero _) hxy)
    (line_join_dim (axis_nonzero _) hv0 hyz)
  · exact sup_le (line_le_orth a _ (by simp [axis_eval,ha1])) (line_le_orth a _ (by simp [axis_eval,ha2]))
  · exact sup_le (line_le_orth a _ (by simp [axis_eval,ha2])) (line_le_orth a _ (by simp [v,axis_eval,ha1,hal]))
  · intro h
    rcases Submodule.mem_sup.mp (h (mem_line _)) with ⟨b,hb,c,hc,hbc⟩
    have hh:=congrArg (fun x:V=>x l) hbc
    simp [axis_eval,axis_coordinate_zero hl1 hb,axis_coordinate_zero hl2 hc] at hh
  · intro h
    rcases Submodule.mem_sup.mp (h (mem_line _)) with ⟨b,hb,c,hc,hbc⟩
    rcases Submodule.mem_span_singleton.mp hc with ⟨t,rfl⟩
    have hh:=congrArg (fun x:V=>x 1) hbc
    have ht:t=0:=by simpa [axis_eval,hl1',axis_coordinate_zero (show (1:Fin 4)≠2 by decide) hb,hv1] using hh
    have hh2:=congrArg (fun x:V=>x l) hbc
    simp [axis_eval,axis_coordinate_zero hl2 hb,ht] at hh2
  · intro h
    have hh:=axis_coordinate_zero hl1' (h (mem_line (axis 1)))
    simp [axis_eval] at hh
  · change F ∙ axis l ≤ line (axis 1) ⊔ line v
    rw [Submodule.span_singleton_le_iff_mem]
    apply Submodule.mem_sup.mpr
    refine ⟨-axis 1,Submodule.neg_mem _ (mem_line _),v,mem_line _,?_⟩
    simp [v]

#print axioms both_flags
end
end QMatroidConnectivity
