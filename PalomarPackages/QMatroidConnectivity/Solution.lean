module
public import Witness
@[expose] public section
namespace QMatroidConnectivity
noncomputable section

theorem ceria_jurrius_conjecture54_false :
    ∃ r:Submodule F V→ℕ, QRank r ∧ QRank (dualRank standardDot r) ∧
      ¬ Equivalence (rel r) ∧ ¬ Equivalence (rel (dualRank standardDot r)) := by
  let L:=line (axis 0)
  let H:=standardDot.orthogonal (line (axis 3))
  have hLH:L≤H:=line_le_orth 3 _ (by simp [axis_eval])
  have hV:Module.finrank F V=4:=by simp [V,Module.finrank_fintype_fun_eq_card]
  have hH:dim H=3:=by
    change dim (standardDot.orthogonal (line (axis 3)))=3
    rw [dim,LinearMap.BilinForm.finrank_orthogonal standardDot_nd,hV]
    have h:Module.finrank F (line (axis 3))=1:=line_axis_dim 3
    omega
  have hd:dualRank standardDot (flagRank L H)=flagRank (line (axis 3)) (standardDot.orthogonal L):=by
    rw [dual_flagRank standardDot standardDot_nd standardDot_symm.isRefl L H (line_axis_dim 0) hH hV]
    change flagRank (standardDot.orthogonal (standardDot.orthogonal (line (axis 3)))) _=_
    rw [LinearMap.BilinForm.orthogonal_orthogonal standardDot_nd standardDot_symm.isRefl]
  refine ⟨flagRank L H,flagRank_qrank L H hLH,?_,?_,?_⟩
  · rw [hd]
    exact flagRank_qrank _ _ (line_le_orth 0 _ (by simp [axis_eval]))
  · intro h
    exact both_flags 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (fun _ _ _=>h.trans)
  · rw [hd]
    intro h
    exact both_flags 3 0 (by decide) (by decide) (by decide) (by decide) (by decide) (fun _ _ _=>h.trans)

#print axioms ceria_jurrius_conjecture54_false
end
end QMatroidConnectivity
