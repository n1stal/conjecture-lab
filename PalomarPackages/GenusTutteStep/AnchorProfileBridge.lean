module
public import AnchorProfileBasic
public import AnchorPlacement
@[expose] public section
namespace GenusTutteStep
open Classical Finset Matroid
noncomputable section
set_option linter.unusedSectionVars false
variable {E:Type*}[Fintype E][DecidableEq E] {m:ℕ}

theorem anchor_tuple_placement (M:Matroid E)(hM:M.E=Set.univ){s:Fin m→ℕ}
    (hsize:(∑ i,s i)+(loopGroup M).card+(coloopGroup M).card=Fintype.card E)
    (A:AnchorTuple M s):
    A.val (loopIdx m)=loopGroup M ∧ A.val (coloopIdx m)=coloopGroup M ∧
      A.val (complementIdx m)=(A.val (coloopIdx m))ᶜ ∧
      ∃a:AnchorData M m s,a.val=anchorExtract A.val := by
  have hG:=anchor_spec_geometry M A
  have hs:(∑i,s i)+(A.val (loopIdx m)).card+(A.val (coloopIdx m)).card=Fintype.card E:=by
    rw [hG.loop_card,hG.coloop_card]
    exact hsize
  exact anchor_placement M hM hG hs

def anchorDataOfTuple (M:Matroid E)(hM:M.E=Set.univ){s:Fin m→ℕ}
    (hsize:(∑ i,s i)+(loopGroup M).card+(coloopGroup M).card=Fintype.card E)
    (A:AnchorTuple M s):AnchorData M m s :=
  Classical.choose (anchor_tuple_placement M hM hsize A).2.2.2

lemma anchorDataOfTuple_spec (M:Matroid E)(hM:M.E=Set.univ){s:Fin m→ℕ}
    (hsize:(∑ i,s i)+(loopGroup M).card+(coloopGroup M).card=Fintype.card E)
    (A:AnchorTuple M s):
    (anchorDataOfTuple M hM hsize A).val=anchorExtract A.val :=
  Classical.choose_spec (anchor_tuple_placement M hM hsize A).2.2.2

def anchor_profile_equiv (M:Matroid E)(hM:M.E=Set.univ){s:Fin m→ℕ}
    (hsize:(∑ i,s i)+(loopGroup M).card+(coloopGroup M).card=Fintype.card E):
    AnchorTuple M s ≃ AnchorData M m s where
  toFun A:=anchorDataOfTuple M hM hsize A
  invFun a:=⟨anchorJoin a.val (loopGroup M) (coloopGroup M) (coloopGroup M)ᶜ,
    anchor_data_spec M hM a⟩
  left_inv A:=by
    apply Subtype.ext
    have hplace:=anchor_tuple_placement M hM hsize A
    change anchorJoin (anchorDataOfTuple M hM hsize A).val (loopGroup M) (coloopGroup M) (coloopGroup M)ᶜ=A.val
    rw [anchorDataOfTuple_spec]
    funext j
    refine Fin.addCases ?_ ?_ j
    · intro i
      exact anchorJoin_cls _ _ _ _ _
    · intro i
      fin_cases i
      · exact (anchorJoin_loop _ _ _ _).trans hplace.1.symm
      · exact (anchorJoin_coloop _ _ _ _).trans hplace.2.1.symm
      · exact (anchorJoin_complement _ _ _ _).trans
          ((congrArg (fun S:Finset E=>Sᶜ) hplace.2.1.symm).trans hplace.2.2.1.symm)
  right_inv a:=by
    apply Subtype.ext
    change (anchorDataOfTuple M hM hsize ⟨anchorJoin a.val (loopGroup M) (coloopGroup M) (coloopGroup M)ᶜ,
      anchor_data_spec M hM a⟩).val=a.val
    rw [anchorDataOfTuple_spec]
    funext i
    exact anchorJoin_cls _ _ _ _ _

#print axioms anchor_profile_equiv

end
end GenusTutteStep
