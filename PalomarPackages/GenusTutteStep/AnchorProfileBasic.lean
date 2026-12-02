module
public import AnchorPredicate
public import AnchorGeometry
@[expose] public section
namespace GenusTutteStep
open Classical Finset Matroid
noncomputable section
set_option linter.unusedSectionVars false
variable {E:Type*}[Fintype E][DecidableEq E] {m:ℕ}

abbrev AnchorTuple (M:Matroid E)(s:Fin m→ℕ) :=
  {A:Tuple E (m+3) // AnchorSpec m s (loopGroup M).card (coloopGroup M).card
    (Fintype.card E) M.eRank.toNat (genusProfile M A)}

def anchorExtract (A:Tuple E (m+3)):Fin m→Finset E := fun i=>A (clsIdx m i)

lemma anchor_spec_geometry (M:Matroid E){s:Fin m→ℕ}(A:AnchorTuple M s):
    AnchorGeometry M s (anchorExtract A.val)
      (A.val (loopIdx m)) (A.val (coloopIdx m)) (A.val (complementIdx m)) := by
  have h:=A.property
  constructor
  · intro i
    exact congrArg Prod.fst (h.cls_profile i)
  · intro i
    exact congrArg Prod.snd (h.cls_profile i)
  · intro i j hn
    apply Finset.disjoint_iff_inter_eq_empty.mpr
    apply card_eq_zero.mp
    rcases lt_or_gt_of_ne hn with hij|hji
    · exact h.cls_inter i j hij
    · rw [inter_comm]
      exact h.cls_inter j i hji
  · intro i j hn
    rcases lt_or_gt_of_ne hn with hij|hji
    · exact h.cls_union i j hij
    · rw [union_comm]
      exact h.cls_union j i hji
  · intro i
    exact Finset.disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (h.cls_loop i))
  · intro i
    exact Finset.disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (h.cls_coloop i))
  · exact Finset.disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp h.loop_coloop)
  · exact Finset.disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp h.coloop_complement)
  · exact congrArg Prod.fst h.loop_profile
  · exact congrArg Prod.snd h.loop_profile
  · exact congrArg Prod.fst h.coloop_profile
  · have hc:(A.val (coloopIdx m)).card=(coloopGroup M).card:=congrArg Prod.fst h.coloop_profile
    rw [hc]
    exact congrArg Prod.fst h.complement_profile
  · have hc:(A.val (coloopIdx m)).card=(coloopGroup M).card:=congrArg Prod.fst h.coloop_profile
    rw [hc]
    exact congrArg Prod.snd h.complement_profile

lemma coloop_group_rank (M:Matroid E):rankN M (coloopGroup M)=(coloopGroup M).card := by
  have h:=rankN_union_coloops M ∅ (coloopGroup M) Subset.rfl (by simp)
  simpa [rankN] using h

lemma anchor_data_spec (M:Matroid E)(hM:M.E=Set.univ){s:Fin m→ℕ}(a:AnchorData M m s):
    AnchorSpec m s (loopGroup M).card (coloopGroup M).card (Fintype.card E) M.eRank.toNat
      (genusProfile M (anchorJoin a.val (loopGroup M) (coloopGroup M) (coloopGroup M)ᶜ)) := by
  let A:=anchorJoin a.val (loopGroup M) (coloopGroup M) (coloopGroup M)ᶜ
  have h:=anchor_geometry M hM a
  constructor
  · intro i
    change ((A (clsIdx m i)).card,rankN M (A (clsIdx m i)))=(s i,1)
    rw [show A (clsIdx m i)=a.val i from anchorJoin_cls _ _ _ _ _]
    exact Prod.ext (h.class_card i) (h.class_rank i)
  · intro i j hij
    change (A (clsIdx m i)∩A (clsIdx m j)).card=0
    dsimp [A]
    rw [anchorJoin_cls,anchorJoin_cls,(Finset.disjoint_iff_inter_eq_empty.mp (h.class_disjoint i j hij.ne))]
    rfl
  · intro i j hij
    change rankN M (A (clsIdx m i)∪A (clsIdx m j))=2
    dsimp [A]
    rw [anchorJoin_cls,anchorJoin_cls]
    exact h.class_pair_rank i j hij.ne
  · change ((A (loopIdx m)).card,rankN M (A (loopIdx m)))=((loopGroup M).card,0)
    dsimp [A]
    rw [anchorJoin_loop]
    exact Prod.ext rfl h.loop_rank
  · change ((A (coloopIdx m)).card,rankN M (A (coloopIdx m)))=((coloopGroup M).card,(coloopGroup M).card)
    dsimp [A]
    rw [anchorJoin_coloop]
    exact Prod.ext rfl (coloop_group_rank M)
  · change ((A (complementIdx m)).card,rankN M (A (complementIdx m)))=
      (Fintype.card E-(coloopGroup M).card,M.eRank.toNat-(coloopGroup M).card)
    dsimp [A]
    rw [anchorJoin_complement]
    exact Prod.ext h.compl_card h.compl_rank
  · intro i
    change (A (clsIdx m i)∩A (loopIdx m)).card=0
    dsimp [A]
    rw [anchorJoin_cls,anchorJoin_loop,Finset.disjoint_iff_inter_eq_empty.mp (h.loop_disjoint i)]
    rfl
  · intro i
    change (A (clsIdx m i)∩A (coloopIdx m)).card=0
    dsimp [A]
    rw [anchorJoin_cls,anchorJoin_coloop,Finset.disjoint_iff_inter_eq_empty.mp (h.coloop_disjoint i)]
    rfl
  · change (A (loopIdx m)∩A (coloopIdx m)).card=0
    dsimp [A]
    rw [anchorJoin_loop,anchorJoin_coloop,Finset.disjoint_iff_inter_eq_empty.mp h.LC_disjoint]
    rfl
  · change (A (coloopIdx m)∩A (complementIdx m)).card=0
    dsimp [A]
    rw [anchorJoin_coloop,anchorJoin_complement,Finset.disjoint_iff_inter_eq_empty.mp h.CU_disjoint]
    rfl

end
end GenusTutteStep
