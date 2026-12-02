module
public import LabelCount
public import Mathlib.Order.Preorder.Finite

@[expose] public section
open Finset
namespace BrentiHilbert

abbrev Corner (μ : YoungDiagram) :=
  {c : Cell μ // ∀ d : Cell μ, c ≤ d → d=c}

noncomputable instance (μ : YoungDiagram) : Fintype (Corner μ) := Fintype.ofFinite _

def drop (μ : YoungDiagram) (c : Corner μ) : YoungDiagram where
  cells := μ.cells.erase c.val.val
  isLowerSet := by
    intro a b hba hb
    obtain ⟨hbc,hbm⟩ := mem_erase.mp hb
    refine mem_erase.mpr ⟨?_,μ.isLowerSet hba hbm⟩
    intro he
    subst b
    have hh := c.property ⟨a,hbm⟩ hba
    exact hbc (congrArg Subtype.val hh)

theorem drop_card (μ : YoungDiagram) (c : Corner μ) : (drop μ c).card=μ.card-1 :=
  card_erase_of_mem c.val.property

theorem corners_positive (μ : YoungDiagram) (c : Corner μ) : 0<μ.card :=
  card_pos.mpr ⟨_,c.val.property⟩

def liftCell (μ : YoungDiagram) (c : Corner μ) (d : Cell (drop μ c)) : Cell μ :=
  ⟨d.val,(mem_erase.mp d.property).2⟩

theorem liftCell_ne (μ : YoungDiagram) (c : Corner μ) (d : Cell (drop μ c)) :
    liftCell μ c d≠c.val :=
  fun h => (mem_erase.mp d.property).1 (congrArg Subtype.val h)

def restrictCell (μ : YoungDiagram) (c : Corner μ) (d : Cell μ) (h : d≠c.val) :
    Cell (drop μ c) :=
  ⟨d.val,mem_erase.mpr ⟨fun he=>h (Subtype.ext he),d.property⟩⟩

theorem lift_restrict (μ : YoungDiagram) (c : Corner μ) (d : Cell μ) (h : d≠c.val) :
    liftCell μ c (restrictCell μ c d h)=d := rfl

theorem restrict_lift (μ : YoungDiagram) (c : Corner μ) (d : Cell (drop μ c)) :
    restrictCell μ c (liftCell μ c d) (liftCell_ne μ c d)=d := rfl

noncomputable def extendRank (μ : YoungDiagram) (c : Corner μ)
    (T : Standard (drop μ c)) (d : Cell μ) : Fin μ.card :=
  if h:d=c.val then ⟨μ.card-1,by have:=corners_positive μ c; omega⟩
  else ⟨(T.val (restrictCell μ c d h)).val,by
    have hi := (T.val (restrictCell μ c d h)).isLt
    have hh:=drop_card μ c
    omega⟩

theorem extendRank_corner (μ : YoungDiagram) (c : Corner μ)
    (T : Standard (drop μ c)) : (extendRank μ c T c.val).val=μ.card-1 := by
  simp [extendRank]

theorem extendRank_other (μ : YoungDiagram) (c : Corner μ)
    (T : Standard (drop μ c)) (d : Cell μ) (h:d≠c.val) :
    (extendRank μ c T d).val=(T.val (restrictCell μ c d h)).val := by
  simp [extendRank,h]

noncomputable def extendStandard (μ : YoungDiagram) (c : Corner μ)
    (T : Standard (drop μ c)) : Standard μ := by
  let f := extendRank μ c T
  have hi : Function.Injective f := by
    intro a b he
    have hval := congrArg Fin.val he
    change (extendRank μ c T a).val=(extendRank μ c T b).val at hval
    by_cases ha:a=c.val <;> by_cases hb:b=c.val
    · exact ha.trans hb.symm
    · rw [ha,extendRank_corner,extendRank_other μ c T b hb] at hval
      have hl := (T.val (restrictCell μ c b hb)).isLt
      have hh:=drop_card μ c
      omega
    · rw [hb,extendRank_corner,extendRank_other μ c T a ha] at hval
      have hl := (T.val (restrictCell μ c a ha)).isLt
      have hh:=drop_card μ c
      omega
    · rw [extendRank_other μ c T a ha,extendRank_other μ c T b hb] at hval
      exact Subtype.ext (congrArg (fun z:Cell (drop μ c)=>z.val) (T.val.injective (Fin.ext hval)))
  refine ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hi,by simp⟩),?_⟩
  intro a b hab
  change (extendRank μ c T a).val≤(extendRank μ c T b).val
  by_cases hb:b=c.val
  · rw [hb,extendRank_corner]
    have := (extendRank μ c T a).isLt
    omega
  · have ha : a≠c.val := by
      intro he
      exact hb (c.property b (he ▸ hab))
    rw [extendRank_other μ c T a ha,extendRank_other μ c T b hb]
    exact T.property (show restrictCell μ c a ha≤restrictCell μ c b hb from hab)

theorem extendStandard_apply_corner (μ : YoungDiagram) (c : Corner μ)
    (T : Standard (drop μ c)) : ((extendStandard μ c T).val c.val).val=μ.card-1 :=
  extendRank_corner μ c T

theorem extendStandard_apply_other (μ : YoungDiagram) (c : Corner μ)
    (T : Standard (drop μ c)) (d : Cell μ) (h:d≠c.val) :
    ((extendStandard μ c T).val d).val=(T.val (restrictCell μ c d h)).val :=
  extendRank_other μ c T d h

noncomputable def lastCorner (μ : YoungDiagram) (T : Standard μ) (h : 0<μ.card) : Corner μ :=
  ⟨T.val.symm ⟨μ.card-1,by omega⟩,by
    intro d hd
    apply T.val.injective
    have hle:=T.property hd
    rw [Equiv.apply_symm_apply] at hle ⊢
    apply Fin.ext
    have hi: (T.val d).val<μ.card := (T.val d).isLt
    change μ.card-1≤(T.val d).val at hle
    change (T.val d).val=μ.card-1
    omega⟩

theorem lastCorner_rank (μ : YoungDiagram) (T : Standard μ) (h : 0<μ.card) :
    (T.val (lastCorner μ T h).val).val=μ.card-1 := by simp [lastCorner]

noncomputable def restrictStandard (μ : YoungDiagram) (T : Standard μ) (h : 0<μ.card) :
    Standard (drop μ (lastCorner μ T h)) := by
  let c:=lastCorner μ T h
  let f : Cell (drop μ c)→Fin (drop μ c).card := fun d=> ⟨(T.val (liftCell μ c d)).val,by
    have hdrop:=drop_card μ c
    have hv := (T.val (liftCell μ c d)).isLt
    have hne : T.val (liftCell μ c d)≠T.val c.val := fun he=>liftCell_ne μ c d (T.val.injective he)
    have hc : (T.val c.val).val=μ.card-1 := lastCorner_rank μ T h
    have hne' : (T.val (liftCell μ c d)).val≠μ.card-1 := fun he=>hne (Fin.ext (he.trans hc.symm))
    omega⟩
  have hi : Function.Injective f := by
    intro a b he
    apply Subtype.ext
    have hh : (T.val (liftCell μ c a)).val=(T.val (liftCell μ c b)).val:=congrArg (fun z:Fin (drop μ c).card=>z.val) he
    exact congrArg (fun z:Cell μ=>z.val) (T.val.injective (Fin.ext hh))
  refine ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hi,by simp⟩),?_⟩
  intro a b hab
  exact T.property hab

theorem branch_extend_surj (μ : YoungDiagram) (h : 0<μ.card) :
    Function.Surjective (fun P : Σ c:Corner μ, Standard (drop μ c)=>extendStandard μ P.1 P.2) := by
  intro T
  let c:=lastCorner μ T h
  let S:=restrictStandard μ T h
  refine ⟨⟨c,S⟩,?_⟩
  apply Subtype.ext
  ext d
  change ((extendStandard μ c S).val d).val=(T.val d).val
  by_cases hd:d=c.val
  · rw [hd,extendStandard_apply_corner,lastCorner_rank]
  · rw [extendStandard_apply_other μ c S d hd]
    rfl

theorem branch_extend_inj (μ : YoungDiagram) :
    Function.Injective (fun P : Σ c:Corner μ, Standard (drop μ c)=>extendStandard μ P.1 P.2) := by
  rintro ⟨c,T⟩ ⟨e,S⟩ heq
  change extendStandard μ c T=extendStandard μ e S at heq
  have hce : c=e := by
    apply Subtype.ext
    apply (extendStandard μ c T).val.injective
    apply Fin.ext
    rw [extendStandard_apply_corner]
    have he : (extendStandard μ c T).val=(extendStandard μ e S).val := congrArg Subtype.val heq
    rw [he,extendStandard_apply_corner]
  subst e
  congr 1
  apply Subtype.ext
  ext d
  have hd : liftCell μ c d≠c.val:=liftCell_ne μ c d
  have he : ((extendStandard μ c T).val (liftCell μ c d)).val=
      ((extendStandard μ c S).val (liftCell μ c d)).val := by rw [heq]
  rw [extendStandard_apply_other μ c T _ hd,extendStandard_apply_other μ c S _ hd,restrict_lift] at he
  exact he

noncomputable def branchEquiv (μ : YoungDiagram) (h : 0<μ.card) :
    (Σ c:Corner μ, Standard (drop μ c)) ≃ Standard μ :=
  Equiv.ofBijective _ ⟨branch_extend_inj μ,branch_extend_surj μ h⟩

noncomputable def fcount (μ : YoungDiagram) := Fintype.card (Standard μ)

theorem fcount_branch (μ : YoungDiagram) (h : 0<μ.card) :
    fcount μ=∑ c:Corner μ,fcount (drop μ c) := by
  unfold fcount
  rw [←Fintype.card_congr (branchEquiv μ h),Fintype.card_sigma]

#print axioms fcount_branch
end BrentiHilbert
