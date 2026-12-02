module
public import QCMarked
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
@[expose] public section
open Finset Function
namespace QC
set_option linter.unusedSectionVars false
variable {V W C : Type*} [Fintype V] [DecidableEq V] [DecidableEq W] [DecidableEq C]

def PartType (f : V → W) := {w : W // w∈parts f}
noncomputable instance (f : V → W) : Fintype (PartType f) := FinsetCoe.fintype _
instance (f : V → W) : DecidableEq (PartType f) :=
  inferInstanceAs (DecidableEq {w : W // w∈parts f})

def partOf (f : V → W) (v : V) : PartType f :=
  ⟨f v,(mem_parts f (f v)).mpr ⟨v,rfl⟩⟩
@[simp] theorem partOf_eq (f : V → W) (u v : V) : partOf f u = partOf f v ↔ f u=f v :=
  Subtype.ext_iff

theorem partOf_surj (f : V → W) : Surjective (partOf f) := by
  intro a
  obtain ⟨v,hv⟩:=(mem_parts f a.val).mp a.property
  exact ⟨v,Subtype.ext hv⟩

noncomputable def partRep (f : V → W) (a : PartType f) : V :=
  Classical.choose (partOf_surj f a)

@[simp] theorem partOf_rep (f : V → W) (a : PartType f) :
    partOf f (partRep f a) = a := Classical.choose_spec (partOf_surj f a)

theorem partRep_val (f : V → W) (a : PartType f) : f (partRep f a) = a.val :=
  congrArg Subtype.val (partOf_rep f a)

def partWeight (f : V → W) (a : PartType f) : ℕ :=
  (fiber f a.val).card

theorem partWeight_pos (f : V → W) (a : PartType f) : 0<partWeight f a :=
  card_fiber_pos f a.val a.property

theorem part_eq_rep (f : V → W) (v : V) : f (partRep f (partOf f v)) = f v :=
  partRep_val f (partOf f v)

noncomputable def partsEquiv (f : V → W) (g : V → C) (h : SameClasses f g) :
    PartType f ≃ PartType g where
  toFun a := partOf g (partRep f a)
  invFun b := partOf f (partRep g b)
  left_inv a := by
    apply Subtype.ext
    change f (partRep g (partOf g (partRep f a))) = a.val
    calc
      _ = f (partRep f a) := (h _ _).mpr (partRep_val g _)
      _ = _ := partRep_val f a
  right_inv b := by
    apply Subtype.ext
    change g (partRep f (partOf f (partRep g b))) = b.val
    calc
      _ = g (partRep g b) := (h _ _).mp (partRep_val f _)
      _ = _ := partRep_val g b

theorem partsEquiv_weight (f : V → W) (g : V → C) (h : SameClasses f g)
    (a : PartType f) :
      partWeight f a = partWeight g (partsEquiv f g h a) := by
  unfold partWeight
  congr 1
  ext v
  simp only [mem_fiber]
  change f v = a.val ↔ g v = g (partRep f a)
  rw [← partRep_val f a, h]

theorem parts_same_card (f : V → W) (g : V → C) (h : SameClasses f g) :
    (parts f).card = (parts g).card := by
  have hh := Fintype.card_congr (partsEquiv f g h)
  simpa [PartType] using hh

theorem sum_partWeight (f : V → W) : ∑ a : PartType f, partWeight f a = Fintype.card V := by
  classical
  have h := (Finset.card_eq_sum_card_image f (univ : Finset V)).symm
  change ∑ a ∈ (parts f).attach, (fiber f a.val).card = Fintype.card V
  rw [Finset.sum_attach (parts f) (fun w => (fiber f w).card)]
  simpa [parts,fiber] using h

def quotientEdges (f : V → W) (es : List (Edge V)) (R : Finset (Edge V)) :
    List (Edge (PartType f)) :=
  (chosen es R).map (fun e => (partOf f e.1,partOf f e.2))

def quotientClass (f : V → W) (es : List (Edge V)) (R : Finset (Edge V)) :
    PartType f → PartType f :=
  foldMerge id (quotientEdges f es R)

theorem quotient_spec {D : Type*} (f : V → W) (es : List (Edge V)) (R : Finset (Edge V))
    (g : PartType f → D) :
    Coarser (quotientClass f es R) g ↔
      ∀ e∈es,e∈R → g (partOf f e.1)=g (partOf f e.2) := by
  rw [quotientClass,foldMerge_id_spec]
  simp only [quotientEdges,Compatible,List.mem_map,mem_chosen]
  constructor
  · intro h e he hr
    exact h _ ⟨e,⟨he,hr⟩,rfl⟩
  · intro h e he
    obtain ⟨e',⟨he',hr⟩,rfl⟩:=he
    exact h e' he' hr

theorem quotient_sameclasses (es : List (Edge V)) (B C R : Finset (Edge V))
    (_hB : B ⊆ es.toFinset) (_hC : C ⊆ es.toFinset) (_hR : R ⊆ es.toFinset)
    (hCy : ∀ e∈C, finalClass id es B e.1 = finalClass id es B e.2) :
      SameClasses (finalClass id es (B∪C∪R))
        ((quotientClass (finalClass id es B) es R) ∘ partOf (finalClass id es B)) := by
  let f:=finalClass (id : V→V) es B
  let g:=finalClass (id : V→V) es (B∪C∪R)
  let h:=quotientClass f es R
  have hfg : Coarser f g := by
    apply (final_spec id es B g).mpr
    refine ⟨by intro x y h; simpa using congrArg g h, ?_⟩
    intro e he heB
    apply ((final_spec id es (B∪C∪R) g).mp (coarser_refl g)).2 e he
    exact mem_union_left _ (mem_union_left _ heB)
  have hcompat : ∀ e∈es,e∈B∪C∪R → (h ∘ partOf f) e.1 = (h ∘ partOf f) e.2 := by
    intro e he hes
    rcases mem_union.mp hes with hb|hr
    · rcases mem_union.mp hb with hb|hc
      · have heq := ((final_spec id es B f).mp (coarser_refl f)).2 e he hb
        exact congrArg h ((partOf_eq f _ _).mpr heq)
      · exact congrArg h ((partOf_eq f _ _).mpr (hCy e hc))
    · exact ((quotient_spec f es R h).mp (coarser_refl h)) e he hr
  have h1 : Coarser g (h ∘ partOf f) := by
    apply (final_spec id es (B∪C∪R) _).mpr
    exact ⟨by intro x y hxy; simpa using congrArg (h ∘ partOf f) hxy,hcompat⟩
  let u : PartType f→V := fun a => g (partRep f a)
  have hu : ∀ v, u (partOf f v)=g v := fun v => hfg _ _ (part_eq_rep f v)
  have h2 : Coarser h u := by
    apply (quotient_spec f es R u).mpr
    intro e he hr
    rw [hu,hu]
    exact ((final_spec id es (B∪C∪R) g).mp (coarser_refl g)).2 e he (mem_union_right _ hr)
  intro x y
  constructor
  · exact h1 x y
  · intro hh
    have hxy:=h2 (partOf f x) (partOf f y) hh
    rw [hu,hu] at hxy
    exact hxy

theorem cover_of_cover_full (marks : Finset V) (es : List (Edge V)) (A B : Finset (Edge V))
    (hn : es.Nodup) (hA : A⊆es.toFinset) (hb : acc marks id es A=B)
    (hc : MarkCover marks (finalClass id es A)) : MarkCover marks (finalClass id es B) := by
  let f:=finalClass (id : V→V) es B
  let g:=finalClass (id : V→V) es A
  have hv : acc marks id es B=B := by
    rw [←hb]
    exact accepted_idem _ _ _ _ _ hn
  obtain ⟨hsub,hrej⟩:=(fibre_iff _ _ _ _ _ _ hn hA hv).mp hb
  have hmi : MarkInjective marks (id : V→V) := by intro x hx y hy h; exact h
  obtain ⟨_,_,hcross⟩ := valid_final marks id es B hn hmi hv
  intro v
  by_contra hnot
  let c : V→Bool := fun u => decide (f u=f v)
  have hcompat : ∀ e∈es,e∈A → c e.1=c e.2 := by
    intro e he ha
    by_cases h1 : e∈B
    · have hh:=((final_spec id es B f).mp (coarser_refl f)).2 e he h1
      simp [c,hh]
    · have hr:=hrej (mem_sdiff.mpr ⟨ha,h1⟩)
      by_cases h2:f e.1=f e.2
      · simp [c,h2]
      · obtain ⟨ha1,ha2⟩:=hcross e hr h2
        have hn1 : f e.1 ≠ f v := by
          intro hh; obtain ⟨w,hw,hwe⟩:=ha1
          exact hnot ⟨w,hw,hwe.trans hh⟩
        have hn2 : f e.2 ≠ f v := by
          intro hh; obtain ⟨w,hw,hwe⟩:=ha2
          exact hnot ⟨w,hw,hwe.trans hh⟩
        simp [c,hn1,hn2]
  have hgc : Coarser g c := (final_spec id es A c).mpr
    ⟨by intro x y h; simpa using congrArg c h,hcompat⟩
  obtain ⟨w,hw,hwe⟩:=hc v
  have hcv:=hgc w v hwe
  have hwf : f w=f v := by simpa [c] using hcv
  exact hnot ⟨w,hw,hwf⟩
end QC
