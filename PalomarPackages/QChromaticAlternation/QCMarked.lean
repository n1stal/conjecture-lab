module
public import QCGreedyCore
public import Mathlib.Data.Fintype.Card
@[expose] public section
open Finset
namespace QC
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V]
abbrev Edge (V : Type*) := V × V

def HasMark (W : Finset V) (f : V → V) (a : V) : Prop :=
  ∃ w ∈ W, f w = f a
instance (W : Finset V) (f : V → V) (a : V) : Decidable (HasMark W f a) :=
  inferInstanceAs (Decidable (∃ w ∈ W, f w = f a))

def MarkInjective (W : Finset V) (f : V → V) : Prop :=
  ∀ a ∈ W, ∀ b ∈ W, f a = f b → a=b

def MarkCover (W : Finset V) (f : V → V) : Prop :=
  ∀ a, HasMark W f a

def ok (W : Finset V) (f : V → V) (e : Edge V) : Bool :=
  decide (f e.1 ≠ f e.2 ∧ ¬ (HasMark W f e.1 ∧ HasMark W f e.2))

def step (f : V → V) (e : Edge V) : V → V := merge f e.1 e.2

abbrev acc (W : Finset V) := accepted (ok W) step
abbrev rej (W : Finset V) := rejected (ok W) step

def chosen (es : List (Edge V)) (A : Finset (Edge V)) : List (Edge V) :=
  es.filter (fun e => decide (e∈A))

def finalClass (f : V → V) (es : List (Edge V)) (A : Finset (Edge V)) : V → V :=
  foldMerge f (chosen es A)

theorem hasMark_coarser (W : Finset V) (f g : V → V) (h : Coarser f g) {a : V}
    (ha : HasMark W f a) : HasMark W g a := by
  obtain ⟨w,hw,he⟩ := ha
  exact ⟨w,hw,h w a he⟩

theorem markInjective_merge (W : Finset V) (f : V → V) (e : Edge V)
    (hf : MarkInjective W f) (hok : ok W f e = true) :
    MarkInjective W (step f e) := by
  have hh : ¬ (HasMark W f e.1 ∧ HasMark W f e.2) := ((of_decide_eq_true hok):_
    ).2
  intro x hx y hy hxy
  change (if f x = f e.2 then f e.1 else f x) =
    (if f y = f e.2 then f e.1 else f y) at hxy
  split at hxy <;> split at hxy
  · exact hf x hx y hy (by aesop)
  · exact (hh ⟨⟨y,hy,hxy.symm⟩,⟨x,hx,by assumption⟩⟩).elim
  · exact (hh ⟨⟨x,hx,hxy⟩,⟨y,hy,by assumption⟩⟩).elim
  · exact hf x hx y hy hxy

theorem final_coarser (f : V → V) (es : List (Edge V)) (A : Finset (Edge V)) :
    Coarser f (finalClass f es A) := foldMerge_coarser f _

theorem mem_chosen (es : List (Edge V)) (A : Finset (Edge V)) (e : Edge V) :
    e ∈ chosen es A ↔ e ∈ es ∧ e ∈ A := by simp [chosen]

theorem final_spec {C : Type*} (f : V → V) (es : List (Edge V)) (A : Finset (Edge V))
    (g : V → C) :
    Coarser (finalClass f es A) g ↔
      Coarser f g ∧ ∀ e∈es, e∈A → g e.1 = g e.2 := by
  rw [finalClass,foldMerge_spec]
  simp only [Compatible,mem_chosen,and_imp]

theorem final_cons_yes (f : V → V) (e : Edge V) (es : List (Edge V))
    (A : Finset (Edge V)) (h : e∈A) :
    finalClass f (e::es) A = finalClass (step f e) es A := by
  obtain ⟨a,b⟩:=e
  simp [finalClass,chosen,foldMerge,step,h]

theorem final_cons_no (f : V → V) (e : Edge V) (es : List (Edge V))
    (A : Finset (Edge V)) (h : e∉A) :
    finalClass f (e::es) A = finalClass f es A := by
  simp [finalClass,chosen,h]

theorem final_congr (f : V → V) (es : List (Edge V)) (A B : Finset (Edge V))
    (h : ∀ e∈es,e∈A ↔ e∈B) :
    finalClass f es A = finalClass f es B := by
  unfold finalClass chosen
  congr 1
  apply List.filter_congr
  intro e he
  simp [h e he]

theorem final_erase_head (f : V → V) (es : List (Edge V)) (A : Finset (Edge V))
    (e : Edge V) (he : e∉es) :
    finalClass f es (A.erase e) = finalClass f es A := by
  apply final_congr
  intro a ha
  have hne : a ≠ e := fun h => he (h ▸ ha)
  simp [hne]

theorem valid_final (W : Finset V) (f : V → V) (es : List (Edge V)) (B : Finset (Edge V))
    (hn : es.Nodup) (hf : MarkInjective W f) (hb : acc W f es B = B) :
    MarkInjective W (finalClass f es B) ∧
      (parts (finalClass f es B)).card + B.card = (parts f).card ∧
      ∀ e∈rej W f es B, finalClass f es B e.1 ≠ finalClass f es B e.2 →
        HasMark W (finalClass f es B) e.1 ∧ HasMark W (finalClass f es B) e.2 := by
  induction es generalizing f B with
  | nil =>
    have he : B=∅ := hb.symm
    simpa [finalClass,chosen,foldMerge,rejected,he] using hf
  | cons e es ih =>
    obtain ⟨hne,hn'⟩:=List.nodup_cons.mp hn
    have hnot : ∀ g : V → V, ∀ A, e ∉ acc W g es A := by
      intro g A he
      exact hne (List.mem_toFinset.mp (accepted_subset_list (ok W) step g es A he))
    by_cases he : e∈B
    · have hok : ok W f e = true := by
        by_contra hh
        have hh' : acc W f (e::es) B = acc W f es B := by simp [accepted,hh]
        exact hnot f B ((hh'.symm.trans hb).symm ▸ he)
      let B' := B.erase e
      have hb' : acc W (step f e) es B' = B' := by
        have hb0 : insert e (acc W (step f e) es B) = B := by
          simpa [accepted,he,hok] using hb
        have hh := congrArg (fun C : Finset (Edge V) => C.erase e) hb0
        have hh' : acc W (step f e) es B = B' := by
          simpa [B',erase_insert,hnot] using hh
        change accepted (ok W) step (step f e) es (B.erase e) = B'
        rw [accepted_erase_head (ok W) step _ _ _ hne]
        exact hh'
      obtain ⟨h1,h2,h3⟩ := ih (step f e) B' hn' (markInjective_merge W f e hf hok) hb'
      have hf' : finalClass f (e::es) B = finalClass (step f e) es B' := by
        rw [final_cons_yes f e es B he, final_erase_head _ _ _ _ hne]
      rw [hf']
      refine ⟨h1,?_,?_⟩
      · have hne' : f e.1 ≠ f e.2 := ((of_decide_eq_true hok):_).1
        have hc := parts_card_merge f e.1 e.2 hne'
        have hBcard := card_erase_add_one he
        change (parts (step f e)).card + 1 = (parts f).card at hc
        change (parts (finalClass (step f e) es B')).card + (B.erase e).card =
          (parts (step f e)).card at h2
        omega
      · intro a ha hna
        have ha' : a∈rej W (step f e) es B' := by
          change a ∈ rejected (ok W) step (step f e) es (B.erase e)
          rw [rejected_erase_head (ok W) step _ _ _ hne]
          simpa [rejected,he] using ha
        exact h3 a ha' hna
    · have hb' : acc W f es B = B := by simpa [accepted,he] using hb
      obtain ⟨h1,h2,h3⟩ := ih f B hn' hf hb'
      rw [final_cons_no f e es B he]
      refine ⟨h1,h2,?_⟩
      intro a ha hna
      by_cases hok : ok W f e = true
      · have hfalse : ¬ ok W f e = false := by simp [hok]
        exact h3 a (by simpa [rejected,he,hfalse] using ha) hna
      · have hof : ok W f e = false := Bool.eq_false_of_not_eq_true hok
        have ha' : a∈insert e (rej W f es B) := by simpa [rejected,he,hof] using ha
        rcases mem_insert.mp ha' with rfl|ha'
        · have hne' : f a.1 ≠ f a.2 := fun h => hna (final_coarser f es B _ _ h)
          have hbmarked : HasMark W f a.1 ∧ HasMark W f a.2 := by
            by_contra hh
            exact hok (decide_eq_true ⟨hne',hh⟩)
          exact ⟨hasMark_coarser W f _ (final_coarser f es B) hbmarked.1,
            hasMark_coarser W f _ (final_coarser f es B) hbmarked.2⟩
        · exact h3 a ha' hna

theorem markCover_card_parts (W : Finset V) (f : V → V)
    (hi : MarkInjective W f) (hc : MarkCover W f) : (parts f).card = W.card := by
  have he : parts f = W.image f := by
    ext a
    constructor
    · intro h
      obtain ⟨v,hv⟩ := (mem_parts f a).mp h
      obtain ⟨w,hw,hwv⟩ := hc v
      exact mem_image.mpr ⟨w,hw,hwv.trans hv⟩
    · exact fun h => mem_image.mpr (by
        obtain ⟨w,_,hw⟩:=mem_image.mp h
        exact ⟨w,mem_univ _,hw⟩)
  rw [he,card_image_of_injOn]
  intro a ha b hb hab
  exact hi a ha b hb hab

theorem parts_id_card : (parts (id : V → V)).card = Fintype.card V := by
  simp [parts]
end QC
