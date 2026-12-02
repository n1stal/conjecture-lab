module
public import RealGraphModel
@[expose] public section
namespace LWWFree
open Finset
open scoped BigOperators

/-- Computable order pattern of five vertex labels, encoded as seven signs. -/
def labelProfile (chain:Bool)(a:Fin 5→Fin 5):Fin 7→Fin 3 :=
  fun e=>if a (edges chain e).1 < a (edges chain e).2 then 0
    else if a (edges chain e).1=a (edges chain e).2 then 1 else 2

def profileSet (chain:Bool):Finset (Fin 7→Fin 3) :=
  (univ:Finset (Fin 5→Fin 5)).image (labelProfile chain)

noncomputable section
open Classical
set_option linter.unusedSimpArgs false

def lessSet (c:Fin 5→ℝ)(i:Fin 5):Finset (Fin 5):=univ.filter (fun j=>c j < c i)

theorem lessSet_card (c:Fin 5→ℝ)(i:Fin 5):(lessSet c i).card < 5 := by
  have hsub : lessSet c i⊆(univ:Finset (Fin 5)).erase i := by
    intro j hj
    have hjlt := (mem_filter.mp hj).2
    refine mem_erase.mpr ⟨?_,mem_univ _⟩
    intro h; subst j; exact (lt_irrefl _ hjlt)
  have h:=card_le_card hsub
  simp at h
  omega

def rankLabel (c:Fin 5→ℝ)(i:Fin 5):Fin 5 := ⟨(lessSet c i).card,lessSet_card c i⟩

theorem rankLabel_mono_strict (c:Fin 5→ℝ)(i j:Fin 5)(h:c i < c j):rankLabel c i < rankLabel c j := by
  have hs : lessSet c i⊆lessSet c j := by
    intro a ha
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ha).2.trans h⟩
  have hn : lessSet c i≠lessSet c j := by
    intro he
    have hmem : i∈lessSet c j:=mem_filter.mpr ⟨mem_univ _,h⟩
    rw [←he] at hmem
    exact (lt_irrefl _ (mem_filter.mp hmem).2)
  change (lessSet c i).card < (lessSet c j).card
  exact card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hs,hn⟩)

theorem rankLabel_eq_of_eq (c:Fin 5→ℝ)(i j:Fin 5)(h:c i=c j):rankLabel c i=rankLabel c j := by
  apply Fin.ext
  change (lessSet c i).card=(lessSet c j).card
  have he:lessSet c i=lessSet c j:=by ext a; simp [lessSet,h]
  rw [he]

theorem rankLabel_lt_iff (c:Fin 5→ℝ)(i j:Fin 5):rankLabel c i < rankLabel c j↔c i < c j := by
  constructor
  · intro h
    rcases lt_trichotomy (c i) (c j) with hlt|he|hgt
    · exact hlt
    · exact False.elim ((ne_of_lt h) (rankLabel_eq_of_eq c i j he))
    · exact False.elim ((not_lt_of_ge (rankLabel_mono_strict c j i hgt).le) h)
  · exact rankLabel_mono_strict c i j

theorem rankLabel_eq_iff (c:Fin 5→ℝ)(i j:Fin 5):rankLabel c i=rankLabel c j↔c i=c j := by
  constructor
  · intro h
    rcases lt_trichotomy (c i) (c j) with hlt|he|hgt
    · exact False.elim ((ne_of_lt (rankLabel_mono_strict c i j hlt)) h)
    · exact he
    · exact False.elim ((ne_of_lt (rankLabel_mono_strict c j i hgt)) h.symm)
  · exact rankLabel_eq_of_eq c i j

theorem labelProfile_rank (chain:Bool)(c:Fin 5→ℝ)(e:Fin 7):
    labelProfile chain (rankLabel c) e=LWWReal.sign3 (c (edges chain e).1-c (edges chain e).2) := by
  simp only [labelProfile,rankLabel_lt_iff,rankLabel_eq_iff]
  by_cases h:c (edges chain e).1 < c (edges chain e).2
  · rw [ite_eq_left h,(LWWReal.sign3_neg_iff _).2 (sub_neg.mpr h)]
  · rw [ite_eq_right h]
    by_cases he:c (edges chain e).1=c (edges chain e).2
    · rw [ite_eq_left he,(LWWReal.sign3_zero_iff _).2 (sub_eq_zero.mpr he)]
    · have hp:0 < c (edges chain e).1-c (edges chain e).2 :=
        sub_pos.mpr (lt_of_le_of_ne (le_of_not_gt h) (Ne.symm he))
      rw [ite_eq_right he,(LWWReal.sign3_pos_iff _).2 hp]

theorem labelProfile_real (chain:Bool)(a:Fin 5→Fin 5):
    ∃ x:VG,∀e:Fin 7,LWWReal.sign3 (formsReal chain e x)=labelProfile chain a e := by
  -- Coerce both values to real before subtracting.
  let y : VG:=fun i=>((a i.succ).val:ℝ)-(a 0).val
  have hx (i:Fin 5):realCoord i y=(a i).val-(a 0).val := by
    induction i using Fin.cases with
    | zero => simp
    | succ i => rfl
  refine ⟨y,fun e=>?_⟩
  rw [formsReal_apply,hx,hx]
  have he: ((a (edges chain e).1).val:ℝ)-(a 0).val-
      (((a (edges chain e).2).val:ℝ)-(a 0).val)
      = ((a (edges chain e).1).val:ℝ)-(a (edges chain e).2).val := by ring
  rw [he]
  unfold labelProfile
  by_cases h:a (edges chain e).1 < a (edges chain e).2
  · rw [ite_eq_left h,(LWWReal.sign3_neg_iff _).2]
    exact sub_neg.mpr (by exact_mod_cast h)
  · rw [ite_eq_right h]
    by_cases heq:a (edges chain e).1=a (edges chain e).2
    · rw [ite_eq_left heq,(LWWReal.sign3_zero_iff _).2]
      simp [heq]
    · have hg : a (edges chain e).2 < a (edges chain e).1 := lt_of_le_of_ne (le_of_not_gt h) (Ne.symm heq)
      rw [ite_eq_right heq,(LWWReal.sign3_pos_iff _).2]
      exact sub_pos.mpr (by exact_mod_cast hg)

theorem faces_eq_profiles (chain:Bool):
    LWWReal.faces (formsReal chain) ⊤ (univ:Finset (Fin 7))=profileSet chain := by
  ext f
  constructor
  · intro hf
    obtain ⟨_,x,_,hx⟩:= (mem_filter.mp hf).2
    refine mem_image.mpr ⟨rankLabel (fun i=>realCoord i x),mem_univ _,?_⟩
    funext e
    rw [labelProfile_rank]
    exact hx e (mem_univ e)
  · intro hf
    obtain ⟨a,_,rfl⟩:=mem_image.mp hf
    obtain ⟨x,hx⟩:=labelProfile_real chain a
    exact mem_filter.mpr ⟨mem_univ _,⟨fun e he=>False.elim (he (mem_univ _)),x,Submodule.mem_top,fun e _=>hx e⟩⟩

#print axioms faces_eq_profiles
end
end LWWFree
