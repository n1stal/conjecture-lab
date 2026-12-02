module
public import Mathlib.Order.Basic
public import Mathlib.Data.List.DropRight
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.Permutation
public import Mathlib.Data.List.InsertIdx
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Finset.Prod
@[expose] public section
open Finset
namespace LER
section
universe v
variable {V:Type v} [hP:PartialOrder V] [hE:DecidableEq V] [hR:DecidableRel (fun a b:V=>a≤b)]

def incomp (u v:V):Prop:= ¬u≤v ∧ ¬v≤u
instance decidableIncomp : DecidableRel (incomp (V:=V)) := fun u v=>inferInstanceAs (Decidable (¬u≤v ∧ ¬v≤u))

noncomputable def extensions (S:Finset V):Finset (List V) :=
  S.toList.permutations.toFinset.filter (fun l=>l.Pairwise (fun x y=>¬y≤x))

noncomputable def extensionCount (S:Finset V):ℕ := (extensions S).card

lemma mem_extensions (S:Finset V) (l:List V) :
    l∈extensions S ↔ l.Nodup ∧ l.toFinset=S ∧ l.Pairwise (fun x y=>¬y≤x) := by
  simp only [extensions,mem_filter,List.mem_toFinset,List.mem_permutations]
  have hN:=S.nodup_toList
  constructor
  · rintro ⟨hp,hL⟩
    exact ⟨hp.nodup_iff.mpr hN,by rw [List.toFinset_eq_of_perm _ _ hp,toList_toFinset],hL⟩
  · rintro ⟨hn,hs,hL⟩
    refine ⟨List.perm_of_nodup_nodup_toFinset_eq hn hN (by simpa using hs),hL⟩

lemma ext_empty : extensionCount (∅:Finset V)=1 := by
  simp [extensionCount,extensions,Finset.filter_singleton]

lemma ext_mem {S:Finset V} {l:List V} (hl:l∈extensions S) {x:V} :
    x∈l ↔ x∈S := by
  rw [←List.mem_toFinset,(mem_extensions S l).mp hl |>.2.1]

lemma ext_nodup {S:Finset V} {l:List V} (hl:l∈extensions S) : l.Nodup :=
  (mem_extensions S l).mp hl |>.1

lemma ext_pairwise {S:Finset V} {l:List V} (hl:l∈extensions S) : l.Pairwise (fun x y=>¬y≤x) :=
  (mem_extensions S l).mp hl |>.2.2

lemma ext_erase {S:Finset V} {l:List V} (hl:l∈extensions S) (v:V) :
    l.erase v∈extensions (S.erase v) := by
  refine (mem_extensions _ _).mpr ⟨(ext_nodup hl).erase _,?_,?_⟩
  · ext x
    simp only [List.mem_toFinset,mem_erase]
    rw [List.Nodup.mem_erase_iff (ext_nodup hl),ext_mem hl]
  · exact (ext_pairwise hl).sublist (List.erase_sublist (a:=v) (l:=l))

lemma ext_before {S:Finset V} {l:List V} (hl:l∈extensions S) {u v:V}
    (hu:u∈S) (hv:v∈S) (h:l.idxOf u<l.idxOf v) : ¬v≤u := by
  have hU:=List.idxOf_lt_length_of_mem ((ext_mem hl).mpr hu)
  have hV:=List.idxOf_lt_length_of_mem ((ext_mem hl).mpr hv)
  have hp:=List.pairwise_iff_getElem.mp (ext_pairwise hl) _ _ hU hV h
  simpa [List.getElem_idxOf,((ext_mem hl).mpr hu),((ext_mem hl).mpr hv)] using hp

lemma ext_pred_before {S:Finset V} {l:List V} (hl:l∈extensions S) {u v:V}
    (hu:u∈S) (hv:v∈S) (h:u<v) : l.idxOf u<l.idxOf v := by
  by_contra! h'
  rcases lt_or_eq_of_le h' with hlt|heq
  · exact (ext_before hl hv hu hlt) h.le
  · have hue: v=u := (List.idxOf_inj ((ext_mem hl).mpr hv)).mp heq
    exact h.ne hue.symm


end
end LER
