module
public import MPIupper
public import Mathlib.Data.List.Permutation
public import Mathlib.Data.List.InsertIdx
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Finset.Prod
@[expose] public section
open Finset
namespace MPI
universe u
section
variable {V:Type u} [hP : PartialOrder V] [hE : DecidableEq V] [hL : DecidableRel (fun a b : V => a ≤ b)]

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

def preds (S:Finset V) (v:V):Finset V:=S.filter (fun u=>u≤v ∧ u≠v)

lemma ext_position_lower {S:Finset V} {l:List V} (hl:l∈extensions S) {v:V} (hv:v∈S) :
    (preds S v).card≤l.idxOf v := by
  have hs:preds S v ⊆ (l.take (l.idxOf v)).toFinset := by
    intro u hu
    have hh:=mem_filter.mp hu
    rw [List.mem_toFinset,List.mem_take_iff_idxOf_lt ((ext_mem hl).mpr hh.1)]
    exact ext_pred_before hl hh.1 hv (lt_of_le_of_ne hh.2.1 hh.2.2)
  have hcard: ((l.take (l.idxOf v)).toFinset).card=l.idxOf v := by
    rw [List.toFinset_card_of_nodup ((ext_nodup hl).take),List.length_take,min_eq_left List.idxOf_le_length]
  exact hcard ▸ card_le_card hs

lemma ext_position_upper {S:Finset V} {l:List V} (hl:l∈extensions S) {v:V} (hv:v∈S) :
    l.idxOf v≤(preds S v).card+(S.filter (incomp v)).card := by
  have hs: (l.take (l.idxOf v)).toFinset⊆preds S v ∪ S.filter (incomp v) := by
    intro u hu
    have hU: u∈S:=(ext_mem hl).mp (List.mem_of_mem_take (List.mem_toFinset.mp hu))
    have hidx:= (List.mem_take_iff_idxOf_lt ((ext_mem hl).mpr hU)).mp (List.mem_toFinset.mp hu)
    have hnot:=ext_before hl hU hv hidx
    rw [mem_union]
    by_cases h:u≤v
    · exact Or.inl (mem_filter.mpr ⟨hU,⟨h,fun e=>hnot (e ▸ le_rfl)⟩⟩)
    · exact Or.inr (mem_filter.mpr ⟨hU,⟨hnot,h⟩⟩)
  have hcard: ((l.take (l.idxOf v)).toFinset).card=l.idxOf v := by
    rw [List.toFinset_card_of_nodup ((ext_nodup hl).take),List.length_take,min_eq_left List.idxOf_le_length]
  exact (hcard ▸ card_le_card hs).trans (card_union_le _ _)

lemma ext_encode_inj {S:Finset V} {v:V} (hv:v∈S) :
    Set.InjOn (fun l:List V=>(l.erase v,l.idxOf v-(preds S v).card)) (↑(extensions S):Set (List V)) := by
  intro l hl m hm heq
  have hh1 := congrArg Prod.fst heq
  have hh2 := congrArg Prod.snd heq
  change l.erase v=m.erase v at hh1
  change l.idxOf v-(preds S v).card=m.idxOf v-(preds S v).card at hh2
  have hlidx:=ext_position_lower hl hv
  have hmidx:=ext_position_lower hm hv
  have hi:l.idxOf v=m.idxOf v:=by omega
  have hlv: v∈l := (ext_mem hl).mpr hv
  have hmv: v∈m := (ext_mem hm).mpr hv
  have hrecL:(l.erase v).insertIdx (l.idxOf v) v=l := by
    rw [List.erase_eq_eraseIdx_of_idxOf (rfl : l.idxOf v=l.idxOf v)]
    simpa only [List.getElem_idxOf]  using
      List.insertIdx_eraseIdx_getElem (List.idxOf_lt_length_of_mem hlv)
  have hrecM:(m.erase v).insertIdx (m.idxOf v) v=m := by
    rw [List.erase_eq_eraseIdx_of_idxOf (rfl : m.idxOf v=m.idxOf v)]
    simpa only [List.getElem_idxOf]  using
      List.insertIdx_eraseIdx_getElem (List.idxOf_lt_length_of_mem hmv)
  rw [hh1,hi] at hrecL
  exact hrecL.symm.trans hrecM

theorem deletion_bound (S:Finset V) (v:V) (hv:v∈S) :
    extensionCount S≤width incomp S v*extensionCount (S.erase v) := by
  have h := Finset.card_le_card_of_injOn
    (fun l:List V=>(l.erase v,l.idxOf v-(preds S v).card))
    (t:=(extensions (S.erase v)) ×ˢ range (width incomp S v))
    (fun l hl=>mem_product.mpr ⟨ext_erase hl v,mem_range.mpr (by
      have hb:=ext_position_upper hl hv
      change l.idxOf v-(preds S v).card < width incomp S v
      unfold width
      omega)⟩)
    (ext_encode_inj hv)
  simpa [extensionCount,Nat.mul_comm] using h

end
end MPI
