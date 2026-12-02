module
public import MPIfinal
@[expose] public section
open Finset
namespace MPI
set_option linter.unusedSectionVars false

section
variable {V:Type*} [PartialOrder V] [DecidableEq V] [DecidableRel ((·≤·):V→V→Prop)]

def isComp (v u:V):Prop:=u≤v ∨ v≤u
instance decidableIsComp : DecidableRel (isComp (V:=V)):=fun v u=>inferInstanceAs (Decidable (u≤v∨v≤u))
def compMark (v:V) (u:V):Bool:=decide (isComp v u)
def restMark (v:V) (u:V):Bool:=decide (isComp v u ∧ u≠v)
def unrelatedMark (v:V) (u:V):Bool:=decide (incomp v u)
def relaxed (v:V) (x y:V):Prop:=x=v ∨ y=v ∨ ¬y≤x
instance decidableRelaxed (v:V) : DecidableRel (relaxed v):=fun x y=>inferInstanceAs (Decidable (x=v ∨ y=v ∨ ¬y≤x))

noncomputable def rawExtensions (S:Finset V) (v:V):Finset (List V):=
  S.toList.permutations.toFinset.filter (fun l=>l.Pairwise (relaxed v))

lemma mem_rawExtensions (S:Finset V) (v:V) (l:List V) :
    l∈rawExtensions S v ↔ l.Nodup ∧ l.toFinset=S ∧ l.Pairwise (relaxed v) := by
  simp only [rawExtensions,mem_filter,List.mem_toFinset,List.mem_permutations]
  have hN:=S.nodup_toList
  constructor
  · rintro ⟨hp,hL⟩
    exact ⟨hp.nodup_iff.mpr hN,by rw [List.toFinset_eq_of_perm _ _ hp,toList_toFinset],hL⟩
  · rintro ⟨hn,hs,hL⟩
    exact ⟨List.perm_of_nodup_nodup_toFinset_eq hn hN (by simpa using hs),hL⟩

lemma insert_relaxed (l:List V) (i:ℕ) (v:V) (h:l.Pairwise (relaxed v)) :
    (l.insertIdx i v).Pairwise (relaxed v) := by
  induction i generalizing l with
  | zero=>simp [List.insertIdx,relaxed,h]
  | succ i ih=>
    cases l with
    | nil=>simp
    | cons a l=>
      rw [List.insertIdx_succ_cons,List.pairwise_cons] at ⊢
      obtain ⟨ha,hl⟩:=List.pairwise_cons.mp h
      refine ⟨?_,ih l hl⟩
      intro b hb
      rcases List.eq_or_mem_of_mem_insertIdx hb with he|hm
      · subst b
        simp [relaxed]
      · exact ha _ hm

lemma insertIdx_idxOf (l:List V) (i:ℕ) (v:V) (hn:v∉l) (hi:i≤l.length) :
    (l.insertIdx i v).idxOf v=i := by
  induction i generalizing l with
  | zero=>simp [List.insertIdx]
  | succ i ih=>
    cases l with
    | nil=>simp at hi
    | cons a l=>
      have ha:a≠v:=fun he=>hn (he ▸ List.mem_cons_self)
      have hl:v∉l:=fun hm=>hn (List.mem_cons_of_mem _ hm)
      have hii:i≤l.length:=by simpa using hi
      simpa [List.insertIdx_succ_cons,List.idxOf_cons,ha,Ne.symm ha] using ih l hl hii

/-- There are at least n times as many v-relaxed extensions as extensions of P-v. -/
lemma raw_lower (S:Finset V) (v:V) (hv:v∈S) :
    S.card*extensionCount (S.erase v)≤(rawExtensions S v).card := by
  let T := (extensions (S.erase v)) ×ˢ range S.card
  have h:=Finset.card_le_card_of_injOn
    (fun p : List V×ℕ => p.1.insertIdx p.2 v)
    (s:=T) (t:=rawExtensions S v) (by
      intro p hp
      obtain ⟨hl,hi⟩:=mem_product.mp hp
      have hn:=ext_nodup hl
      have hvs:v∉p.1:=fun h=>(mem_erase.mp ((ext_mem hl).mp h)).1 rfl
      have hlen:p.1.length=(S.erase v).card:=by
        rw [←List.toFinset_card_of_nodup hn,(mem_extensions _ _).mp hl |>.2.1]
      have hpi:p.2≤p.1.length:=by rw [hlen,card_erase_of_mem hv]; exact Nat.le_pred_of_lt (mem_range.mp hi)
      have hperm: List.Perm (p.1.insertIdx p.2 v) (v::p.1):=List.perm_insertIdx _ _ hpi
      refine (mem_rawExtensions _ _ _).mpr ⟨hperm.nodup_iff.mpr (List.nodup_cons.mpr ⟨hvs,hn⟩),?_,?_⟩
      · rw [List.toFinset_eq_of_perm _ _ hperm,List.toFinset_cons,(mem_extensions _ _).mp hl |>.2.1,insert_erase hv]
      · apply insert_relaxed
        exact (ext_pairwise hl).imp (fun h=>Or.inr (Or.inr h)))
    (by
      intro p hp q hq heq
      change p.1.insertIdx p.2 v=q.1.insertIdx q.2 v at heq
      obtain ⟨hpL,hpi⟩:=mem_product.mp hp
      obtain ⟨hqL,hqi⟩:=mem_product.mp hq
      have hvp:v∉p.1:=fun h=>(mem_erase.mp ((ext_mem hpL).mp h)).1 rfl
      have hvq:v∉q.1:=fun h=>(mem_erase.mp ((ext_mem hqL).mp h)).1 rfl
      have hLp:p.1.length=(S.erase v).card:=by
        rw [←List.toFinset_card_of_nodup (ext_nodup hpL),(mem_extensions _ _).mp hpL |>.2.1]
      have hLq:q.1.length=(S.erase v).card:=by
        rw [←List.toFinset_card_of_nodup (ext_nodup hqL),(mem_extensions _ _).mp hqL |>.2.1]
      have hIp:p.2≤p.1.length:=by rw [hLp,card_erase_of_mem hv]; exact Nat.le_pred_of_lt (mem_range.mp hpi)
      have hIq:q.2≤q.1.length:=by rw [hLq,card_erase_of_mem hv]; exact Nat.le_pred_of_lt (mem_range.mp hqi)
      have hi:p.2=q.2:=by
        rw [←insertIdx_idxOf p.1 p.2 v hvp hIp,←insertIdx_idxOf q.1 q.2 v hvq hIq,heq]
      have hh := congrArg (fun l:List V=>l.eraseIdx p.2) heq
      change (p.1.insertIdx p.2 v).eraseIdx p.2=(q.1.insertIdx q.2 v).eraseIdx p.2 at hh
      rw [hi,List.eraseIdx_insertIdx_self,List.eraseIdx_insertIdx_self] at hh
      exact Prod.ext hh hi)
  simpa [T,extensionCount,Nat.mul_comm] using h

/-- A Boolean mask and both filtered subsequences uniquely reconstruct the list. -/
lemma list_eq_of_mask {p:V→Bool} {l m:List V}
    (hM:l.map p=m.map p) (hT:l.filter p=m.filter p)
    (hF:l.filter (fun a=>!(p a))=m.filter (fun a=>!(p a))) : l=m := by
  induction l generalizing m with
  | nil=>cases m <;> simp_all
  | cons a l ih=>
    cases m with
    | nil=>simp at hM
    | cons b m=>
      simp only [List.map_cons,List.cons.injEq] at hM
      cases hav:p a <;> have hbv : p b=p a := hM.1.symm <;>
        simp [hav] at hbv <;> simp [hav,hbv] at hT hF
      · obtain ⟨he,hrest⟩:=hF
        rw [he,ih hM.2 hT hrest]
      · obtain ⟨he,hrest⟩:=hT
        rw [he,ih hM.2 hrest hF]

lemma unrelatedMark_eq_not (v u:V) : unrelatedMark v u = !(compMark v u) := by
  unfold unrelatedMark compMark isComp incomp
  by_cases h1:u≤v <;> by_cases h2:v≤u <;> simp [h1,h2]

lemma filter_rest_eq_erase (v:V) (l:List V) (hn:l.Nodup) :
    l.filter (restMark v)=(l.filter (compMark v)).erase v := by
  rw [(hn.filter _).erase_eq_filter,List.filter_filter]
  apply List.filter_congr
  intro a ha
  unfold restMark compMark
  by_cases h:isComp v a <;> by_cases he:a=v <;> simp [h,he]

lemma list_reconstruct_comparable {l m:List V} {v:V} (hl:l.Nodup) (hm:m.Nodup)
    (hvl:v∈l) (hvm:v∈m) (hM:l.map (compMark v)=m.map (compMark v))
    (hD:l.filter (unrelatedMark v)=m.filter (unrelatedMark v))
    (hC:l.filter (restMark v)=m.filter (restMark v))
    (hi:(l.filter (compMark v)).idxOf v=(m.filter (compMark v)).idxOf v) : l=m := by
  let L:=l.filter (compMark v)
  let M:=m.filter (compMark v)
  have hvL:v∈L:=List.mem_filter.mpr ⟨hvl,by simp [compMark,isComp]⟩
  have hvM:v∈M:=List.mem_filter.mpr ⟨hvm,by simp [compMark,isComp]⟩
  have hErase:L.erase v=M.erase v:=by
    simpa only [filter_rest_eq_erase v l hl,filter_rest_eq_erase v m hm,L,M] using hC
  have hrecL:(L.erase v).insertIdx (L.idxOf v) v=L := by
    rw [List.erase_eq_eraseIdx_of_idxOf (rfl : L.idxOf v=L.idxOf v)]
    simpa only [List.getElem_idxOf] using List.insertIdx_eraseIdx_getElem (List.idxOf_lt_length_of_mem hvL)
  have hrecM:(M.erase v).insertIdx (M.idxOf v) v=M := by
    rw [List.erase_eq_eraseIdx_of_idxOf (rfl : M.idxOf v=M.idxOf v)]
    simpa only [List.getElem_idxOf] using List.insertIdx_eraseIdx_getElem (List.idxOf_lt_length_of_mem hvM)
  change L.idxOf v=M.idxOf v at hi
  rw [hErase,hi] at hrecL
  have hf:L=M:=hrecL.symm.trans hrecM
  apply list_eq_of_mask hM hf
  have hf: unrelatedMark v = fun a=>!(compMark v a) := funext (unrelatedMark_eq_not v)
  rwa [←hf]

/-- Precise normalization target. The witnesses have identical comparable-position masks,
unrelated subsequences, and comparable subsequences after deleting v. -/
def NormalizeExists : Prop :=
  ∀ (v:V) (l:List V), l.Nodup → v∈l → l.Pairwise (relaxed v) →
    ∃ L:List V, L.Nodup ∧ L.toFinset=l.toFinset ∧ L.Pairwise (fun x y=>¬y≤x) ∧
      L.map (compMark v)=l.map (compMark v) ∧
      L.filter (unrelatedMark v)=l.filter (unrelatedMark v) ∧
      L.filter (restMark v)=l.filter (restMark v)

def compDistinct (v u:V):Prop:=isComp v u ∧ u≠v
instance decidableCompDistinct : DecidableRel (compDistinct (V:=V)):=fun v u=>inferInstanceAs (Decidable (isComp v u ∧ u≠v))

lemma comp_count_eq_width {S:Finset V} {v:V} (hv:v∈S) : (S.filter (isComp v)).card=width compDistinct S v := by
  have he: S.filter (isComp v) = insert v (S.filter (compDistinct v)) := by
    ext u
    simp only [mem_filter,mem_insert,compDistinct]
    by_cases h:u=v
    · subst u
      simp [isComp,hv]
    · simp [h]
  rw [he,card_insert_of_notMem]
  · rfl
  · intro h
    exact (mem_filter.mp h).2.2 rfl

lemma raw_upper (hN:NormalizeExists (V:=V)) (S:Finset V) (v:V) (hv:v∈S) :
    (rawExtensions S v).card≤width compDistinct S v*extensionCount S := by
  classical
  have hEx : ∀ l∈rawExtensions S v, ∃ L, L∈extensions S ∧
      L.map (compMark v)=l.map (compMark v) ∧
      L.filter (unrelatedMark v)=l.filter (unrelatedMark v) ∧
      L.filter (restMark v)=l.filter (restMark v) := by
    intro l hl
    obtain ⟨hn,hs,hr⟩:=(mem_rawExtensions S v l).mp hl
    have hvl:v∈l:=by rw [←List.mem_toFinset,hs]; exact hv
    obtain ⟨L,hnL,hsL,hPair,hM,hD,hC⟩:=hN v l hn hvl hr
    exact ⟨L,(mem_extensions S L).mpr ⟨hnL,hsL.trans hs,hPair⟩,hM,hD,hC⟩
  let normalized (l:List V) : List V := if h:l∈rawExtensions S v then (hEx l h).choose else []
  have hSpec : ∀l∈rawExtensions S v, normalized l∈extensions S ∧
        (normalized l).map (compMark v)=l.map (compMark v) ∧
        (normalized l).filter (unrelatedMark v)=l.filter (unrelatedMark v) ∧
        (normalized l).filter (restMark v)=l.filter (restMark v) := by
    intro l hl
    simpa [normalized,hl] using (hEx l hl).choose_spec
  have hc:=Finset.card_le_card_of_injOn
    (fun l:List V=>(normalized l,(l.filter (compMark v)).idxOf v))
    (s:=rawExtensions S v) (t:=(extensions S) ×ˢ range (width compDistinct S v)) (by
      intro l hl
      refine mem_product.mpr ⟨(hSpec l hl).1,mem_range.mpr ?_⟩
      obtain ⟨hn,hs,hr⟩:=(mem_rawExtensions S v l).mp hl
      have hvl:v∈l:=by rw [←List.mem_toFinset,hs]; exact hv
      have hvL:v∈l.filter (compMark v):=List.mem_filter.mpr ⟨hvl,by simp [compMark,isComp]⟩
      have hlen : (l.filter (compMark v)).length = width compDistinct S v := by
        rw [←List.toFinset_card_of_nodup (hn.filter _),←comp_count_eq_width hv]
        congr 1
        ext u
        simp [compMark,hs]
      rw [←hlen]
      exact List.idxOf_lt_length_of_mem hvL)
    (by
      intro l hl m hm he
      have heq:=congrArg Prod.fst he
      have hi:=congrArg Prod.snd he
      change normalized l=normalized m at heq
      change (l.filter (compMark v)).idxOf v=(m.filter (compMark v)).idxOf v at hi
      obtain ⟨hnl,hsl,_⟩:=(mem_rawExtensions S v l).mp hl
      obtain ⟨hnm,hsm,_⟩:=(mem_rawExtensions S v m).mp hm
      have hvl:v∈l:=by rw [←List.mem_toFinset,hsl]; exact hv
      have hvm:v∈m:=by rw [←List.mem_toFinset,hsm]; exact hv
      have hL:=hSpec l hl
      have hM:=hSpec m hm
      rw [heq] at hL
      exact list_reconstruct_comparable hnl hnm hvl hvm (hL.2.1.symm.trans hM.2.1)
        (hL.2.2.1.symm.trans hM.2.2.1) (hL.2.2.2.symm.trans hM.2.2.2) hi)
  simpa [extensionCount,Nat.mul_comm] using hc

theorem deletion_lower (hN:NormalizeExists (V:=V)) (S:Finset V) (v:V) (hv:v∈S) :
    S.card*extensionCount (S.erase v)≤width compDistinct S v*extensionCount S :=
  (raw_lower S v hv).trans (raw_upper hN S v hv)

end
end MPI
