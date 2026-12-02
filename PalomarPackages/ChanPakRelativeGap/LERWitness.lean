module
public import LERGeneral
public import Mathlib.Data.Fintype.Sum
@[expose] public section
open Finset
namespace LER
set_option linter.unusedSectionVars false
section
variable {V:Type*} [PartialOrder V] [DecidableEq V] [DecidableRel ((·≤·):V→V→Prop)]
lemma chain_unique {L q:List V} {S:Finset V} (hL:L∈extensions S)
    (hq:q∈extensions S) (htot:∀ a∈S,∀ b∈S,a≤b∨b≤a) : q=L := by
  have hp := List.perm_of_nodup_nodup_toFinset_eq (ext_nodup hq) (ext_nodup hL)
    ((mem_extensions _ _).mp hq |>.2.1.trans ((mem_extensions _ _).mp hL |>.2.1.symm))
  have hsorted : ∀ l∈extensions S,l.Pairwise (·≤·) := by
    intro l hl
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij
    have ha:l[i]∈S:=(ext_mem hl).mp (List.getElem_mem hi)
    have hb:l[j]∈S:=(ext_mem hl).mp (List.getElem_mem hj)
    exact (htot _ ha _ hb).resolve_right (List.pairwise_iff_getElem.mp (ext_pairwise hl) _ _ hi hj hij)
  exact List.Perm.eq_of_pairwise (fun a b _ _ h1 h2=>le_antisymm h1 h2) (hsorted q hq) (hsorted L hL) hp
lemma insert_idx_incomp (L:List V) (y:V) (i:ℕ)
    (hp:L.Pairwise (fun x y=>¬y≤x)) (hy:∀ a∈L,incomp y a) :
    (L.insertIdx i y).Pairwise (fun x y=>¬y≤x) := by
  induction i generalizing L with
  | zero =>
    rw [List.insertIdx_zero,List.pairwise_cons]
    exact ⟨fun a ha=>(hy a ha).2,hp⟩
  | succ i ih =>
    cases L with
    | nil=>simp [List.insertIdx]
    | cons a L =>
      rw [List.insertIdx_succ_cons,List.pairwise_cons]
      have h:=List.pairwise_cons.mp hp
      refine ⟨?_,ih L h.2 (fun b hb=>hy b (List.mem_cons_of_mem a hb))⟩
      intro b hb
      rcases List.eq_or_mem_of_mem_insertIdx hb with rfl|hb
      · exact (hy _ List.mem_cons_self).1
      · exact h.1 _ hb
lemma insertIdx_idxOf (L:List V) (i:ℕ) (v:V) (hn:v∉L) (hi:i≤L.length) :
    (L.insertIdx i v).idxOf v=i := by
  induction i generalizing L with
  | zero=>simp [List.insertIdx]
  | succ i ih=>
    cases L with
    | nil=>simp at hi
    | cons a L=>
      have ha:a≠v:=fun he=>hn (he ▸ List.mem_cons_self)
      have hl:v∉L:=fun hm=>hn (List.mem_cons_of_mem _ hm)
      have hii:i≤L.length:=by simpa using hi
      simpa [List.insertIdx_succ_cons,List.idxOf_cons,ha,Ne.symm ha] using ih L hl hii
theorem isolated_chain_count {L:List V} {S:Finset V} (hL:L∈extensions S)
    (htot:∀ a∈S,∀ b∈S,a≤b∨b≤a) (y:V) (hy:y∉S)
    (hyc:∀ a∈S,incomp y a) :
    extensionCount (insert y S)=S.card+1 := by
  classical
  let f:ℕ→List V:=fun j=>L.insertIdx j y
  have hlen:=extension_len hL
  have hyn:y∉L:=fun h=>hy ((ext_mem hL).mp h)
  have hmem:∀ j∈range (S.card+1),f j∈extensions (insert y S):=by
    intro j hj
    have hle:j≤L.length:=by rw [hlen]; exact Nat.le_of_lt_succ (mem_range.mp hj)
    have hp := List.perm_insertIdx y L hle
    refine (mem_extensions _ _).mpr ⟨hp.nodup_iff.mpr (List.nodup_cons.mpr ⟨hyn,ext_nodup hL⟩),?_,?_⟩
    · rw [List.toFinset_eq_of_perm _ _ hp,List.toFinset_cons,(mem_extensions _ _).mp hL |>.2.1]
    · exact insert_idx_incomp L y j (ext_pairwise hL) (fun a ha=>hyc _ ((ext_mem hL).mp ha))
  have hinj:Set.InjOn f (↑(range (S.card+1)):Set ℕ):=by
    intro i hi j hj he
    have hi':i≤L.length:=by rw [hlen]; exact Nat.le_of_lt_succ (mem_range.mp hi)
    have hj':j≤L.length:=by rw [hlen]; exact Nat.le_of_lt_succ (mem_range.mp hj)
    exact (insertIdx_idxOf L i y hyn hi').symm.trans ((congrArg (fun q:List V=>q.idxOf y) he).trans (insertIdx_idxOf L j y hyn hj'))
  have hsurj:Set.SurjOn f (↑(range (S.card+1)):Set ℕ) (↑(extensions (insert y S)):Set (List V)):=by
    intro q hq
    have hq':q∈extensions (insert y S):=hq
    have hyr:y∈q:=(ext_mem hq').mpr (mem_insert_self _ _)
    have hqe:q.erase y∈extensions S:=by simpa [hy] using ext_erase hq' y
    have hEq:=chain_unique hL hqe htot
    refine ⟨q.idxOf y,?_,?_⟩
    · have hqLen:=extension_len hq'
      rw [card_insert_of_notMem hy] at hqLen
      exact mem_range.mpr (hqLen ▸ List.idxOf_lt_length_of_mem hyr)
    · simpa [f,hEq] using restore_original hyr
  have h1:=Finset.card_le_card_of_injOn f hmem hinj
  have h2:=Finset.card_le_card_of_surjOn f hsurj
  simp only [card_range] at h1 h2
  exact le_antisymm h2 h1
end
-- Chain with one completely isolated point.
abbrev W (c:ℕ) := Sum (Fin c) Unit
def wle (c:ℕ) : W c→W c→Prop
  | Sum.inl i, Sum.inl j => i≤j
  | Sum.inr _, Sum.inr _ => True
  | _, _ => False
instance wDecRel (c:ℕ) : DecidableRel (wle c) := fun a b=>by
  cases a <;> cases b <;> unfold wle <;> infer_instance
instance (priority := 2000) wLE (c:ℕ) : LE (W c) := ⟨wle c⟩
instance (priority := 2000) wOrder (c:ℕ) : PartialOrder (W c) where
  le:=wle c
  lt:=fun a b=>wle c a b ∧ ¬wle c b a
  lt_iff_le_not_ge:=by intro a b; rfl
  le_refl:=by intro a;cases a <;> simp [wle]
  le_trans:=by intro a b d hab hbd;cases a <;> cases b <;> cases d <;> simp_all [wle]; exact le_trans hab hbd
  le_antisymm:=by intro a b hab hba;cases a <;> cases b <;> simp_all [wle]; exact le_antisymm hab hba
instance (priority := 2000) wDecLE (c:ℕ) : DecidableRel (fun a b:W c=>a≤b) := wDecRel c
def chainList (c:ℕ) : List (W c) := List.ofFn Sum.inl
def iso (c:ℕ) : W c:=Sum.inr ()
lemma chainList_nodup (c:ℕ) : (chainList c).Nodup := by
  exact List.nodup_ofFn.mpr (fun _ _ h=>Sum.inl.inj h)
lemma chainList_inl (c:ℕ) {a:W c} (ha:a∈chainList c) : ∃ i:Fin c,a=Sum.inl i := by
  obtain ⟨i,hi⟩ : ∃ i:Fin c,Sum.inl i=a := by simpa [chainList,List.mem_ofFn] using ha
  exact ⟨i,hi.symm⟩
lemma chainList_pairwise (c:ℕ) : (chainList c).Pairwise (fun a b=>¬b≤a) := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hij
  simp only [chainList,List.getElem_ofFn]
  change ¬(j:ℕ)≤i
  omega
lemma chainList_length (c:ℕ) : (chainList c).length=c := List.length_ofFn
lemma chainList_mem {c:ℕ} (i:Fin c) : Sum.inl i∈chainList c := by
  simp [chainList,List.mem_ofFn]
lemma chainList_ext (c:ℕ) : chainList c∈extensions (chainList c).toFinset :=
  (mem_extensions _ _).mpr ⟨chainList_nodup c,rfl,chainList_pairwise c⟩
lemma chainList_tot (c:ℕ) : ∀ a∈(chainList c).toFinset,∀ b∈(chainList c).toFinset,a≤b∨b≤a := by
  intro a ha b hb
  obtain ⟨i,rfl⟩:=chainList_inl c (List.mem_toFinset.mp ha)
  obtain ⟨j,rfl⟩:=chainList_inl c (List.mem_toFinset.mp hb)
  exact le_total i j
lemma iso_notMem (c:ℕ) : iso c∉(chainList c).toFinset := by
  intro h
  obtain ⟨i,hi⟩:=chainList_inl c (List.mem_toFinset.mp h)
  cases hi
lemma iso_incomp (c:ℕ) : ∀ a∈(chainList c).toFinset,incomp (iso c) a := by
  intro a ha
  obtain ⟨i,rfl⟩:=chainList_inl c (List.mem_toFinset.mp ha)
  exact ⟨fun h=>h,fun h=>h⟩
lemma chainList_card (c:ℕ) : (chainList c).toFinset.card=c := by
  rw [List.toFinset_card_of_nodup (chainList_nodup c),chainList_length]
lemma full_eq (c:ℕ) : insert (iso c) (chainList c).toFinset=univ := by
  ext a
  cases a with
  | inl i=> simp [chainList_mem i]
  | inr j=> cases j; simp [iso]
theorem sharp_witness (c:ℕ) (hc:0<c) :
    ∃ v:W c, Fintype.card (W c)=c+1 ∧ extensionCount (univ:Finset (W c))=c+1 ∧
      extensionCount ((univ:Finset (W c)).erase v)=c := by
  classical
  let v:W c:=Sum.inl ⟨0,hc⟩
  let T:Finset (W c):=(chainList c).toFinset
  have hv:v∈T:=List.mem_toFinset.mpr (chainList_mem ⟨0,hc⟩)
  have h1:=isolated_chain_count (chainList_ext c) (chainList_tot c) (iso c) (iso_notMem c) (iso_incomp c)
  rw [chainList_card,full_eq] at h1
  have h2:=isolated_chain_count (ext_erase (chainList_ext c) v)
    (fun a ha b hb=>chainList_tot c a (mem_erase.mp ha).2 b (mem_erase.mp hb).2)
    (iso c) (fun h=>iso_notMem c (mem_erase.mp h).2)
    (fun a ha=>iso_incomp c a (mem_erase.mp ha).2)
  have hcard:T.card=c:=chainList_card c
  have hcard':(T.erase v).card=c-1:=by rw [card_erase_of_mem hv,hcard]
  have he:insert (iso c) (T.erase v)=(univ:Finset (W c)).erase v:=by
    rw [←full_eq c]
    ext a
    by_cases h:a=v <;> simp [h,T,iso,v]
  change extensionCount (insert (iso c) (T.erase v))=(T.erase v).card+1 at h2
  rw [he,hcard'] at h2
  exact ⟨v,by simp [W],h1,by omega⟩
#print axioms sharp_witness
end LER
