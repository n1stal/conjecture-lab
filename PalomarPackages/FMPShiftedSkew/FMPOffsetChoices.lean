module
public import FMPMixedSources
public import FMPOrdered
public import Mathlib.Data.List.Sublists
public import Mathlib.Data.List.OfFn
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
@[expose] public section
namespace FMPExterior

theorem choose_eq_sublistsLen {V:Type*} (xs:List V) (q:ℕ) :
    chooseColumns xs q=List.sublistsLen q xs := by
  induction xs generalizing q with
  | nil =>
    cases q with
    | zero => rw [choose_zero,List.sublistsLen_zero]
    | succ q => rw [choose_nil,List.sublistsLen_succ_nil]
  | cons x xs ih =>
    cases q with
    | zero => rw [choose_zero,List.sublistsLen_zero]
    | succ q => rw [choose_cons,List.sublistsLen_succ_cons,ih,ih]

theorem choose_mem_iff {V:Type*} {xs w:List V} {q:ℕ} :
    w∈chooseColumns xs q ↔ List.Sublist w xs ∧ w.length=q := by
  rw [choose_eq_sublistsLen,List.mem_sublistsLen]

theorem choose_nodup {V:Type*} {xs:List V} (hn:xs.Nodup) (q:ℕ) :
    (chooseColumns xs q).Nodup := by
  rw [choose_eq_sublistsLen]
  exact List.nodup_sublistsLen q hn

theorem choose_map {U V:Type*} (f:U→V) (xs:List U) (q:ℕ) :
    chooseColumns (xs.map f) q=(chooseColumns xs q).map (List.map f) := by
  induction xs generalizing q with
  | nil =>
    cases q with
    | zero => simp [choose_zero]
    | succ q => simp [choose_nil]
  | cons x xs ih =>
    cases q with
    | zero => simp [choose_zero]
    | succ q =>
      rw [List.map_cons,choose_cons,choose_cons,List.map_append,ih (q+1),ih q,List.map_map,List.map_map]
      rfl

end FMPExterior
namespace FMPShifted
open FMPExterior Finset
open scoped BigOperators
noncomputable section

theorem desc_sublist_of_subset {xs ys:List ℕ} (hx:xs.Pairwise (·>·))
    (hy:ys.Pairwise (·>·)) (hsub:∀ v∈xs,v∈ys) : List.Sublist xs ys := by
  induction ys generalizing xs with
  | nil =>
    cases xs with
    | nil => exact List.Sublist.slnil
    | cons x xs =>
      have h:=hsub x (by simp)
      simp at h
  | cons y ys ih =>
    cases xs with
    | nil => exact List.nil_sublist _
    | cons x xs =>
      have hxt:= (List.pairwise_cons.mp hx).2
      have hyt:= (List.pairwise_cons.mp hy).2
      by_cases he:x=y
      · subst y
        apply List.Sublist.cons_cons
        apply ih hxt hyt
        intro v hv
        have hm:=hsub v (List.mem_cons_of_mem x hv)
        rcases List.mem_cons.mp hm with he|he
        · have hh: x>v:=(List.pairwise_cons.mp hx).1 v hv
          omega
        · exact he
      · apply List.Sublist.cons
        apply ih hx hyt
        intro v hv
        have hm:=hsub v hv
        rcases List.mem_cons.mp hm with h|h
        · subst v
          rcases List.mem_cons.mp hv with hh|hh
          · exact (he hh.symm).elim
          · have hxy:x>y:=(List.pairwise_cons.mp hx).1 y hh
            have hxm:=hsub x (by simp)
            have hxm':x∈ys:=(List.mem_cons.mp hxm).resolve_left he
            have hyx:y>x:=(List.pairwise_cons.mp hy).1 x hxm'
            omega
        · exact h

def freeOffsets (S:Shape) (t:ℕ) : List ℕ :=
  (List.range (t+(S.n-S.r)-1)).reverse

def ChoiceOffsets (S:Shape) (t:ℕ) :=
  {w:List ℕ // w∈chooseColumns (freeOffsets S t) (S.n-S.r)}

theorem freeOffsets_desc (S:Shape) (t:ℕ) : (freeOffsets S t).Pairwise (·>·) := by
  unfold freeOffsets
  rw [List.pairwise_reverse]
  exact List.pairwise_lt_range

theorem freeOffsets_nodup (S:Shape) (t:ℕ) : (freeOffsets S t).Nodup :=
  (freeOffsets_desc S t).imp (fun h=>ne_of_gt h)

theorem choice_desc {S:Shape} {t:ℕ} (w:ChoiceOffsets S t) :
    w.val.Pairwise (·>·) :=
  (freeOffsets_desc S t).sublist (choose_mem_iff.mp w.property).1

theorem choice_len {S:Shape} {t:ℕ} (w:ChoiceOffsets S t) :
    w.val.length=S.n-S.r := (choose_mem_iff.mp w.property).2

theorem choice_bound {S:Shape} {t:ℕ} (w:ChoiceOffsets S t) {x:ℕ} (hx:x∈w.val) :
    x<t+(S.n-S.r)-1 := by
  have h : x∈freeOffsets S t := (choose_mem_iff.mp w.property).1.subset hx
  simpa [freeOffsets] using h

theorem desc_gap (w:List ℕ) (hd:w.Pairwise (·>·)) (i j:ℕ) (hij:i≤j) (hj:j<w.length) :
    w[j]!+(j-i)≤w[i]! := by
  induction j with
  | zero =>
    have hi:i=0:=by omega
    subst i
    simp
  | succ j ih =>
    by_cases he:i=j+1
    · subst i; simp
    · have hij':i≤j:=by omega
      have hj':j<w.length:=by omega
      have hg:=ih hij' hj'
      have hlt:w[j]!>w[j+1]!:=by
        rw [getElem!_pos w j hj',getElem!_pos w (j+1) hj]
        exact hd.rel_getElem_of_lt hj' hj (by omega)
      omega

theorem choice_offset_bounds {S:Shape} {t:ℕ} (w:ChoiceOffsets S t) (ht:0<t)
    {k:ℕ} (hk:k<S.n-S.r) :
    S.n-S.r-1-k≤w.val[k]! ∧ w.val[k]!+k≤t+(S.n-S.r)-2 := by
  have hl:=choice_len w
  have hp:=choice_desc w
  have hi:k<w.val.length:=by omega
  have hlast:w.val.length-1<w.val.length:=by omega
  have h0:0<w.val.length:=by omega
  have hmem:w.val[0]!∈w.val:=by rw [getElem!_pos w.val 0 h0]; exact List.getElem_mem _
  have hup:=choice_bound w hmem
  have hg1:=desc_gap w.val hp k (w.val.length-1) (by omega) hlast
  have hg2:=desc_gap w.val hp 0 k (by omega) hi
  omega

def freeIndex (S:Shape) (j:Fin (S.n-S.r)) : Fin S.n :=
  ⟨S.r+j.val,by have h:=S.hr;have hj:=j.isLt;omega⟩

def offsetAt (S:Shape) (t:ℕ) (h:MixedSources S t) (j:Fin (S.n-S.r)) : ℕ :=
  t+S.n-2-h.val (freeIndex S j)

def offsetList (S:Shape) (t:ℕ) (h:MixedSources S t) : List ℕ :=
  List.ofFn (offsetAt S t h)

theorem offsetList_get (S:Shape) (t:ℕ) (h:MixedSources S t) (j:Fin (S.n-S.r)) :
    (offsetList S t h)[j.val]! = offsetAt S t h j := by
  unfold offsetList
  rw [getElem!_pos (List.ofFn (offsetAt S t h)) j.val (by simp [j.isLt])]
  rw [List.getElem_ofFn]

theorem offsetList_mem (S:Shape) (t:ℕ) (ht:0<t) (h:MixedSources S t) :
    offsetList S t h∈chooseColumns (freeOffsets S t) (S.n-S.r) := by
  rw [choose_mem_iff]
  refine ⟨?_,by simp [offsetList]⟩
  refine desc_sublist_of_subset ?_ (freeOffsets_desc S t) ?_
  · rw [offsetList,List.pairwise_ofFn]
    intro i j hij
    have hlt : h.val (freeIndex S i)<h.val (freeIndex S j) := h.property.1 (by change S.r+i.val<S.r+j.val;omega)
    have hb: h.val (freeIndex S j)≤t+S.n-2 := by
      have hh:=(h.property.2.1 (freeIndex S j)).2
      have hj:=(freeIndex S j).isLt
      omega
    unfold offsetAt
    omega
  · intro v hv
    obtain ⟨j,rfl⟩:=List.mem_ofFn.mp hv
    have hmin: S.r≤h.val (freeIndex S j):=by
      have hh:=(h.property.2.1 (freeIndex S j)).1
      change S.r+j.val≤_ at hh
      omega
    have hj:=j.isLt
    unfold offsetAt freeOffsets
    simp only [List.mem_reverse,List.mem_range]
    have hR:=S.hr
    omega

def heightsFrom (S:Shape) (t:ℕ) (w:ChoiceOffsets S t) (i:Fin S.n) : ℕ :=
  if i.val<S.r then i.val else t+S.n-2-w.val[i.val-S.r]!

theorem heightsFrom_bounds (S:Shape) (t:ℕ) (ht:0<t) (w:ChoiceOffsets S t) (i:Fin S.n) :
    i.val≤heightsFrom S t w i ∧ heightsFrom S t w i≤t-1+i.val := by
  unfold heightsFrom
  by_cases hi:i.val<S.r
  · rw [ite_eq_left hi]
    omega
  · rw [ite_eq_right hi]
    have hk:i.val-S.r<S.n-S.r:=by have h:=i.isLt;omega
    have hbounds:=choice_offset_bounds w ht hk
    have hR:=S.hr
    omega

theorem heightsFrom_strict (S:Shape) (t:ℕ) (ht:0<t) (w:ChoiceOffsets S t) :
    StrictMono (heightsFrom S t w) := by
  intro i j hij
  have hlt:i.val<j.val:=hij
  by_cases hi:i.val<S.r
  · rw [heightsFrom,ite_eq_left hi]
    exact hlt.trans_le (heightsFrom_bounds S t ht w j).1
  · have hj:¬j.val<S.r:=by omega
    rw [heightsFrom,ite_eq_right hi,heightsFrom,ite_eq_right hj]
    have hi':i.val-S.r<w.val.length:=by rw [choice_len w]; have h:=i.isLt;omega
    have hj':j.val-S.r<w.val.length:=by rw [choice_len w]; have h:=j.isLt;omega
    have hd:=choice_desc w
    have hg:w.val[i.val-S.r]!>w.val[j.val-S.r]!:=
      by rw [getElem!_pos w.val _ hi',getElem!_pos w.val _ hj']; exact hd.rel_getElem_of_lt hi' hj' (by omega)
    have hb:=choice_offset_bounds w ht (by rw [←choice_len w]; exact hi')
    have hR:=S.hr
    omega

def choiceToSource (S:Shape) (t:ℕ) (ht:0<t) (w:ChoiceOffsets S t) : MixedSources S t :=
  ⟨heightsFrom S t w,heightsFrom_strict S t ht w,heightsFrom_bounds S t ht w,
    fun i hi=>by simp [heightsFrom,hi]⟩

def sourceChoicesEquiv (S:Shape) (t:ℕ) (ht:0<t) : MixedSources S t≃ChoiceOffsets S t where
  toFun h:=⟨offsetList S t h,offsetList_mem S t ht h⟩
  invFun:=choiceToSource S t ht
  left_inv h:=by
    apply Subtype.ext
    funext i
    change heightsFrom S t ⟨offsetList S t h,_⟩ i=h.val i
    unfold heightsFrom
    by_cases hi:i.val<S.r
    · rw [ite_eq_left hi,h.property.2.2 i hi]
    · rw [ite_eq_right hi]
      have hi':i.val-S.r<S.n-S.r:=by have h:=i.isLt;omega
      let j:Fin (S.n-S.r):=⟨i.val-S.r,hi'⟩
      have he:freeIndex S j=i:=by apply Fin.ext; change S.r+(i.val-S.r)=i.val;omega
      change t+S.n-2-(offsetList S t h)[j.val]! = h.val i
      rw [offsetList_get]
      change t+S.n-2-(t+S.n-2-h.val (freeIndex S j))=h.val i
      rw [he]
      have hhi: h.val i≤t-1+i.val:=(h.property.2.1 i).2
      have hlt:=i.isLt
      omega
  right_inv w:=by
    apply Subtype.ext
    change offsetList S t (choiceToSource S t ht w)=w.val
    apply List.ext_getElem
    · rw [offsetList,List.length_ofFn,choice_len]
    intro k hk hk'
    have hq:k<S.n-S.r:=by rw [←choice_len w];exact hk'
    let j:Fin (S.n-S.r):=⟨k,hq⟩
    rw [←getElem!_pos (offsetList S t (choiceToSource S t ht w)) k hk]
    change (offsetList S t (choiceToSource S t ht w))[j.val]! = w.val[k]
    rw [offsetList_get]
    change t+S.n-2-heightsFrom S t w (freeIndex S j)=w.val[k]
    rw [heightsFrom,ite_eq_right (by change ¬S.r+k<S.r;omega)]
    change t+S.n-2-(t+S.n-2-w.val[S.r+k-S.r]!)=w.val[k]
    rw [show S.r+k-S.r=k by omega,getElem!_pos w.val k hk']
    have hb:=choice_offset_bounds w ht hq
    rw [getElem!_pos w.val k hk'] at hb
    have hR:=S.hr
    omega

instance (S:Shape) (t:ℕ) : Fintype (ChoiceOffsets S t) := by
  change Fintype {w:List ℕ // w∈chooseColumns (freeOffsets S t) (S.n-S.r)}
  exact Fintype.ofFinset (p:={w|w∈chooseColumns (freeOffsets S t) (S.n-S.r)})
    (chooseColumns (freeOffsets S t) (S.n-S.r)).toFinset (fun w=>List.mem_toFinset)

theorem sum_source_offsets {A:Type*} [AddCommMonoid A] (S:Shape) (t:ℕ) (ht:0<t)
    (G:List ℕ→A) :
    (∑ h:MixedSources S t,G (offsetList S t h))=
      ((chooseColumns (freeOffsets S t) (S.n-S.r)).map G).sum := by
  calc
    _=∑ w:ChoiceOffsets S t,G w.val :=
      Fintype.sum_equiv (sourceChoicesEquiv S t ht) _ _ (fun _=>rfl)
    _=∑ w∈(chooseColumns (freeOffsets S t) (S.n-S.r)).toFinset,G w := by
      symm
      exact Finset.sum_subtype _ (fun w=>List.mem_toFinset) G
    _=_:=List.sum_toFinset G (choose_nodup (freeOffsets_nodup S t) _)

#print axioms sum_source_offsets
#print axioms sourceChoicesEquiv
end
end FMPShifted
