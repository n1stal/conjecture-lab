import HereditaryDual

/-! The comparator consists of actual input-ground subsets, not a degree or
rank-sequence surrogate. In the list the FIRST entry is most significant.
Source-only until an authorized kernel check. -/
namespace UCSizeStability.Hered
open Finset EcclesDimensionFree EcclesDimensionFree.Elem
open scoped BigOperators
variable {α : Type*} [DecidableEq α]

def orderCode : List α→Finset α→ℕ
  | [],_ => 0
  | i::l,A => orderCode l A + if i∈A then 2^l.length else 0

def orderedColex (l:List α) (m:ℕ) : Family α :=
  l.toFinset.powerset.filter (fun A=>orderCode l A<m)

theorem mem_ordered {l:List α} {m:ℕ} {A:Finset α} :
    A∈orderedColex l m ↔ A⊆l.toFinset ∧ orderCode l A<m := by
  simp [orderedColex]

theorem orderCode_lt (l:List α) (A:Finset α) : orderCode l A<2^l.length := by
  induction l with
  | nil => simp [orderCode]
  | cons i l ih =>
    change orderCode l A+(if i∈A then 2^l.length else 0)<2^(l.length+1)
    rw [pow_succ]
    split <;> omega

theorem orderCode_recover {l:List α} {A B:Finset α}
    (he:orderCode l A=orderCode l B) : ∀ x∈l,x∈A↔x∈B := by
  induction l with
  | nil => simp
  | cons i t ih =>
    have hA:=orderCode_lt t A
    have hB:=orderCode_lt t B
    change orderCode t A+(if i∈A then 2^t.length else 0)=
      orderCode t B+(if i∈B then 2^t.length else 0) at he
    have hh : (i∈A↔i∈B) ∧ orderCode t A=orderCode t B := by
      by_cases ha:i∈A
      · by_cases hb:i∈B
        · rw [ite_eq_left ha,ite_eq_left hb] at he
          exact ⟨⟨fun _=>hb,fun _=>ha⟩,Nat.add_right_cancel he⟩
        · rw [ite_eq_left ha,ite_eq_right hb, Nat.add_zero] at he
          omega
      · by_cases hb:i∈B
        · rw [ite_eq_right ha,ite_eq_left hb, Nat.add_zero] at he
          omega
        · simp only [ite_eq_right ha,ite_eq_right hb,Nat.add_zero] at he
          exact ⟨⟨fun h=>False.elim (ha h),fun h=>False.elim (hb h)⟩,he⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl|ht
    · exact hh.1
    · exact ih hh.2 x ht

theorem orderCode_inj (l:List α) :
    Set.InjOn (orderCode l) (↑l.toFinset.powerset : Set (Finset α)) := by
  intro A hA B hB he
  have ha:=mem_powerset.mp hA
  have hb:=mem_powerset.mp hB
  ext i
  by_cases hi:i∈l
  · exact orderCode_recover he _ hi
  · have hni : i∉l.toFinset := by simpa
    exact ⟨fun h=>False.elim (hni (ha h)),fun h=>False.elim (hni (hb h))⟩

theorem code_range (l:List α) (hn:l.Nodup) :
    l.toFinset.powerset.image (orderCode l)=range (2^l.length) := by
  apply eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨A,_,rfl⟩:=mem_image.mp hx
    exact mem_range.mpr (orderCode_lt l A)
  · rw [card_range,card_image_of_injOn (orderCode_inj l),card_powerset,List.toFinset_card_of_nodup hn]

theorem ordered_codes (l:List α) (m:ℕ) (hn:l.Nodup) (hm:m≤2^l.length) :
    (orderedColex l m).image (orderCode l)=range m := by
  ext x
  constructor
  · intro hx
    obtain ⟨A,ha,rfl⟩:=mem_image.mp hx
    exact mem_range.mpr (mem_ordered.mp ha).2
  · intro hx
    have hh : x∈l.toFinset.powerset.image (orderCode l) := by
      rw [code_range l hn]
      exact mem_range.mpr ((mem_range.mp hx).trans_le hm)
    obtain ⟨A,ha,he⟩:=mem_image.mp hh
    exact mem_image.mpr ⟨A,mem_ordered.mpr ⟨mem_powerset.mp ha,by simpa only [he] using mem_range.mp hx⟩,he⟩

theorem ordered_card (l:List α) (m:ℕ) (hn:l.Nodup) (hm:m≤2^l.length) :
    (orderedColex l m).card=m := by
  have hu : Set.InjOn (orderCode l) (↑(orderedColex l m) : Set (Finset α)) :=
    fun _ ha _ hb he=>orderCode_inj l (mem_powerset.mpr (mem_ordered.mp ha).1)
      (mem_powerset.mpr (mem_ordered.mp hb).1) he
  calc (orderedColex l m).card=((orderedColex l m).image (orderCode l)).card := (card_image_of_injOn hu).symm
       _=m := by rw [ordered_codes l m hn hm,card_range]

theorem ordered_support (l:List α) (m:ℕ) : support (orderedColex l m) l.toFinset :=
  fun _ h=>(mem_ordered.mp h).1

theorem ordered_mono (l:List α) {a b:ℕ} (hab:a≤b) : orderedColex l a⊆orderedColex l b := by
  intro A ha
  obtain ⟨hs,hh⟩:=mem_ordered.mp ha
  exact mem_ordered.mpr ⟨hs,hh.trans_le hab⟩

theorem ordered_prepend (l:List α) {x:α} (hx:x∉l) {a b:ℕ} (hab:a≤b) :
    orderedColex l a⊆orderedColex (x::l) b := by
  intro A ha
  obtain ⟨hs,hh⟩:=mem_ordered.mp ha
  have hxa : x∉A:=fun h=>hx (List.mem_toFinset.mp (hs h))
  refine mem_ordered.mpr ⟨?_,?_⟩
  · simpa only [List.toFinset_cons] using hs.trans (subset_insert x l.toFinset)
  · simpa only [orderCode,ite_eq_right hxa,add_zero] using hh.trans_le hab

private theorem reflect_codes (l:List α) (A B:Finset α)
    (h:∀ i∈l,i∈B ↔ i∉A) : orderCode l A+orderCode l B+1=2^l.length := by
  induction l with
  | nil => simp [orderCode]
  | cons i l ih =>
    have hs:=ih (fun x hx=>h x (List.mem_cons_of_mem _ hx))
    have hi:=h i (List.mem_cons_self)
    change (orderCode l A+(if i∈A then 2^l.length else 0))+
      (orderCode l B+(if i∈B then 2^l.length else 0))+1=2^(l.length+1)
    rw [pow_succ]
    by_cases ha:i∈A
    · have hb:i∉B:=fun hh=>(hi.mp hh) ha
      simp only [ha,hb,ite_true,ite_false]; omega
    · have hb:i∈B:=hi.mpr ha
      simp only [ha,hb,ite_true,ite_false]; omega

theorem dual_ordered (l:List α) (m:ℕ) (hm:m≤2^l.length) :
    dual l.toFinset (orderedColex l m)=orderedColex l (2^l.length-m) := by
  ext A
  rw [mem_dual,mem_ordered]
  have hh:=reflect_codes l A (l.toFinset\A) (by
    intro i hi
    simp only [mem_sdiff,List.mem_toFinset,hi,true_and])
  have hs : l.toFinset\A⊆l.toFinset := sdiff_subset
  simp only [mem_ordered,hs,true_and,not_lt]
  constructor <;> rintro ⟨hA,hC⟩ <;> exact ⟨hA,by omega⟩

theorem bits_orderCode (l:List α) (A:Finset α) (hn:l.Nodup) :
    bits (orderCode l A)=(A∩l.toFinset).card := by
  induction l with
  | nil => simp [orderCode]
  | cons i l ih =>
    have hh:=ih (List.nodup_cons.mp hn).2
    have hni:= (List.nodup_cons.mp hn).1
    have hnot : i∉A∩l.toFinset := fun h=>hni (List.mem_toFinset.mp (mem_inter.mp h).2)
    by_cases h:i∈A
    · have hset : A∩(i::l).toFinset=insert i (A∩l.toFinset) := by
        ext j
        by_cases hj : j=i
        · subst j; simp [h]
        · simp [hj]
      rw [hset,card_insert_of_notMem hnot]
      change bits (orderCode l A+(if i∈A then 2^l.length else 0))=_
      rw [ite_eq_left h,Nat.add_comm,bits_top _ _ (orderCode_lt _ _),hh]
    · have hset : A∩(i::l).toFinset=A∩l.toFinset := by
        ext j
        by_cases hj : j=i
        · subst j; simp [h]
        · simp [hj]
      rw [hset]
      simpa only [orderCode,ite_eq_right h,add_zero] using hh

theorem ordered_weight (l:List α) (m:ℕ) (hn:l.Nodup) (hm:m≤2^l.length) :
    weight (orderedColex l m)=W m := by
  classical
  unfold W weight
  rw [←ordered_codes l m hn hm, sum_image]
  · apply sum_congr rfl
    intro A ha
    rw [bits_orderCode l A hn,inter_eq_left.mpr (mem_ordered.mp ha).1]
  · intro A ha B hb he
    exact orderCode_inj l (mem_powerset.mpr (mem_ordered.mp ha).1)
      (mem_powerset.mpr (mem_ordered.mp hb).1) he

#print axioms ordered_card
#print axioms dual_ordered
#print axioms ordered_weight
end UCSizeStability.Hered
