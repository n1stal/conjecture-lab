module
public import FSSFaceWalk
@[expose] public section
namespace FSS1986

open Finset
open scoped Classical

/-- A family with one actual interval-fixed face on each complementary block orbit. -/
def FaceSystem {q : ℕ} {V : Fin q → Type*} [∀i,Fintype (V i)]
    [∀i,DecidableEq (V i)] (head : ∀i,V i) (k : ℕ)
    (F : Finset (Word V)) (L : Input V head → Fin q)
    (c : Input V head → (Fin q → Bool)) : Prop :=
  ∀ x a, a ∈ slice head F x ↔ ∀j∈run (L x) k,a j=c x j

/-- Exact local restrictions on fixed bits and the face label. -/
structure FaceRules {q : ℕ} {Q : Fin q → Type*} (k : ℕ)
    (L : (∀i,Q i) → Fin q) (c : (∀i,Q i) → (Fin q → Bool)) : Prop where
  label : LabelRule k L
  common : ∀ x y i, SameOff x y i → L x≠L y →
    ∀j∈run (L x) k ∩ run (L y) k,c x j=c y j
  same : ∀ x y i, SameOff x y i → L x=L y →
    ∀j∈run (L x) k,j≠i → c x j≠c y j →
      (i=cyc (L x) k ∧ j=L x) ∨
      (cyc i 1=L x ∧ j=cyc (L x) (k-1))

noncomputable def matchedFixed {q : ℕ} {Q : Fin q → Type*} (k : ℕ)
    (L : (∀i,Q i) → Fin q) (c : (∀i,Q i) → (Fin q → Bool))
    (x y : ∀i,Q i) : Finset (Fin q) :=
  (run (L x) k ∩ run (L y) k).filter (fun j=>c x j=c y j)

theorem matched_sub_inter {q : ℕ} {Q : Fin q → Type*} (k : ℕ)
    (L : (∀i,Q i) → Fin q) (c : (∀i,Q i) → (Fin q → Bool))
    (x y : ∀i,Q i) :
    matchedFixed k L c x y ⊆ run (L x) k ∩ run (L y) k :=
  filter_subset _ _

/-- Worst pair of two interval faces: outside changed input indices, the
only guaranteed block agreements are common fixed equal orientations. -/
theorem face_worst_run {q : ℕ} {V : Fin q → Type*} [∀i,Fintype (V i)]
    [∀i,DecidableEq (V i)] (head : ∀i,V i) {k : ℕ}
    {F : Finset (Word V)} (hF : CyclicAgree k F)
    (L : Input V head → Fin q) (c : Input V head → (Fin q → Bool))
    (hf : FaceSystem head k F L c)
    (x y : Input V head) (D : Finset (Fin q))
    (hD : ∀j∉D,x j=y j) :
    ∃s : Fin q,run s k⊆D ∪ matchedFixed k L c x y := by
  classical
  let J := run (L x) k
  let K := run (L y) k
  let a : Fin q→Bool := fun j =>
    if j∈J then c x j else if j∈K then !c y j else false
  let b : Fin q→Bool := fun j => if j∈K then c y j else !a j
  have ha : a∈slice head F x := (hf x a).mpr (by intro j hj; simp [a,J,hj])
  have hb : b∈slice head F y := (hf y b).mpr (by intro j hj; simp [b,K,hj])
  obtain ⟨s,hs⟩ := hF _ ((mem_slice head).mp ha) _ ((mem_slice head).mp hb)
  refine ⟨s,?_⟩
  intro j hj
  by_cases hd : j∈D
  · exact mem_union.mpr (Or.inl hd)
  · have hab : a j=b j := by
      have hh := (blockAgree_assemble head x y a b j).mp (hs j hj)
      exact hh.resolve_left (by simp [hD j hd])
    have hJ : j∈J := by
      by_contra hJ
      by_cases hK : j∈K <;>
        cases he : c y j <;> simp_all [a,b,hJ,hK]
    have hK : j∈K := by
      by_contra hK
      cases he : a j <;> simp_all [b,hK]
    have he : c x j=c y j := by simpa [a,b,hJ,hK] using hab
    exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨mem_inter.mpr ⟨hJ,hK⟩,he⟩))

private theorem at_most_two_starts_only {q k : ℕ} (hk : 2≤k) (hkl : k<q)
    (T : Finset (Fin q)) (hT : T.card=k-1)
    {a b t : Fin q} (hne : a≠b) (ha : T⊆run a k) (hb : T⊆run b k)
    (ht : T⊆run t k) : t=a ∨ t=b := by
  classical
  by_contra! h
  have hs : ({a,b,t}:Finset (Fin q))⊆univ.filter (fun s=>T⊆run s k) := by
    intro j hj
    simp only [mem_insert,mem_singleton] at hj
    rcases hj with rfl|rfl|rfl <;> simp [ha,hb,ht]
  have hcard : ({a,b,t}:Finset (Fin q)).card=3 := by
    simp [hne,h.1,h.2,Ne.symm h.1,Ne.symm h.2]
  have hh := card_le_card hs
  rw [hcard] at hh
  have hbnd := near_run_starts_card_le_two hk hkl T hT
  omega

private theorem local_changed_run {q k : ℕ} {Q : Fin q → Type*}
    (hk : 2≤k) (hkl : k+2≤q) (L : (∀i,Q i)→Fin q)
    (c : (∀i,Q i)→Fin q→Bool) (x y : ∀i,Q i) (i : Fin q)
    (hne : L x≠L y)
    (hW : ∃s,run s k⊆insert i (matchedFixed k L c x y)) :
    (L y=cyc (L x) 1 ∧ (i=L x ∨ i=cyc (L x) k) ∨
      L x=cyc (L y) 1 ∧ (i=L y ∨ i=cyc (L y) k)) ∧
    (∀j∈run (L x) k∩run (L y) k,c x j=c y j) := by
  classical
  let T:= run (L x) k ∩ run (L y) k
  let M:=matchedFixed k L c x y
  obtain ⟨s,hs⟩ := hW
  have hm : M⊆T := matched_sub_inter k L c x y
  have hcSmall := card_le_card hs
  rw [run_card s (by omega : k≤q)] at hcSmall
  change k≤(insert i M).card at hcSmall
  have hM : k-1≤M.card := by
    have hi := card_insert_le (s:=M) (a:=i)
    omega
  have hTlo : k-1≤T.card := hM.trans (card_le_card hm)
  have hadj := run_near hk hkl hne hTlo
  have hT : T.card=k-1 := by
    rcases hadj with hadj|hadj
    · rw [show T=run (L x) k ∩ run (cyc (L x) 1) k by simp [T,hadj],
        run_shift_inter _ (by omega : 0<k) (by omega : k<q),
        run_card _ (by omega : k-1≤q)]
    · rw [show T=run (L y) k ∩ run (cyc (L y) 1) k by simp [T,hadj,inter_comm],
        run_shift_inter _ (by omega : 0<k) (by omega : k<q),
        run_card _ (by omega : k-1≤q)]
  have hMT : M=T := eq_of_subset_of_card_le hm (by omega)
  have hiT : i∉T := by
    intro hi
    rw [hMT,insert_eq_of_mem hi] at hcSmall
    omega
  have hR : run s k=insert i T := by
    apply eq_of_subset_of_card_le
    · simpa [show matchedFixed k L c x y=T from hMT] using hs
    · rw [run_card s (by omega : k≤q),card_insert_of_notMem hiT,hT]
      omega
  have hsT : T⊆run s k := by rw [hR]; exact subset_insert _ _
  have hsChoice := at_most_two_starts_only hk (by omega) T hT hne
    (inter_subset_left : T⊆run (L x) k) (inter_subset_right : T⊆run (L y) k) hsT
  have hCommon : ∀j∈T,c x j=c y j := by
    intro j hj
    have hj' : j∈M := by rwa [hMT]
    exact (mem_filter.mp hj').2
  refine ⟨?_,hCommon⟩
  have hiR : i∈run s k := by rw [hR]; exact mem_insert_self _ _
  rcases hadj with hadj|hadj
  · left
    refine ⟨hadj,?_⟩
    rcases hsChoice with h|h
    · left
      have hiX : i∈run (L x) k := by simpa [h] using hiR
      have hiY : i∉run (L y) k := fun hy=>hiT (mem_inter.mpr ⟨hiX,hy⟩)
      have hiD : i∈run (L x) k \ run (L y) k := mem_sdiff.mpr ⟨hiX,hiY⟩
      rwa [hadj,run_shift_sdiff _ (by omega : 0<k) (by omega : k<q),
        mem_singleton] at hiD
    · right
      have hiY : i∈run (L y) k := by simpa [h] using hiR
      have hiX : i∉run (L x) k := fun hx=>hiT (mem_inter.mpr ⟨hx,hiY⟩)
      have hiD : i∈run (L y) k \ run (L x) k := mem_sdiff.mpr ⟨hiY,hiX⟩
      rwa [hadj,run_shift_sdiff_rev _ (by omega : 0<k) (by omega : k<q),
        mem_singleton] at hiD
  · right
    refine ⟨hadj,?_⟩
    rcases hsChoice with h|h
    · right
      have hiX : i∈run (L x) k := by simpa [h] using hiR
      have hiY : i∉run (L y) k := fun hy=>hiT (mem_inter.mpr ⟨hiX,hy⟩)
      have hiD : i∈run (L x) k \ run (L y) k := mem_sdiff.mpr ⟨hiX,hiY⟩
      rwa [hadj,run_shift_sdiff_rev _ (by omega : 0<k) (by omega : k<q),
        mem_singleton] at hiD
    · left
      have hiY : i∈run (L y) k := by simpa [h] using hiR
      have hiX : i∉run (L x) k := fun hx=>hiT (mem_inter.mpr ⟨hx,hiY⟩)
      have hiD : i∈run (L y) k \ run (L x) k := mem_sdiff.mpr ⟨hiY,hiX⟩
      rwa [hadj,run_shift_sdiff _ (by omega : 0<k) (by omega : k<q),
        mem_singleton] at hiD

private theorem local_same_run {q k : ℕ} {Q : Fin q → Type*}
    (hk : 2≤k) (hkl : k+2≤q) (L : (∀i,Q i)→Fin q)
    (c : (∀i,Q i)→Fin q→Bool) (x y : ∀i,Q i) (i : Fin q)
    (heq : L x=L y)
    (hW : ∃s,run s k⊆insert i (matchedFixed k L c x y))
    {j : Fin q} (hj : j∈run (L x) k) (hji : j≠i)
    (hflip : c x j≠c y j) :
    (i=cyc (L x) k ∧ j=L x) ∨
      (cyc i 1=L x ∧ j=cyc (L x) (k-1)) := by
  classical
  let J := run (L x) k
  let M := matchedFixed k L c x y
  have hM : M⊆J.erase j := by
    intro t ht
    have hh := mem_filter.mp ht
    refine mem_erase.mpr ⟨?_,(mem_inter.mp hh.1).1⟩
    intro he
    exact hflip (by simpa [he] using hh.2)
  obtain ⟨s,hs⟩ := hW
  have hsub : run s k⊆insert i (J.erase j) :=
    hs.trans (insert_subset_insert _ hM)
  have hJcard : J.card=k := run_card _ (by omega)
  have hecard : (J.erase j).card=k-1 := by rw [card_erase_of_mem hj,hJcard]
  have hiJ : i∉J := by
    intro hi
    have hi' : i∈J.erase j := mem_erase.mpr ⟨hji.symm,hi⟩
    rw [insert_eq_of_mem hi'] at hsub
    have := card_le_card hsub
    rw [run_card s (by omega : k≤q),hecard] at this
    omega
  have hiErase : i∉J.erase j := fun hi=>hiJ (mem_erase.mp hi).2
  have hR : run s k=insert i (J.erase j) := by
    apply eq_of_subset_of_card_le hsub
    rw [card_insert_of_notMem hiErase,hecard,run_card _ (by omega : k≤q)]
    omega
  have hiR : i∈run s k := by rw [hR]; exact mem_insert_self _ _
  have hjR : j∉run s k := by simp [hR,hji]
  have hne : L x≠s := by
    intro h
    exact hiJ (by simpa [J,h] using hiR)
  have hInt : J.erase j⊆run (L x) k∩run s k := by
    intro t ht
    exact mem_inter.mpr ⟨(mem_erase.mp ht).2,by rw [hR]; exact mem_insert_of_mem ht⟩
  have hcard := card_le_card hInt
  rw [hecard] at hcard
  have hadj := run_near hk hkl hne hcard
  have hiD : i∈run s k \ run (L x) k := mem_sdiff.mpr ⟨hiR,hiJ⟩
  have hjD : j∈run (L x) k \ run s k := mem_sdiff.mpr ⟨hj,hjR⟩
  rcases hadj with hadj|hadj
  · left
    rw [hadj,run_shift_sdiff_rev _ (by omega : 0<k) (by omega : k<q),
      mem_singleton] at hiD
    rw [hadj,run_shift_sdiff _ (by omega : 0<k) (by omega : k<q),
      mem_singleton] at hjD
    exact ⟨hiD,hjD⟩
  · right
    rw [hadj,run_shift_sdiff _ (by omega : 0<k) (by omega : k<q),
      mem_singleton] at hiD
    rw [hadj,run_shift_sdiff_rev _ (by omega : 0<k) (by omega : k<q),
      mem_singleton] at hjD
    refine ⟨by rw [hiD,hadj],?_⟩
    rw [hadj,cyc_add,show 1+(k-1)=k by omega]
    exact hjD

theorem faces_rules {q : ℕ} {V : Fin q → Type*} [∀i,Fintype (V i)]
    [∀i,DecidableEq (V i)] (head : ∀i,V i) {k : ℕ}
    (hk : 2≤k) (hkl : k+2≤q)
    {F : Finset (Word V)} (hF : CyclicAgree k F)
    (L : Input V head → Fin q) (c : Input V head → (Fin q → Bool))
    (hf : FaceSystem head k F L c) : FaceRules k L c := by
  classical
  have hW : ∀x y i,SameOff x y i →
      ∃s,run s k⊆insert i (matchedFixed k L c x y) := by
    intro x y i hxy
    obtain ⟨s,hs⟩ := face_worst_run head hF L c hf x y {i}
      (fun j hj => hxy j (by simpa using hj))
    exact ⟨s,by simpa only [singleton_union] using hs⟩
  refine ⟨?_,?_,?_⟩
  · intro x y i hxy
    by_cases he : L y=L x
    · exact Or.inl he
    · exact Or.inr (local_changed_run hk hkl L c x y i (Ne.symm he)
        (hW x y i hxy)).1
  · intro x y i hxy hne
    exact (local_changed_run hk hkl L c x y i hne (hW x y i hxy)).2
  · intro x y i hxy he j hj hji hflip
    exact local_same_run hk hkl L c x y i he (hW x y i hxy) hj hji hflip

end FSS1986
