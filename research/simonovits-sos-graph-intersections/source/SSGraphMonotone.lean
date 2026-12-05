module
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Order.OrderDual

@[expose] public section

namespace SSGraphIntersections
open Finset
open scoped Classical

/-- A finite increasing subsequence ending at the specified index.
Equal values are allowed; indices themselves are distinct. -/
def ESChain {n : ℕ} {B : Type*} [LE B] (g : Fin n→B) (i : Fin n)
    (C : Finset (Fin n)) : Prop :=
  i∈C ∧ (∀ j∈C,j≤i) ∧
    ∀ a∈C,∀ b∈C,a≤b→g a≤g b

theorem es_singleton {n : ℕ} {B : Type*} [Preorder B] (g : Fin n→B) (i : Fin n) :
    ESChain g i {i} := by
  refine ⟨mem_singleton_self _,?_,?_⟩
  · intro j hj
    have he : j=i := mem_singleton.mp hj
    subst j
    exact le_rfl
  · intro a ha b hb _
    have he : a=i := mem_singleton.mp ha
    have he' : b=i := mem_singleton.mp hb
    subst a
    subst b
    exact le_rfl

/-- A longest chain exists using finite powersets, without a recursion
or a choice of distinct second-coordinate ranks. -/
theorem es_best_chain {n : ℕ} {B : Type*} [Preorder B] (g : Fin n→B) (i : Fin n) :
    ∃ C : Finset (Fin n), ESChain g i C ∧ ∀ D : Finset (Fin n), ESChain g i D→D.card≤C.card := by
  classical
  let A := (Finset.univ.powerset : Finset (Finset (Fin n))).filter (ESChain g i)
  have ha : A.Nonempty :=
    ⟨{i},mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),es_singleton g i⟩⟩
  obtain ⟨C,hC,hmax⟩:=A.exists_max_image Finset.card ha
  refine ⟨C,(mem_filter.mp hC).2,?_⟩
  intro D hD
  exact hmax D (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),hD⟩)

theorem es_insert_chain {n : ℕ} {B : Type*} [Preorder B] {g : Fin n→B}
    {i j : Fin n} {C : Finset (Fin n)} (hC : ESChain g i C) (hij : i<j)
    (hgj : g i≤g j) : ESChain g j (insert j C) := by
  refine ⟨mem_insert_self _ _,?_,?_⟩
  · intro a ha
    rcases mem_insert.mp ha with rfl|ha
    · exact le_rfl
    · exact (hC.2.1 a ha).trans hij.le
  · intro a ha b hb hab
    rcases mem_insert.mp hb with hbj|hbC
    · rcases mem_insert.mp ha with haj|haC
      · rw [haj,hbj]
      · rw [hbj]
        exact (hC.2.2 a haC i hC.1 (hC.2.1 a haC)).trans hgj
    · rcases mem_insert.mp ha with haj|haC
      · rw [haj] at hab
        exact False.elim (not_lt_of_ge (hab.trans (hC.2.1 b hbC)) hij)
      · exact hC.2.2 a haC b hbC hab

theorem es_chain_new_card {n : ℕ} {B : Type*} [Preorder B] {g : Fin n→B}
    {i j : Fin n} {C : Finset (Fin n)} (hC : ESChain g i C) (hij : i<j) :
    (insert j C).card=C.card+1 := by
  apply card_insert_of_notMem
  intro hj
  exact not_lt_of_ge (hC.2.1 j hj) hij

/-- Finite Erdős–Szekeres, with weak monotonicity and repeated values.
There is a monotone or antitone indexed subsequence of squared length
at least the original length. -/
theorem es_fin {n : ℕ} {B : Type*} [LinearOrder B] (g : Fin n→B) :
    ∃ t : ℕ,n≤t*t ∧ ∃ h : Fin t→Fin n,StrictMono h ∧
      (Monotone (g∘h) ∨ Antitone (g∘h)) := by
  classical
  by_cases hn : n=0
  · subst n
    exact ⟨0,by simp,fun i=>Fin.elim0 i,
      fun i _ _=>Fin.elim0 i,Or.inl (fun i _ _=>Fin.elim0 i)⟩
  let gd : Fin n→Bᵒᵈ := fun i=>OrderDual.toDual (g i)
  choose U hU hUmax using es_best_chain g
  choose D hD hDmax using es_best_chain gd
  have hne : (univ : Finset (Fin n)).Nonempty := ⟨⟨0,by omega⟩,mem_univ _⟩
  obtain ⟨iu,_,hUm⟩:=(univ : Finset (Fin n)).exists_max_image (fun i=>(U i).card) hne
  obtain ⟨id,_,hDm⟩:=(univ : Finset (Fin n)).exists_max_image (fun i=>(D i).card) hne
  let t:=max (U iu).card (D id).card
  have hUl (i : Fin n) : (U i).card≤t := (hUm i (mem_univ _)).trans (le_max_left _ _)
  have hDl (i : Fin n) : (D i).card≤t := (hDm i (mem_univ _)).trans (le_max_right _ _)
  have hUp (i : Fin n) : 0<(U i).card := card_pos.mpr ⟨i,(hU i).1⟩
  have hDp (i : Fin n) : 0<(D i).card := card_pos.mpr ⟨i,(hD i).1⟩
  have hinc {i j : Fin n} (hij : i<j) (hg : g i≤g j) : (U i).card<(U j).card := by
    have hh := hUmax j (insert j (U i)) (es_insert_chain (hU i) hij hg)
    rw [es_chain_new_card (hU i) hij] at hh
    omega
  have hdec {i j : Fin n} (hij : i<j) (hg : g j≤g i) : (D i).card<(D j).card := by
    have hgd : gd i≤gd j := hg
    have hh := hDmax j (insert j (D i)) (es_insert_chain (hD i) hij hgd)
    rw [es_chain_new_card (hD i) hij] at hh
    omega
  let tag : Fin n→Fin t×Fin t := fun i=>
    (⟨(U i).card-1,by have:=hUl i;have:=hUp i;omega⟩,
     ⟨(D i).card-1,by have:=hDl i;have:=hDp i;omega⟩)
  have htag_ne (i j : Fin n) (hij : i<j) : tag i≠tag j := by
    intro he
    have h1 : (U i).card-1=(U j).card-1 := congrArg (fun p : Fin t×Fin t=>p.1.val) he
    have h2 : (D i).card-1=(D j).card-1 := congrArg (fun p : Fin t×Fin t=>p.2.val) he
    rcases le_total (g i) (g j) with hg|hg
    · have hh:=hinc hij hg
      have hpi:=hUp i
      have hpj:=hUp j
      omega
    · have hh:=hdec hij hg
      have hpi:=hDp i
      have hpj:=hDp j
      omega
  have htag : Function.Injective tag := by
    intro i j he
    rcases lt_trichotomy i j with hij|hij|hij
    · exact False.elim (htag_ne i j hij he)
    · exact hij
    · exact False.elim (htag_ne j i hij he.symm)
  have hsize : n≤t*t := by
    simpa only [Fintype.card_fin,Fintype.card_prod] using Fintype.card_le_of_injective tag htag
  refine ⟨t,hsize,?_⟩
  rcases le_total (D id).card (U iu).card with hdu|hud
  · have ht : (U iu).card=t := (max_eq_left hdu).symm
    let e:= (U iu).orderEmbOfFin ht
    refine ⟨e,e.strictMono,Or.inl ?_⟩
    intro a b hab
    exact (hU iu).2.2 (e a) ((U iu).orderEmbOfFin_mem ht a)
      (e b) ((U iu).orderEmbOfFin_mem ht b) (e.monotone hab)
  · have ht : (D id).card=t := (max_eq_right hud).symm
    let e:= (D id).orderEmbOfFin ht
    refine ⟨e,e.strictMono,Or.inr ?_⟩
    intro a b hab
    exact (hD id).2.2 (e a) ((D id).orderEmbOfFin_mem ht a)
      (e b) ((D id).orderEmbOfFin_mem ht b) (e.monotone hab)

/-- Simultaneous monotone first-coordinate and monotone/antitone
second-coordinate ordering on a large subfamily of any finite type.
Ties in either coordinate are harmless. -/
theorem two_orders_subsequence {ι A B : Type*} [Fintype ι] [LinearOrder A] [LinearOrder B]
    (f : ι→A) (g : ι→B) :
    ∃ t : ℕ,Fintype.card ι≤t*t ∧ ∃ h : Fin t→ι,Function.Injective h ∧
      Monotone (f∘h) ∧ (Monotone (g∘h) ∨ Antitone (g∘h)) := by
  classical
  let e0 := Fintype.equivFin ι
  let key : ι→A ×ₗ Fin (Fintype.card ι) := fun i=>toLex (f i,e0 i)
  have hk : Function.Injective key := by
    intro i j he
    apply e0.injective
    exact congrArg (fun p : A ×ₗ Fin (Fintype.card ι)=>(ofLex p).2) he
  let _ : LinearOrder ι := LinearOrder.lift' key hk
  let e := Fintype.orderIsoFinOfCardEq ι (rfl : Fintype.card ι=Fintype.card ι)
  have hf : Monotone (f∘e) := by
    intro i j hij
    have hh := e.monotone hij
    change key (e i)≤key (e j) at hh
    exact Prod.Lex.monotone_fst _ _ hh
  obtain ⟨t,ht,h,hmono,hg⟩:=es_fin (g∘e)
  exact ⟨t,ht,e∘h,e.injective.comp hmono.injective,hf.comp hmono.monotone,hg⟩

end SSGraphIntersections

#print axioms SSGraphIntersections.two_orders_subsequence
