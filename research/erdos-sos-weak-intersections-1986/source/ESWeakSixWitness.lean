module
public import ESWeakBase
public import Mathlib.Data.Finset.Sum
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section
namespace ErdosSos1986
open Finset
open scoped Classical

private abbrev SixGround (r n:ℕ) := Fin (r-2) ⊕ (Fin 4 ⊕ Fin (n-r-2))

private def sixRow {r n:ℕ} (P:Finset (Fin 4)) (T:Finset (Fin (n-r-2))) :
    Finset (SixGround r n) := (univ:Finset (Fin (r-2))).disjSum (P.disjSum T)

private lemma sixRow_inj {r n:ℕ} :
    Function.Injective (fun p:Finset (Fin 4)×Finset (Fin (n-r-2))=>sixRow (r:=r) (n:=n) p.1 p.2) := by
  intro p q he
  have h:=congrArg Finset.toRight he
  change ((univ:Finset (Fin (r-2))).disjSum (p.1.disjSum p.2)).toRight=
    ((univ:Finset (Fin (r-2))).disjSum (q.1.disjSum q.2)).toRight at h
  simp only [Finset.toRight_disjSum] at h
  have h1:=congrArg Finset.toLeft h
  have h2:=congrArg Finset.toRight h
  simp only [Finset.toLeft_disjSum] at h1
  simp only [Finset.toRight_disjSum] at h2
  exact Prod.ext h1 h2

private def sixPoolRows : Finset (Finset (Fin 4)) :=
  insert univ ((univ:Finset (Fin 4)).powersetCard 3)

private lemma sixPoolRows_card : sixPoolRows.card=5 := by
  have hh : (univ:Finset (Fin 4))∉(univ:Finset (Fin 4)).powersetCard 3 := by
    intro h
    have h':(univ:Finset (Fin 4)).card=3 := (mem_powersetCard.mp h).2
    simp at h'
  unfold sixPoolRows
  rw [card_insert_of_notMem hh,card_powersetCard]
  norm_num

private lemma sixPoolRows_big {P:Finset (Fin 4)} (hP:P∈sixPoolRows) : 3≤P.card := by
  rcases mem_insert.mp hP with he|he
  · rw [he]
    simp
  · rw [(mem_powersetCard.mp he).2]

private lemma sixRow_sub {r n:ℕ} {P Q:Finset (Fin 4)}
    (hPQ:P⊆Q) (T:Finset (Fin (n-r-2))) :
    sixRow (r:=r) (n:=n) P ∅⊆sixRow (r:=r) (n:=n) Q T := by
  intro x hx
  cases x with
  | inl a =>
    unfold sixRow at *
    exact inl_mem_disjSum.mpr (mem_univ a)
  | inr p =>
    cases p with
    | inl a =>
      have ha:a∈P:= (inl_mem_disjSum.mp (inr_mem_disjSum.mp hx))
      exact inr_mem_disjSum.mpr (inl_mem_disjSum.mpr (hPQ ha))
    | inr a =>
      have ha:a∈(∅:Finset (Fin (n-r-2))) := inr_mem_disjSum.mp (inr_mem_disjSum.mp hx)
      exact False.elim (notMem_empty _ ha)

/-- Six r-edges suffice in every rank r≥2: take a fixed (r−2)-core,
then every pair of four distinguished points. All sets containing the
core and at least three of those four points are weakly intersecting. -/
theorem six_edges_witness (r n:ℕ) (hr:2≤r) (hn:r+2≤n) :
    ∃ B F:Finset (Finset (Fin n)),Uniform r B ∧ B.card=6 ∧
      WeakOK B F ∧ 2^(n-r)<F.card := by
  classical
  have hcard:Fintype.card (SixGround r n)=n := by
    simp only [SixGround,Fintype.card_sum,Fintype.card_fin]
    omega
  let e:SixGround r n↪Fin n := (Fintype.equivFinOfCardEq hcard).toEmbedding
  let row (P:Finset (Fin 4)) (T:Finset (Fin (n-r-2))) := (sixRow (r:=r) (n:=n) P T).map e
  let pairs:Finset (Finset (Fin 4)):=(univ:Finset (Fin 4)).powersetCard 2
  let tails:Finset (Finset (Fin (n-r-2))):=(univ:Finset (Fin (n-r-2))).powerset
  let B:=pairs.image (fun P=>row P ∅)
  let F:Finset (Finset (Fin n)):=(sixPoolRows.product tails).image (fun p=>row p.1 p.2)
  have hrow : Function.Injective (fun p:Finset (Fin 4)×Finset (Fin (n-r-2))=>row p.1 p.2) :=
    fun p q he=>sixRow_inj (Finset.map_injective e he)
  have hedge : Function.Injective (fun P:Finset (Fin 4)=>row P ∅) := by
    intro P Q he
    have hh:(P,(∅:Finset (Fin (n-r-2))))=(Q,∅) := hrow he
    exact congrArg Prod.fst hh
  have hB : Uniform r B := by
    intro E hE
    obtain ⟨P,hP,rfl⟩:=mem_image.mp hE
    have hP':P.card=2:=(mem_powersetCard.mp hP).2
    change ((sixRow (r:=r) (n:=n) P ∅).map e).card=r
    rw [card_map]
    unfold sixRow
    simp only [card_disjSum,card_univ,Fintype.card_fin,card_empty,add_zero,hP']
    omega
  have hBc:B.card=6 := by
    change (pairs.image (fun P=>row P ∅)).card=6
    rw [card_image_of_injective _ hedge]
    change ((univ:Finset (Fin 4)).powersetCard 2).card=6
    rw [card_powersetCard]
    decide
  have hFc:F.card=5*2^(n-r-2) := by
    change ((sixPoolRows.product tails).image (fun p=>row p.1 p.2)).card=_
    rw [card_image_of_injective _ hrow]
    calc
      _=sixPoolRows.card*tails.card:=card_product _ _
      _=5*2^(n-r-2):=by simp [tails,sixPoolRows_card]
  have hWeak:WeakOK B F := by
    intro S hS T hT _
    obtain ⟨p,hp,rfl⟩:=mem_image.mp hS
    obtain ⟨q,hq,rfl⟩:=mem_image.mp hT
    have hp3:=sixPoolRows_big (mem_product.mp hp).1
    have hq3:=sixPoolRows_big (mem_product.mp hq).1
    have hu:(p.1∪q.1).card≤4:=by simpa using card_le_univ (p.1∪q.1)
    have hi:=card_union_add_card_inter p.1 q.1
    obtain ⟨E,hE,hEc⟩:=Finset.exists_subset_card_eq (show 2≤(p.1∩q.1).card by omega)
    have hEp:E⊆p.1:=hE.trans inter_subset_left
    have hEq:E⊆q.1:=hE.trans inter_subset_right
    have hmem:E∈pairs:=mem_powersetCard.mpr ⟨subset_univ _,hEc⟩
    refine ⟨row E ∅,mem_image.mpr ⟨E,hmem,rfl⟩,subset_inter ?_ ?_⟩
    · exact map_subset_map.mpr (sixRow_sub hEp p.2)
    · exact map_subset_map.mpr (sixRow_sub hEq q.2)
  refine ⟨B,F,hB,hBc,hWeak,?_⟩
  rw [hFc,show n-r=n-r-2+2 by omega,pow_add]
  have hpow:0<2^(n-r-2) := Nat.pow_pos (by decide)
  norm_num
  omega

end ErdosSos1986
#print axioms ErdosSos1986.six_edges_witness
