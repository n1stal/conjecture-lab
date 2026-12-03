import EcclesColexDigits
import Mathlib.Combinatorics.SetFamily.HarrisKleitman
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! Working source. No assumption of being a downset in the exact edge maximum.
Each undirected internal cube edge is indexed once, by its larger endpoint. -/

set_option linter.unusedSimpArgs false

namespace EcclesDimensionFree.Elem
open Finset
open scoped BigOperators
variable {α : Type*} [DecidableEq α]

def rowEdges (D : Family α) (A : Finset α) : ℕ :=
  (A.filter (fun i=>A.erase i∈D)).card

def edges (D : Family α) : ℕ := ∑ A∈D,rowEdges D A

theorem sum_slices {M : Type*} [AddCommMonoid M] (D : Family α) (i : α) (f : Finset α→M) :
    ∑ A∈D,f A = (∑ A∈D.nonMemberSubfamily i,f A) +
      (∑ A∈D.memberSubfamily i, f (insert i A)) := by
  classical
  let T:=D.filter (fun A=>i∈A)
  have hinj : Set.InjOn (fun A : Finset α=>A.erase i) (↑T : Set (Finset α)) := by
    intro A hA B hB h
    simpa [Finset.insert_erase (Finset.mem_filter.mp hA).2,
      Finset.insert_erase (Finset.mem_filter.mp hB).2] using congrArg (insert i) h
  have ht : (∑ A∈D.memberSubfamily i, f (insert i A)) = ∑ A∈T,f A := by
    unfold Finset.memberSubfamily
    rw [Finset.sum_image (fun _ ha _ hb hh=>hinj ha hb hh)]
    apply Finset.sum_congr rfl
    intro A hA
    rw [Finset.insert_erase (Finset.mem_filter.mp hA).2]
  rw [ht,add_comm]
  exact (Finset.sum_filter_add_sum_filter_not D (fun A=>i∈A) f).symm

theorem slices_card (D : Family α) (i : α) :
    (D.nonMemberSubfamily i).card + (D.memberSubfamily i).card = D.card := by
  rw [add_comm]
  exact Finset.card_memberSubfamily_add_card_nonMemberSubfamily _ _

theorem slices_weight (D : Family α) (i : α) :
    weight D=weight (D.nonMemberSubfamily i)+weight (D.memberSubfamily i)+(D.memberSubfamily i).card := by
  unfold weight
  rw [sum_slices D i Finset.card]
  have hc : (∑ A∈D.memberSubfamily i,(insert i A).card)=
      ∑ A∈D.memberSubfamily i,(A.card+1) := by
    apply Finset.sum_congr rfl
    intro A hA
    exact Finset.card_insert_of_notMem (Finset.mem_memberSubfamily.mp hA).2
  rw [hc,Finset.sum_add_distrib]
  simp [add_assoc]

theorem absent_rowEdges (D : Family α) (i : α) (A : Finset α) (hi : i∉A) :
    rowEdges D A = rowEdges (D.nonMemberSubfamily i) A := by
  apply congrArg Finset.card
  ext j
  simp [Finset.mem_nonMemberSubfamily,hi]

theorem present_rowEdges (D : Family α) (i : α) (A : Finset α) (hi : i∉A) :
    rowEdges D (insert i A) = rowEdges (D.memberSubfamily i) A +
      (if A∈D.nonMemberSubfamily i then 1 else 0) := by
  classical
  let V:= A.filter (fun j=>A.erase j∈D.memberSubfamily i)
  have hiv : i∉V := fun h=>hi (Finset.mem_filter.mp h).1
  have hz : ((insert i A).filter (fun j=>(insert i A).erase j∈D)) =
      if A∈D.nonMemberSubfamily i then insert i V else V := by
    ext j
    by_cases hj : j=i
    · subst j
      by_cases h : A∈D <;> simp [h,hi,hiv,Finset.erase_insert hi]
    · have hnot : i∉A.erase j := fun h=>hi (Finset.erase_subset _ _ h)
      have hh := Finset.erase_insert_of_ne (s:=A) (Ne.symm hj)
      by_cases h : A∈D <;> simp [V,h,hi,hj,hnot,hh]
  unfold rowEdges
  rw [hz]
  change (if A∈D.nonMemberSubfamily i then insert i V else V).card =
    V.card + (if A∈D.nonMemberSubfamily i then 1 else 0)
  split <;> simp_all [Finset.card_insert_of_notMem hiv]

theorem slices_edges (D : Family α) (i : α) :
    edges D=edges (D.nonMemberSubfamily i)+edges (D.memberSubfamily i)+
      (D.memberSubfamily i∩D.nonMemberSubfamily i).card := by
  classical
  let L:=D.nonMemberSubfamily i
  let U:=D.memberSubfamily i
  have hl : (∑ A∈L,rowEdges D A)=edges L := by
    apply Finset.sum_congr rfl
    intro A hA
    exact absent_rowEdges D i A (Finset.mem_nonMemberSubfamily.mp hA).2
  have hu : (∑ A∈U,rowEdges D (insert i A)) =
      ∑ A∈U,(rowEdges U A + if A∈L then 1 else 0) := by
    apply Finset.sum_congr rfl
    intro A hA
    exact present_rowEdges D i A (Finset.mem_memberSubfamily.mp hA).2
  have hf : U.filter (fun A=>A∈L)=U∩L := by ext A;simp
  have hcount : (∑A∈U,if A∈L then 1 else 0)=(U∩L).card := by
    rw [←Finset.card_filter,hf]
  unfold edges at ⊢
  rw [sum_slices D i (rowEdges D),hl,hu,Finset.sum_add_distrib,hcount]
  simp only [edges,add_assoc,L,U]

theorem absent_support (D : Family α) {S : Finset α} {i : α}
    (hs : ∀ A∈D,A⊆insert i S) : ∀ A∈D.nonMemberSubfamily i,A⊆S := by
  intro A hA j hj
  obtain ⟨h,hn⟩:=Finset.mem_nonMemberSubfamily.mp hA
  rcases Finset.mem_insert.mp (hs A h hj) with e|hh
  · exact (hn (e ▸ hj)).elim
  · exact hh

theorem present_support (D : Family α) {S : Finset α} {i : α}
    (hs : ∀ A∈D,A⊆insert i S) : ∀ A∈D.memberSubfamily i,A⊆S := by
  intro A hA j hj
  obtain ⟨h,hn⟩:=Finset.mem_memberSubfamily.mp hA
  rcases Finset.mem_insert.mp (hs _ h (Finset.mem_insert_of_mem hj)) with e|hh
  · exact (hn (e ▸ hj)).elim
  · exact hh

theorem cubeEdge_on (S : Finset α) : ∀ D : Family α, (∀A∈D,A⊆S)→edges D≤W D.card := by
  classical
  induction S using Finset.induction_on with
  | empty=>
    intro D hD
    have hz : edges D=0 := by
      apply Finset.sum_eq_zero
      intro A h
      rw [Finset.subset_empty.mp (hD A h)]
      simp [rowEdges]
    omega
  | @insert i S hi ih=>
    intro D hs
    let L:=D.nonMemberSubfamily i; let U:=D.memberSubfamily i
    have hL:=ih L (absent_support D hs)
    have hU:=ih U (present_support D hs)
    have hI : (U∩L).card≤min L.card U.card := le_min
      (Finset.card_le_card Finset.inter_subset_right)
      (Finset.card_le_card Finset.inter_subset_left)
    have hcard:L.card+U.card=D.card := slices_card D i
    have hsum:=colex_super L.card U.card
    rw [hcard] at hsum
    have he:edges D=edges L+edges U+(U∩L).card := slices_edges D i
    omega

theorem colex_edges_le [Fintype α] (B : Family α) :
    (∑ A∈B,(A.filter (fun i=> A.erase i∈B)).card) ≤ colexWeight B.card := by
  rw [←W_eq_colex]
  exact cubeEdge_on Finset.univ B (fun A _=>Finset.subset_univ A)

theorem weight_le_colex_of_lower [Fintype α] {D : Family α} (hD : IsLower D) :
    weight D≤colexWeight D.card := by
  have he:edges D=weight D := by
    apply Finset.sum_congr rfl
    intro A hA
    have hf:A.filter (fun i=>A.erase i∈D)=A := by
      ext j
      simp only [Finset.mem_filter]
      exact ⟨And.left,fun h=>⟨h,hD _ hA _ (Finset.erase_subset _ _)⟩⟩
    exact congrArg Finset.card hf
  rw [←he]
  exact colex_edges_le D

#print axioms colex_edges_le
end EcclesDimensionFree.Elem
