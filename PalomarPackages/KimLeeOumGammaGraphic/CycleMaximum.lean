module
public import CycleRotate
@[expose] public section
namespace GammaDelta
open Finset SimpleGraph
open scoped BigOperators
noncomputable section

theorem feasible_empty {n:ℕ} {Γ:Type*} [AddCommGroup Γ] {g:CycleVertex n→Γ}
    (hg:Function.Injective g) : cycleFeasible g ∅ := by
  have hbot : cutGraph (∅:Finset (CycleVertex n))=⊥ := by
    ext x y; simp [cutGraph_adj]
  unfold cycleFeasible
  rw [hbot]
  constructor
  · exact isAcyclic_bot
  · intro v
    classical
    unfold componentSum
    have hfilter : univ.filter ((⊥:SimpleGraph (CycleVertex n)).Reachable v)={v} := by
      ext w; simp [reachable_bot,eq_comm]
    rw [hfilter,sum_singleton]
    exact labels_nonzero hg _

theorem feasible_maximum {n:ℕ} {Γ:Type*} [AddCommGroup Γ] {g:CycleVertex n→Γ}
    (hg:Function.Injective g) (S:Finset (CycleVertex n)) (h:S.card=n+1) :
    cycleFeasible g S := by
  classical
  have hc : Sᶜ.card=2 := by rw [Finset.card_compl, Fintype.card_fin,h]; omega
  obtain ⟨a,b,hab,he⟩:=Finset.card_eq_two.mp hc
  have hS : S=univ \ {a,b} := by
    ext i
    have hi : i∈Sᶜ ↔ i∉S := Finset.mem_compl
    rw [he] at hi
    simp only [mem_sdiff,mem_univ,true_and]
    tauto
  rw [hS]
  exact feasible_twoCut hg hab

theorem infeasible_above_maximum {n:ℕ} {Γ:Type*} [AddCommGroup Γ] (g:CycleVertex n→Γ)
    (S:Finset (CycleVertex n)) (h:n+1<S.card) :
    ¬cycleFeasible g S := by
  classical
  have hu : S.card≤n+3 := by simpa using (card_le_univ S)
  have hc : Sᶜ.card≤1 := by rw [Finset.card_compl,Fintype.card_fin]; omega
  by_cases h0:Sᶜ.card=0
  · have he : Sᶜ=∅ := Finset.card_eq_zero.mp h0
    have hS:S=univ := by simpa using congrArg Compl.compl he
    rw [hS]; exact feasible_univ_false g
  · have h1:Sᶜ.card=1 := by omega
    obtain ⟨a,he⟩:=Finset.card_eq_one.mp h1
    have hS:S=univ\{a} := by
      ext i
      have hi : i∈Sᶜ ↔ i∉S := Finset.mem_compl
      rw [he] at hi
      simp only [mem_sdiff,mem_univ,mem_singleton,true_and] at *
      tauto
    rw [hS]; exact feasible_oneCut_false g _

/-- The edge labels really index distinct undirected edges of the ordinary
cycle graph, not a directed-multigraph surrogate. -/
def edgeIndex {n:ℕ} (i:CycleVertex n) : Sym2 (CycleVertex n) :=
  s(i-1,i)

theorem edgeIndex_injective (n:ℕ) : Function.Injective (edgeIndex (n:=n)) := by
  intro i j h
  rw [edgeIndex,edgeIndex,Sym2.eq_iff] at h
  rcases h with h|h
  · exact h.2
  · have h' : j-1-1=j := by rw [← h.2,h.1]
    have hz : (2:CycleVertex n)=0 := by
      have hh : j-((1:CycleVertex n)+1)=j := by simpa only [sub_sub] using h'
      have hx := congrArg (·+((1:CycleVertex n)+1)) hh
      rw [sub_add_cancel] at hx
      have hy : j+((1:CycleVertex n)+1)=j+0 := hx.symm.trans (add_zero j).symm
      exact add_left_cancel hy
    exact False.elim (by
      have hv:=congrArg Fin.val hz
      change 2%(n+3)=0 at hv
      rw [Nat.mod_eq_of_lt (by omega)] at hv
      omega)

theorem cutGraph_edgeSet {n:ℕ} (S:Finset (CycleVertex n)) :
    (cutGraph S).edgeSet = edgeIndex '' (↑S:Set (CycleVertex n)) := by
  ext e
  refine Sym2.inductionOn e ?_
  intro u v
  simp only [mem_edgeSet,cutGraph_adj,Set.mem_image,mem_coe,edgeIndex,Sym2.eq_iff]
  constructor
  · rintro (⟨hu,rfl⟩|⟨hv,rfl⟩)
    · exact ⟨u,hu,Or.inr ⟨rfl,rfl⟩⟩
    · exact ⟨v,hv,Or.inl ⟨rfl,rfl⟩⟩
  · rintro ⟨i,hi,⟨h1,h2⟩|⟨h1,h2⟩⟩
    · subst v; subst u; exact Or.inr ⟨hi,rfl⟩
    · subst u; subst v; exact Or.inl ⟨hi,rfl⟩

theorem cutGraph_univ_eq_cycle (n:ℕ) :
    cutGraph (univ:Finset (CycleVertex n))=cycleGraph (n+3) := by
  ext u v
  rw [cutGraph_adj]
  change ((u∈univ ∧ v=u-1) ∨ (v∈univ ∧ u=v-1)) ↔ (u-v=1 ∨ v-u=1)
  simp only [mem_univ,true_and]
  have h1 : v=u-1 ↔ u-v=1 := by
    rw [eq_sub_iff_add_eq,sub_eq_iff_eq_add]
    simp [add_comm,eq_comm]
  have h2 : u=v-1 ↔ v-u=1 := by
    rw [eq_sub_iff_add_eq,sub_eq_iff_eq_add]
    simp [add_comm,eq_comm]
  rw [h1,h2]

#print axioms feasible_maximum
#print axioms infeasible_above_maximum
#print axioms cutGraph_edgeSet
end
end GammaDelta
