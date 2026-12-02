module
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
@[expose] public section
namespace FractionalForest

open Finset BigOperators SimpleGraph
noncomputable section

def ForestWeight {V : Type*} (w : V → ℕ) (s : Finset V) : ℝ :=
  ∑ v ∈ s, (w v : ℝ)

def FractionalCover {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (t : Finset V → ℝ) : Prop :=
  (∀ s, 0 ≤ t s) ∧
  (∀ s, t s ≠ 0 → (G.induce (↑s : Set V)).IsAcyclic) ∧
  (∀ v, 1 ≤ ∑ s : Finset V, if v ∈ s then t s else 0)

def coverMass {V : Type*} [Fintype V] (t : Finset V → ℝ) : ℝ :=
  ∑ s, t s

def fractionalVertexArboricity {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : ℝ :=
  sInf {c | ∃ t : Finset V → ℝ, FractionalCover G t ∧ c = coverMass t}

theorem induced_singleton_acyclic {V:Type*} [DecidableEq V] (G:SimpleGraph V) (v:V) :
    (G.induce (↑({v}:Finset V) : Set V)).IsAcyclic := by
  have he : G.induce (↑({v}:Finset V) : Set V) = ⊥ := by
    ext a b
    have ha : a.val=v := by simpa using a.property
    have hb : b.val=v := by simpa using b.property
    have hab : a=b := Subtype.ext (ha.trans hb.symm)
    subst b
    simp
  rw [he]
  exact isAcyclic_bot

def singletonCover {V:Type*} [DecidableEq V] (s:Finset V) : ℝ :=
  if s.card=1 then 1 else 0

theorem singleton_cover_feasible {V:Type*} [Fintype V] [DecidableEq V] (G:SimpleGraph V) :
    FractionalCover G singletonCover := by
  refine ⟨?_,?_,?_⟩
  · intro s
    unfold singletonCover
    split <;> norm_num
  · intro s hs
    have hcard : s.card=1 := by
      by_contra h
      exact hs (ite_eq_right h)
    obtain ⟨v,rfl⟩:=Finset.card_eq_one.mp hcard
    exact induced_singleton_acyclic G v
  · intro v
    have hnonneg : ∀ s : Finset V, 0≤ if v∈s then singletonCover s else 0 := by
      intro s
      unfold singletonCover
      split
      · split <;> norm_num
      · norm_num
    have h := Finset.single_le_sum (fun s (_ : s∈(univ:Finset (Finset V)))=>hnonneg s)
      (Finset.mem_univ ({v}:Finset V))
    simpa [singletonCover] using h

theorem weighted_cover_bound {V:Type*} [Fintype V] [DecidableEq V]
    (G:SimpleGraph V) (w:V→ℕ) (B:ℝ) (t:Finset V→ℝ)
    (hB:∀ s:Finset V, (G.induce (↑s:Set V)).IsAcyclic → ForestWeight w s ≤ B)
    (ht:FractionalCover G t) :
    (∑ v, (w v:ℝ)) ≤ B*coverMass t := by
  classical
  calc
    (∑ v, (w v:ℝ)) ≤ ∑ v, (w v:ℝ)*(∑ s:Finset V, if v∈s then t s else 0) := by
      apply Finset.sum_le_sum
      intro v _
      simpa using mul_le_mul_of_nonneg_left (ht.2.2 v) (Nat.cast_nonneg (w v): (0:ℝ)≤(w v:ℝ))
    _ = ∑ s:Finset V, t s*ForestWeight w s := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro s _
      have hsub : (∑ v, if v∈s then (w v:ℝ) else 0) = ForestWeight w s := by
        rw [← Finset.sum_filter]
        unfold ForestWeight
        congr 1
        ext v
        simp
      rw [← hsub, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      by_cases hv:v∈s <;> simp [hv,mul_comm]
    _ ≤ B*coverMass t := by
      unfold coverMass
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro s _
      by_cases h:t s=0
      · simp [h]
      · simpa [mul_comm] using mul_le_mul_of_nonneg_left (hB s (ht.2.1 s h)) (ht.1 s)

theorem fractional_lower_bound {V:Type*} [Fintype V] [DecidableEq V]
    (G:SimpleGraph V) (w:V→ℕ) (B:ℝ) (hpos:0<B)
    (hB:∀ s:Finset V, (G.induce (↑s:Set V)).IsAcyclic → ForestWeight w s ≤ B) :
    (∑ v, (w v:ℝ))/B ≤ fractionalVertexArboricity G := by
  unfold fractionalVertexArboricity
  apply le_csInf
  · exact ⟨coverMass (singletonCover : Finset V→ℝ), singletonCover,
      singleton_cover_feasible G,rfl⟩
  · rintro c ⟨t,ht,rfl⟩
    apply (div_le_iff₀ hpos).2
    simpa [mul_comm] using weighted_cover_bound G w B t hB ht

#print axioms fractional_lower_bound
end
end FractionalForest
