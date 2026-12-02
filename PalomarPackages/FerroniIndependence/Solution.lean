module
public import Numerator
public import MatroidBridge
@[expose] public section
open Finset Polynomial
namespace FerroniIndependence

/-- The integer points of the dilated independence polytope of a full-ground
finite matroid, in its usual rank-inequality description. We express the rank
bound by an independent subset of the given set, since the rank is the maximal
such cardinality. -/
def MatroidLattice {α:Type} [Fintype α] [DecidableEq α] (M : Matroid α) (q:ℕ) :=
    { f : α→ℕ // ∀ S : Finset α, ∃ I⊆S, M.Indep I ∧ (∑ i∈S,f i)≤q*I.card }

noncomputable def matroidLatticeEquiv (a b c q:ℕ) :
    Lattice a b c q ≃ MatroidLattice (rankTwoMatroid a b c) q :=
  (Equiv.refl (Ground a b c→ℕ)).subtypeEquiv (by
    intro f
    change ((∑ i,f i)≤2*q ∧ sumGroundA f≤q ∧ sumGroundB f≤q ∧ sumGroundC f≤q) ↔
      ∀ S : Finset (Ground a b c), ∃ I⊆S,(rankTwoMatroid a b c).Indep I ∧
        (∑ i∈S,f i)≤q*I.card
    rw [lattice_rank_inequalities]
    constructor
    · intro h S
      obtain ⟨I,hIS,hI,hcard⟩ := rankTwoRank_attain S
      exact ⟨I,hIS,(rankTwoMatroid_indep _ _ _ _).2 hI,by rw [hcard]; exact h S⟩
    · intro h S
      obtain ⟨I,hIS,hI,hineq⟩ := h S
      exact hineq.trans (Nat.mul_le_mul_left q (rankTwoRank_upper ((rankTwoMatroid_indep _ _ _ _).1 hI) hIS)))

/-- Ehrhart series numerator for the literal finite matroid independence polytope.
The denominator is (1-t)^(card ground+1). -/
def IsMatroidEhrhartNumerator {α:Type} [Fintype α] [DecidableEq α] (M : Matroid α) (p : ℝ[X]) : Prop :=
  ∀ q:ℕ, (Nat.card (MatroidLattice M q):ℝ) =
    ∑ j ∈ range (p.natDegree+1), p.coeff j*(K (Fintype.card α) q j:ℝ)

theorem actual_matroid_numerator (a b c:ℕ) (h:0<a+b+c) :
    IsMatroidEhrhartNumerator (rankTwoMatroid a b c) (independenceHstar [a,b,c]) := by
  intro q
  have he := Nat.card_congr (matroidLatticeEquiv a b c q)
  rw [← he]
  have hf := independenceHstar_actual a b c h q
  have hc : Fintype.card (Ground a b c)=a+b+c := by simp; omega
  rw [hc]
  exact hf

theorem ehrhart_numerator_unique {α:Type} [Fintype α] [DecidableEq α] (M:Matroid α)
    (hn:0<Fintype.card α) (p r:ℝ[X])
    (hp:IsMatroidEhrhartNumerator M p) (hr:IsMatroidEhrhartNumerator M r) : p=r := by
  have truncate (f:ℝ[X]) (q:ℕ) :
      (∑ j ∈ range (f.natDegree+1), f.coeff j*(K (Fintype.card α) q j:ℝ)) =
      ∑ j ∈ range (q+1), f.coeff j*(K (Fintype.card α) q j:ℝ) := by
    apply sum_range_eq_of_zeros
    intro j hj
    rcases hj with hj|hj
    · rw [coeff_eq_zero_of_natDegree_lt (by omega),zero_mul]
    · rw [K_zero hn (by omega)]; simp
  ext q
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    have he := (hp q).symm.trans (hr q)
    rw [truncate p q,truncate r q,sum_range_succ,sum_range_succ] at he
    have hsum : (∑ j ∈ range q,p.coeff j*(K (Fintype.card α) q j:ℝ)) =
        ∑ j ∈ range q,r.coeff j*(K (Fintype.card α) q j:ℝ) := by
      apply sum_congr rfl
      intro j hj
      rw [ih j (mem_range.mp hj)]
    rw [hsum, show K (Fintype.card α) q q=1 by unfold K; rw [show q+Fintype.card α-q=Fintype.card α by omega]; simp] at he
    simpa using he

theorem nonreal_of_not_split (p : ℝ[X]) (h : ¬p.Splits) :
    ∃ z:ℂ, (p.map Complex.ofRealHom).IsRoot z ∧ z.im ≠ 0 := by
  by_contra! H
  apply h
  apply Polynomial.Splits.of_splits_map Complex.ofRealHom (IsAlgClosed.splits _)
  intro z hz
  have hi := H z (Polynomial.isRoot_of_mem_roots hz)
  refine ⟨z.re,?_⟩
  apply Complex.ext
  · simp
  · simpa using hi.symm

/-- The remaining independence-polytope branch of Ferroni's thesis Conjecture 5.1.2
fails for the loopless rank-two matroid with parallel class sizes (3,561,600).
The earlier base-polytope disproof of Fu is distinct. -/
theorem ferroni_independence_counterexample :
    ∃ p:ℝ[X], IsMatroidEhrhartNumerator (rankTwoMatroid 3 561 600) p ∧
      ∃ z:ℂ, (p.map Complex.ofRealHom).IsRoot z ∧ z.im ≠ 0 := by
  exact ⟨independenceHstar [3,561,600],actual_matroid_numerator _ _ _ (by decide),
    nonreal_of_not_split _ rankTwoIndependence_not_split⟩

theorem ferroni_independence_all_numerators (p : ℝ[X])
    (hp : IsMatroidEhrhartNumerator (rankTwoMatroid 3 561 600) p) :
    ∃ z:ℂ, (p.map Complex.ofRealHom).IsRoot z ∧ z.im ≠ 0 := by
  have h := ehrhart_numerator_unique (rankTwoMatroid 3 561 600)
    (by simp) p (independenceHstar [3,561,600]) hp
    (actual_matroid_numerator _ _ _ (by decide))
  rw [h]
  exact nonreal_of_not_split _ rankTwoIndependence_not_split

#print axioms ferroni_independence_counterexample
#print axioms ferroni_independence_all_numerators
end FerroniIndependence
