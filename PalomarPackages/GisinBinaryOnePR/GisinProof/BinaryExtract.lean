module
public import GisinProof.BinaryWireClique
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
@[expose] public section

open scoped BigOperators
namespace BinaryOnePR
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
open AllPartialPR
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

theorem nonnegative_sum_zero_component {K : ℕ} (w : Fin K→ℝ) (n : Fin K→ℕ)
    (hw:∀ k,0≤w k) (hz:(∑ k,w k*((n k:ℝ)/2))=0)
    {k:Fin K} (hp:0<w k) : n k=0 := by
  have hnon : ∀ i∈(Finset.univ:Finset (Fin K)),0≤w i*((n i:ℝ)/2) := by
    intro i hi
    exact mul_nonneg (hw i) (by positivity)
  have hh := (Finset.sum_eq_zero_iff_of_nonneg hnon).mp hz k (Finset.mem_univ k)
  have hn : (n k:ℝ)=0 := by
    rcases mul_eq_zero.mp hh with h | h
    · exact (not_lt_of_ge (le_of_eq h) hp).elim
    · linarith
  exact_mod_cast hn

/-- The only hypotheses needed of a quantum table in the frame argument:
actual diagonal synchrony and zero joint yes on the stated symmetric
orthogonality relation. Completeness sums are then forced seedwise,
not stipulated as a separate multi-output measurement. -/
structure ExtractedWeights {X:Type} (P:X→X→Bool→Bool→ℝ) (O:X→X→Prop) where
  w : X→ℤ
  bound : ∀ x,0≤w x∧w x≤2
  pair : ∀ x y,O x y→w x+w y≤2
  complete : ∀ S:Finset X,
    (∀ x∈S,∀ y∈S,x≠y→O x y) →
    (∑ x∈S,P x x true true)=1 →
    (∑ x∈S,w x)=2

theorem extract_weights {X:Type} (P:X→X→Bool→Bool→ℝ) (O:X→X→Prop)
    (hos:∀ x y,O x y→O y x)
    (hdiag:∀ x,P x x true false=0∧P x x false true=0)
    (hort:∀ x y,O x y→P x y true true=0)
    (h:OnePR P) : Nonempty (ExtractedWeights P O) := by
  classical
  obtain ⟨K,w,a,b,hw,hs,hp⟩ := onePR_canonical h
  have hex : ∃ k:Fin K,0<w k := by
    by_contra hn
    have h0 : ∀ k,w k=0 := fun k => le_antisymm
      (le_of_not_gt (fun hh => hn ⟨k,hh⟩)) (hw k)
    simp [h0] at hs
  obtain ⟨k,hk⟩ := hex
  have hsync (j:Fin K) (hj:0<w j) (x:X) : neqCount (a j x) (b j x)=0 := by
    have h1 : count (a j x) (b j x) true false=0 :=
      nonnegative_sum_zero_component w _ hw
        ((hp x x true false).symm.trans (hdiag x).1) hj
    have h2 : count (a j x) (b j x) false true=0 :=
      nonnegative_sum_zero_component w _ hw
        ((hp x x false true).symm.trans (hdiag x).2) hj
    unfold neqCount
    omega
  have hzero (j:Fin K) (hj:0<w j) (x y:X) (hxy:O x y) :
      count (a j x) (b j y) true true=0 :=
    nonnegative_sum_zero_component w _ hw
      ((hp x y true true).symm.trans (hort x y hxy)) hj
  have hexc (j:Fin K) (hj:0<w j) (x y:X) (hxy:O x y) :
      exclusive (a j x) (b j x) (a j y) (b j y) :=
    ⟨hzero j hj x y hxy,hzero j hj y x (hos x y hxy)⟩
  let W (j:Fin K) (x:X) : ℤ := plusCount (a j x)
  have hW (x:X) :
      (∑ j,w j*(W j x:ℝ))=2*P x x true true := by
    rw [hp x x true true,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    by_cases hpos : 0<w j
    · have hh := sync_marginal (a j x) (b j x) (hsync j hpos x)
      rw [hh]
      simp [W] <;> ring
    · have hh : w j=0 := le_antisymm (le_of_not_gt hpos) (hw j)
      simp [hh]
  refine ⟨⟨W k,?_,?_,?_⟩⟩
  · intro x
    have hh := plus_le_two (a k x)
    change 0≤(plusCount (a k x):ℤ)∧(plusCount (a k x):ℤ)≤2
    omega
  · intro x y hxy
    have hh := sync_pair (a k x) (b k x) (a k y) (b k y)
      (hsync k hk x) (hsync k hk y) (hexc k hk x y hxy)
    change (plusCount (a k x):ℤ)+(plusCount (a k y):ℤ)≤2
    exact_mod_cast hh
  · intro S hS hmass
    let D (j:Fin K) : ℤ := ∑ x∈S,W j x
    have hD (j:Fin K) (hj:0<w j) : D j≤2 := by
      exact wire_clique_bound S (a j) (b j)
        (fun x _ => hsync j hj x) (fun x hx y hy hxy => hexc j hj x y (hS x hx y hy hxy))
    have hAvg : (∑ j,w j*(D j:ℝ))=2 := by
      calc
        _ = ∑ j,∑ x∈S,w j*(W j x:ℝ) := by
          apply Finset.sum_congr rfl
          intro j hj
          simp [D,Finset.mul_sum]
        _ = ∑ x∈S,∑ j,w j*(W j x:ℝ) := Finset.sum_comm
        _ = ∑ x∈S,2*P x x true true := by
          apply Finset.sum_congr rfl
          intro x hx
          exact hW x
        _ = 2 := by rw [←Finset.mul_sum,hmass] <;> ring
    have hDef : (∑ j,w j*(2-(D j:ℝ)))=0 := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib,←Finset.sum_mul,hs,hAvg] <;> ring
    have hnon : ∀ j∈(Finset.univ:Finset (Fin K)),0≤w j*(2-(D j:ℝ)) := by
      intro j hj
      by_cases hpos : 0<w j
      · have hle : (D j:ℝ)≤2 := by exact_mod_cast hD j hpos
        exact mul_nonneg (hw j) (sub_nonneg.mpr hle)
      · have hh : w j=0 := le_antisymm (le_of_not_gt hpos) (hw j)
        simp [hh]
    have hde := (Finset.sum_eq_zero_iff_of_nonneg hnon).mp hDef k (Finset.mem_univ k)
    have hreal : (D k:ℝ)=2 := by
      rcases mul_eq_zero.mp hde with h0 | h0
      · exact (not_lt_of_ge (le_of_eq h0) hk).elim
      · linarith
    change D k=2
    exact_mod_cast hreal

#print axioms extract_weights
end BinaryOnePR
