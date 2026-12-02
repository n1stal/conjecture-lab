module
public import Model
@[expose] public section
namespace LM
def r (D : F) : ℤ :=
  if D = ∅ then 0 else if D.card ≤ 1 ∨ D ⊆ U then 1
  else if D ⊆ A ∨ D ⊆ B then 2 else min 3 D.card
def good (D : F) : Prop := r D = D.card
instance (D : F) : Decidable (good D) := inferInstanceAs (Decidable (_ = _))
lemma good_empty : good ∅ := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma good_subset : ∀ I J : F, good J → I ⊆ J → good I := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma good_aug : ∀ I J : F, good I → good J → I.card < J.card →
  ∃ e ∈ J, e ∉ I ∧ good (insert e I) := by decide +kernel

noncomputable def M : Matroid Ground :=
  (IndepMatroid.ofFinset Set.univ good good_empty (fun {I J} => good_subset I J)
    (fun {I J} => good_aug I J) (by simp)).matroid

@[simp] lemma M_ground : M.E = Set.univ := rfl
lemma M_good (I : F) : M.Indep (I : Set Ground) ↔ good I := by
  unfold M
  rw [IndepMatroid.matroid_indep_iff]
  exact IndepMatroid.ofFinset_indep Set.univ good good_empty (fun {I J} => good_subset I J)
    (fun {I J} => good_aug I J) (by simp)
lemma M_circ_test : ∀ C ∈ X, ¬ good C ∧ ∀ D : F, D ⊂ C → good D := by decide +kernel

lemma M_fam : fam M := by
  refine ⟨M_ground, fun C hC => ?_⟩
  rw [Matroid.isCircuit_iff_minimal_not_indep (M := M) (by simp)]
  refine ⟨fun h => (M_circ_test C hC).1 ((M_good C).1 h), ?_⟩
  intro D hD hDC
  have hfin : D.Finite := Set.toFinite _
  have hEq : ((hfin.toFinset : F) : Set Ground) = D := hfin.coe_toFinset
  by_contra hn
  have hss : hfin.toFinset ⊂ C := by
    rw [Finset.ssubset_iff_subset_ne]
    exact ⟨Finset.coe_subset.mp (by simpa only [hEq] using hDC), fun he => hn (by simpa [he] using hEq.subset)⟩
  apply hD
  rw [← hEq]
  exact (M_good _).2 ((M_circ_test C hC).2 _ hss)
end LM
