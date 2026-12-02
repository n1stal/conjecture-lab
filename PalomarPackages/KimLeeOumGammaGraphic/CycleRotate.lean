module
public import CycleArcs
@[expose] public section
namespace GammaDelta
open Finset SimpleGraph
open scoped BigOperators
noncomputable section

def rotatedSet {n:ℕ} (S:Finset (CycleVertex n)) (a:CycleVertex n) : Finset (CycleVertex n) :=
  S.map (Equiv.addRight a).symm.toEmbedding

theorem mem_rotatedSet {n:ℕ} (S:Finset (CycleVertex n)) (a i:CycleVertex n) :
    i∈rotatedSet S a ↔ i+a∈S := by
  simp [rotatedSet,Equiv.addRight]

theorem rotate_card {n:ℕ} (S:Finset (CycleVertex n)) (a:CycleVertex n) :
    (rotatedSet S a).card=S.card := Finset.card_map _

def rotateIso {n:ℕ} (S:Finset (CycleVertex n)) (a:CycleVertex n) :
    cutGraph (rotatedSet S a) ≃g cutGraph S where
  toEquiv := Equiv.addRight a
  map_rel_iff' := by
    intro u v
    change (((u+a)∈S ∧ v+a=(u+a)-1) ∨ ((v+a)∈S ∧ u+a=(v+a)-1)) ↔ _
    rw [cutGraph_adj,mem_rotatedSet,mem_rotatedSet]
    have eq1 : v+a=(u+a)-1 ↔ v=u-1 := by
      rw [add_sub_right_comm,add_left_inj]
    have eq2 : u+a=(v+a)-1 ↔ u=v-1 := by
      rw [add_sub_right_comm,add_left_inj]
    rw [eq1,eq2]

theorem rotate_componentSum {n:ℕ} {Γ:Type*} [AddCommGroup Γ] (g:CycleVertex n→Γ)
    (S:Finset (CycleVertex n)) (a v:CycleVertex n) :
    componentSum (cutGraph (rotatedSet S a)) (cycleLabels (fun i=>g (i+a))) v
      = componentSum (cutGraph S) (cycleLabels g) (v+a) := by
  classical
  unfold componentSum
  rw [sum_filter,sum_filter]
  apply Fintype.sum_equiv (Equiv.addRight a)
  intro i
  have hreach : (cutGraph (rotatedSet S a)).Reachable v i ↔ (cutGraph S).Reachable (v+a) (i+a) :=
    (SimpleGraph.Iso.reachable_iff (φ:=rotateIso S a)).symm
  change (if (cutGraph (rotatedSet S a)).Reachable v i then _ else 0) =
    (if (cutGraph S).Reachable (v+a) (i+a) then _ else 0)
  rw [hreach]
  have h : cycleLabels (fun i=>g (i+a)) i = cycleLabels g (i+a) := by
    unfold cycleLabels
    change g (i+a)-g ((i-1)+a)=g (i+a)-g (i+a-1)
    rw [add_sub_right_comm]
  rw [h]
  rfl

theorem rotate_feasible {n:ℕ} {Γ:Type*} [AddCommGroup Γ] (g:CycleVertex n→Γ)
    (S:Finset (CycleVertex n)) (a:CycleVertex n) :
    cycleFeasible (fun i=>g (i+a)) (rotatedSet S a) ↔ cycleFeasible g S := by
  unfold cycleFeasible
  rw [(rotateIso S a).isAcyclic_iff]
  constructor
  · rintro ⟨h1,h2⟩
    refine ⟨h1,?_⟩
    intro v
    have h:=h2 (v-a)
    rw [rotate_componentSum,sub_add_cancel] at h
    exact h
  · rintro ⟨h1,h2⟩
    refine ⟨h1,?_⟩
    intro v
    rw [rotate_componentSum]
    exact h2 _

theorem feasible_univ_false {n:ℕ} {Γ:Type*} [AddCommGroup Γ] (g:CycleVertex n→Γ) :
    ¬cycleFeasible g univ := by
  intro h
  classical
  have hpre : (cutGraph (univ:Finset (CycleVertex n))).Preconnected :=
    (preconnected_pathGraph _).mono (path_le_cutGraph _ (by simp))
  have hs:=h.2 (0:CycleVertex n)
  unfold componentSum at hs
  have hfilter : univ.filter ((cutGraph (univ:Finset (CycleVertex n))).Reachable 0)=univ := by
    ext i; simp [hpre 0 i]
  rw [hfilter] at hs
  exact hs (labels_sum_zero g)

theorem feasible_oneCut_false {n:ℕ} {Γ:Type*} [AddCommGroup Γ] (g:CycleVertex n→Γ)
    (a:CycleVertex n) : ¬cycleFeasible g (univ \ {a}) := by
  intro h
  classical
  have hr := (rotate_feasible g (univ \ {a}) a).mpr h
  have hset : rotatedSet (univ \ {a}) a=univ \ {0} := by
    ext i
    simp [mem_rotatedSet]
  rw [hset] at hr
  have hpre : (cutGraph (univ \ ({0}:Finset (CycleVertex n)))).Preconnected :=
    (preconnected_pathGraph _).mono (path_le_cutGraph _ (by simp))
  have hs:=hr.2 (0:CycleVertex n)
  unfold componentSum at hs
  have hfilter : univ.filter ((cutGraph (univ \ ({0}:Finset (CycleVertex n)))).Reachable 0)=univ := by
    ext i; simp [hpre 0 i]
  rw [hfilter] at hs
  exact hs (labels_sum_zero _)

theorem feasible_twoCut {n:ℕ} {Γ:Type*} [AddCommGroup Γ] {g:CycleVertex n→Γ}
    (hg:Function.Injective g) {a b:CycleVertex n} (hab:a≠b) : cycleFeasible g (univ \ {a,b}) := by
  apply (rotate_feasible g _ a).mp
  have hset : rotatedSet (univ \ {a,b}) a=twoCutSet (b-a) := by
    ext i
    simp only [mem_rotatedSet,mem_sdiff,mem_univ,mem_insert,mem_singleton,true_and,not_or,mem_twoCutSet]
    rw [add_eq_right,← eq_sub_iff_add_eq]
  rw [hset]
  exact twoCut_feasible (hg.comp (Equiv.addRight a).injective) _ (sub_ne_zero.mpr hab.symm)

end
end GammaDelta
