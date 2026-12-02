module
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Group.Action.Faithful
@[expose] public section
namespace GammaDelta
open Finset SimpleGraph
open scoped BigOperators
noncomputable section

abbrev CycleVertex (n : ℕ) := Fin (n+3)

/-- Edges are indexed by their clockwise endpoint i: edge i joins i−1 to i. -/
def cutGraph {n:ℕ} (S : Finset (CycleVertex n)) : SimpleGraph (CycleVertex n) where
  Adj u v := (u∈S ∧ v=u-1) ∨ (v∈S ∧ u=v-1)
  symm := ⟨by intros; tauto⟩
  loopless := ⟨by
    intro v h
    have hv : v≠v-1 := by
      intro he
      have hh : v+1=(v-1)+1 := congrArg (·+1) he
      rw [sub_add_cancel] at hh
      have hz : (1:CycleVertex n)=0 := add_left_cancel (hh.trans (add_zero v).symm)
      exact one_ne_zero hz
    exact (h.elim (fun h=>hv h.2) (fun h=>hv h.2))⟩

theorem cutGraph_adj {n:ℕ} (S:Finset (CycleVertex n)) (u v:CycleVertex n) :
    (cutGraph S).Adj u v ↔ (u∈S ∧ v=u-1) ∨ (v∈S ∧ u=v-1) := Iff.rfl

/-- Vertex label differences along a cyclic enumeration. -/
def cycleLabels {n:ℕ} {Γ:Type*} [AddCommGroup Γ] (g:CycleVertex n→Γ) (i:CycleVertex n) : Γ :=
  g i - g (i-1)

/-- The label sum of the connected component containing v. -/
def componentSum {V Γ:Type*} [hFV:Fintype V] [hΓ:AddCommMonoid Γ] (G:SimpleGraph V) (γ:V→Γ) (v:V) : Γ := by
  classical
  exact ∑ w∈univ.filter (G.Reachable v), γ w

/-- For a graph whose vertex labels are all nonzero, the source's
acyclic γ-nonzero condition is precisely this condition. -/
def cycleFeasible {n:ℕ} {Γ:Type*} [AddCommGroup Γ] (g:CycleVertex n→Γ)
    (S:Finset (CycleVertex n)) : Prop :=
  (cutGraph S).IsAcyclic ∧ ∀ v, componentSum (cutGraph S) (cycleLabels g) v ≠ 0

theorem labels_nonzero {n:ℕ} {Γ:Type*} [AddCommGroup Γ] {g:CycleVertex n→Γ}
    (hg : Function.Injective g) (i:CycleVertex n) : cycleLabels g i ≠0 := by
  intro h
  have he := hg (sub_eq_zero.mp h)
  have hh : i+1=(i-1)+1 := congrArg (·+1) he
  rw [sub_add_cancel] at hh
  exact one_ne_zero (add_left_cancel (hh.trans (add_zero i).symm))

theorem labels_sum_zero {n:ℕ} {Γ:Type*} [AddCommGroup Γ] (g:CycleVertex n→Γ) :
    ∑ i, cycleLabels g i = 0 := by
  unfold cycleLabels
  rw [Finset.sum_sub_distrib]
  have h := Equiv.sum_comp (Equiv.subRight (1:CycleVertex n)) g
  exact sub_eq_zero.mpr h.symm

theorem cutGraph_mono {n:ℕ} {S T:Finset (CycleVertex n)} (h:S⊆T) :
    cutGraph S ≤ cutGraph T := by
  intro u v hadj
  rcases hadj with ⟨h1,h2⟩|⟨h1,h2⟩
  · exact Or.inl ⟨h h1,h2⟩
  · exact Or.inr ⟨h h1,h2⟩

theorem pred_val {n:ℕ} (u:CycleVertex n) (hu:u≠0) : (u-1).val+1=u.val := by
  have h : 1≤u.val := by
    have : u.val≠0 := fun h=>hu (Fin.ext h)
    omega
  rw [Fin.sub_val_of_le (show (1:CycleVertex n)≤u from h)]
  simp
  omega

theorem cutGraph_path_le {n:ℕ} (S:Finset (CycleVertex n)) (h:0∉S) :
    cutGraph S≤pathGraph (n+3) := by
  intro u v hadj
  rw [pathGraph_adj]
  rcases hadj with ⟨hu,rfl⟩|⟨hv,rfl⟩
  · exact Or.inr (pred_val u (fun he=>h (he ▸ hu)))
  · exact Or.inl (pred_val v (fun he=>h (he ▸ hv)))

theorem path_step_adj {n:ℕ} (S:Finset (CycleVertex n)) (u v:CycleVertex n)
    (huv:u.val+1=v.val) (hv:v∈S) : (cutGraph S).Adj u v := by
  apply Or.inr
  refine ⟨hv,Fin.ext ?_⟩
  have h : v≠0 := fun he=>by rw [he] at huv; simp at huv
  have hv' := pred_val v h
  omega

theorem path_le_cutGraph {n:ℕ} (S:Finset (CycleVertex n)) (h:∀ v:CycleVertex n,v≠0→v∈S) :
    pathGraph (n+3)≤cutGraph S := by
  intro u v hadj
  rw [pathGraph_adj] at hadj
  rcases hadj with huv|hvu
  · exact path_step_adj S u v huv (h v (fun he=>by rw [he] at huv; simp at huv))
  · exact (path_step_adj S v u hvu (h u (fun he=>by rw [he] at hvu; simp at hvu))).symm

end
end GammaDelta
