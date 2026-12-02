module
public import BlockCompose
public import FiniteBatch
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Instances.Real.Lemmas
@[expose] public section
open scoped BigOperators
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
namespace QuantumGate
noncomputable section

theorem relabel_zero {W V : Type*} (e : W ≃ V) : relabel e (zeroBasis (W:=W)) = zeroBasis := by
  classical
  funext x
  have h : ((fun w => x (e w)) = fun _ => false) ↔ x = fun _ => false := by
    constructor
    · intro h
      funext v
      obtain ⟨w,rfl⟩ := e.surjective v
      exact congrFun h w
    · intro h; subst x; rfl
  simp [relabel, zeroBasis, h]

theorem relabel_clean {W V A : Type*} (e : W ≃ V) (p : State W) :
    relabel (Equiv.sumCongr e (Equiv.refl A)) (embedClean (A:=A) p) =
      embedClean (A:=A) (relabel e p) := by
  classical
  funext x
  simp [relabel, embedClean]

theorem prep_relabel {W V : Type} {ψ : State W} {c : ℕ} (e : W ≃ V)
    (h : PrepCost ψ c) : PrepCost (relabel e ψ) c := by
  classical
  obtain ⟨A,hA,gs,hgs,hc,hp⟩ := h
  let e' := Equiv.sumCongr e (Equiv.refl A)
  refine ⟨A,hA,gs.map (Gate.map e'.toEmbedding),?_,?_,?_⟩
  · intro g hg
    obtain ⟨g',hg',rfl⟩ := List.mem_map.mp hg
    exact Gate.map_valid _ _ (hgs _ hg')
  · rwa [map_cost]
  · have hh : eval (gs.map (Gate.map e'.toEmbedding)) (embedClean zeroBasis) =
        embedClean (relabel e ψ) := by
      rw [← relabel_zero e, ← relabel_clean (A:=A), eval_relabel, hp, relabel_clean]
    convert hh using 1 <;> congr <;> exact Subsingleton.elim _ _

def batchMerge (r s n : ℕ) : (Fin r × Fin n) ⊕ (Fin s × Fin n) ≃ Fin (r+s) × Fin n :=
  (Equiv.sumProdDistrib (Fin r) (Fin s) (Fin n)).symm.trans
    (Equiv.prodCongr finSumFinEquiv (Equiv.refl (Fin n)))

def prepCopies (n : ℕ) (ψ : StateFactor.State n) (r c : ℕ) : Prop :=
  PrepCost (StateFactor.tensor (fun _ : Fin r => ψ)) c

theorem tensor_batch_merge (r s n : ℕ) (ψ : StateFactor.State n) :
    relabel (batchMerge r s n)
      (sumTensor (StateFactor.tensor (fun _ : Fin r => ψ))
        (StateFactor.tensor (fun _ : Fin s => ψ))) =
      StateFactor.tensor (fun _ : Fin (r+s) => ψ) := by
  funext x
  simp [relabel, sumTensor, StateFactor.tensor, Fin.prod_univ_add, StateFactor.row, batchMerge]
  rfl

theorem prepCopies_add {n r s c d : ℕ} {ψ : StateFactor.State n}
    (h : prepCopies n ψ r c) (k : prepCopies n ψ s d) :
    prepCopies n ψ (r+s) (c+d) := by
  unfold prepCopies at *
  have hh := prep_relabel (batchMerge r s n) (prep_sum h k)
  rw [tensor_batch_merge] at hh
  exact hh

theorem prepCopies_mono {n r c d : ℕ} {ψ : StateFactor.State n}
    (h : prepCopies n ψ r c) (k : c ≤ d) : prepCopies n ψ r d := by
  obtain ⟨A,hA,gs,hv,hc,hp⟩ := h
  exact ⟨A,hA,gs,hv,hc.trans k,hp⟩

theorem prepCopies_zero (n : ℕ) (ψ : StateFactor.State n) :
    prepCopies n ψ 0 0 := by
  classical
  refine ⟨Empty, inferInstance, [], by simp, by simp [cost], ?_⟩
  change embedClean (A:=Empty) zeroBasis = embedClean (StateFactor.tensor (fun _ : Fin 0 => ψ))
  congr 1
  funext x
  have h : x = fun _ => false := Subsingleton.elim _ _
  simp [zeroBasis, h, StateFactor.tensor]

theorem prepCopies_mul {n r c : ℕ} {ψ : StateFactor.State n}
    (h : prepCopies n ψ r c) (k : ℕ) :
    prepCopies n ψ (k*r) (k*c) := by
  induction k with
  | zero => simpa using prepCopies_zero n ψ
  | succ k ih =>
    simpa [Nat.succ_mul] using prepCopies_add ih h

theorem prepCopies_from_diagonal {r n B : ℕ} {A : Type} [DecidableEq A]
    (hDiag : DiagonalBound r n B A)
    (ψ : StateFactor.State n) (h : ∑ x, ‖ψ x‖ ^ 2 = 1) :
    prepCopies n ψ r ((n+1)*B) := by
  classical
  obtain ⟨s,gs,hv,hc,hp⟩ := compile_normalized_batch_finite hDiag ψ h
  refine ⟨{a // a∈s}, inferInstance,gs,hv,hc,?_⟩
  unfold zeroBasis
  convert hp using 1 <;> congr <;> try exact Subsingleton.elim _ _
  all_goals funext x; by_cases hx : x = (fun _ => false) <;> simp [hx]

-- Quantitative all-copy bound from one full batch plus any bounded remainder.
theorem prepCopies_all {n D B R : ℕ} {ψ : StateFactor.State n}
    (hD : 0 < D) (hb : prepCopies n ψ D B)
    (hr : ∀ r < D, prepCopies n ψ r R) (r : ℕ) :
    prepCopies n ψ r ((r/D)*B+R) := by
  have h := prepCopies_add (prepCopies_mul hb (r/D)) (hr (r%D) (Nat.mod_lt _ hD))
  rw [Nat.mul_comm (r/D) D, Nat.div_add_mod] at h
  exact h

-- Strict asymptotic upper bound independent of definition of minimal circuit cost.
-- For every ε>0, each sufficiently large number of copies has an exact clean
-- finite circuit whose CNOT count per copy is <= batch-cost/batch-size + ε.
theorem prepCopies_amortized {n D B R : ℕ} {ψ : StateFactor.State n}
    (hD : 0 < D) (hb : prepCopies n ψ D B)
    (hr : ∀ r < D, prepCopies n ψ r R) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ r ≥ N, ∃ c : ℕ,
      prepCopies n ψ r c ∧ (c : ℝ) / r ≤ (B : ℝ)/D + ε := by
  intro ε hε
  obtain ⟨N,hN⟩ := exists_nat_gt ((R:ℝ)/ε + 1)
  refine ⟨N,?_⟩
  intro r hrN
  refine ⟨(r/D)*B+R,prepCopies_all hD hb hr r,?_⟩
  have hrR : (R:ℝ)/ε < r := by
    have hh : (N:ℝ) ≤ (r:ℝ) := by exact_mod_cast hrN
    linarith
  have hrpos : 0 < (r:ℝ) := lt_of_le_of_lt (by positivity) hrR
  have hDpos : 0 < (D:ℝ) := by exact_mod_cast hD
  have hq : ((r/D : ℕ):ℝ) * D ≤ r := by exact_mod_cast Nat.div_mul_le_self r D
  have hq2 : ((r/D : ℕ):ℝ) ≤ r / D := (le_div_iff₀ hDpos).2 hq
  have hR : (R:ℝ) / r ≤ ε := (div_le_iff₀ hrpos).2 (by
    have := (div_lt_iff₀ hε).1 hrR
    nlinarith)
  push_cast
  rw [add_div]
  have hm : ((r/D : ℕ):ℝ) * B / r ≤ (B:ℝ)/D := by
    apply (div_le_iff₀ hrpos).2
    calc
      _ ≤ (r:ℝ)/D * B := mul_le_mul_of_nonneg_right hq2 (by positivity)
      _ = (B:ℝ)/D*r := by ring
  linarith

#print axioms prepCopies_all
#print axioms prepCopies_amortized
end
end QuantumGate
