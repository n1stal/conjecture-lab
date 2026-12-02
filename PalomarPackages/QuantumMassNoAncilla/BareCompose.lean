module
public import AncillaFreePrep
public import Mathlib.Logic.Equiv.Set
@[expose] public section
open scoped BigOperators
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.style.haveILetI false
namespace NoAncilla
noncomputable section
open QuantumGate

theorem bare_mono {W : Type} {p : State W} {c d : ℕ}
    (h : BarePrep p c) (hd : c≤d) : BarePrep p d := by
  obtain ⟨gs,hv,hc,he⟩ := h
  exact ⟨gs,hv,hc.trans hd,he⟩

theorem bare_zero (W : Type) : BarePrep (zeroBasis (W:=W)) 0 := by
  exact ⟨[],by simp,by simp [cost],rfl⟩

theorem bare_sum {W V : Type} {p : State W} {q : State V} {c d : ℕ}
    (hp : BarePrep p c) (hq : BarePrep q d) : BarePrep (sumTensor p q) (c+d) := by
  classical
  obtain ⟨gs,hv,hc,he⟩ := hp
  obtain ⟨hs,hv',hd,he'⟩ := hq
  let l := gs.map (Gate.map (Function.Embedding.inl : W ↪ W⊕V))
  let r := hs.map (Gate.map (Function.Embedding.inr : V ↪ W⊕V))
  refine ⟨l++r,?_,?_,?_⟩
  · intro g hg
    rcases List.mem_append.mp hg with hg|hg
    · obtain ⟨g',hg',rfl⟩ := List.mem_map.mp hg
      exact Gate.map_valid _ _ (hv _ hg')
    · obtain ⟨g',hg',rfl⟩ := List.mem_map.mp hg
      exact Gate.map_valid _ _ (hv' _ hg')
  · rw [cost_append,map_cost,map_cost]
    omega
  · have h : eval (l++r) zeroBasis = sumTensor p q := by
      rw [← sumTensor_zero (W:=W) (V:=V),eval_append,map_left_tensor,he,map_right_tensor,he']
    convert h using 1 <;> congr <;> exact Subsingleton.elim _ _

theorem bare_relabel {W V : Type} {p : State W} {c : ℕ}
    (e : W ≃ V) (h : BarePrep p c) : BarePrep (relabel e p) c := by
  classical
  obtain ⟨gs,hv,hc,he⟩ := h
  refine ⟨gs.map (Gate.map e.toEmbedding),?_,?_,?_⟩
  · intro g hg
    obtain ⟨g',hg',rfl⟩ := List.mem_map.mp hg
    exact Gate.map_valid _ _ (hv g' hg')
  · rwa [map_cost]
  · have h' : eval (gs.map (Gate.map e.toEmbedding)) zeroBasis = relabel e p := by
      rw [← relabel_zero e,eval_relabel,he]
    convert h' using 1 <;> congr <;> exact Subsingleton.elim _ _

def bareCopies (n : ℕ) (ψ : StateFactor.State n) (r c : ℕ) : Prop :=
  BarePrep (StateFactor.tensor (fun _ : Fin r => ψ)) c

theorem bareCopies_zero (n : ℕ) (ψ : StateFactor.State n) : bareCopies n ψ 0 0 := by
  have h : StateFactor.tensor (fun _ : Fin 0 => ψ) = zeroBasis := by
    classical
    funext x
    have hx : x = fun _ => false := Subsingleton.elim _ _
    simp [StateFactor.tensor,zeroBasis,hx]
  unfold bareCopies
  rw [h]
  exact bare_zero _

theorem bareCopies_one {n c : ℕ} {ψ : StateFactor.State n} (h : BarePrep ψ c) :
    bareCopies n ψ 1 c := by
  let e : Fin n ≃ Fin 1 × Fin n :=
    { toFun := fun i => (0,i)
      invFun := Prod.snd
      left_inv := fun _ => rfl
      right_inv := fun x => Prod.ext (Subsingleton.elim _ _) rfl }
  have he : relabel e ψ = StateFactor.tensor (fun _ : Fin 1 => ψ) := by
    funext x
    simp [relabel,StateFactor.tensor,StateFactor.row,e]
    rfl
  unfold bareCopies
  rw [← he]
  exact bare_relabel e h

theorem bareCopies_add {n r s c d : ℕ} {ψ : StateFactor.State n}
    (h : bareCopies n ψ r c) (k : bareCopies n ψ s d) :
    bareCopies n ψ (r+s) (c+d) := by
  unfold bareCopies at *
  have hh := bare_relabel (batchMerge r s n) (bare_sum h k)
  rw [tensor_batch_merge] at hh
  exact hh

theorem bareCopies_all {n c : ℕ} {ψ : StateFactor.State n} (h : BarePrep ψ c) (r : ℕ) :
    bareCopies n ψ r (r*c) := by
  induction r with
  | zero => simpa using bareCopies_zero n ψ
  | succ r ih =>
    simpa [Nat.succ_eq_add_one,Nat.succ_mul] using bareCopies_add ih (bareCopies_one h)

theorem embedClean_tensor {W A : Type} (p : State W) :
    embedClean (A:=A) p = sumTensor p zeroBasis := by
  classical
  funext x
  have h : (∀ a : A, x (.inr a)=false) ↔ (fun a : A => x (.inr a)) = fun _ => false := by
    constructor
    · exact fun h => funext h
    · exact fun h a => congrFun h a
  by_cases h' : ∀ a : A, x (.inr a)=false
  · simp [embedClean,sumTensor,zeroBasis,h',h.mp h']
  · have hne : (fun a : A => x (.inr a)) ≠ fun _ => false := fun h'' => h' (h.mpr h'')
    simp [embedClean,sumTensor,zeroBasis,h',hne]

def workspacePrep {W V : Type} (p : State W) (c : ℕ) : Prop :=
  BarePrep (sumTensor p (zeroBasis (W:=V))) c

-- Ancillary qubit labels are embedded into previously unused target wires.
theorem workspace_from_clean {W : Type} {p : State W} {c m : ℕ}
    (hm : 0<m) (h : PrepCost p c) :
    ∃ K : ℕ, workspacePrep (V:=Fin K × Fin m) p c := by
  classical
  obtain ⟨A,hA,gs,hv,hc,he⟩ := h
  letI : Finite A := hA
  letI : Fintype A := Fintype.ofFinite A
  let K := Fintype.card A
  let eA : A ↪ Fin K × Fin m :=
    ⟨fun a => (Fintype.equivFin A a,⟨0,hm⟩),fun _ _ h' => (Fintype.equivFin A).injective (congrArg Prod.fst h')⟩
  let B := {v : Fin K × Fin m // v ∉ Set.range eA}
  let e : A⊕B ≃ Fin K × Fin m :=
    (Equiv.sumCongr (Equiv.ofInjective eA eA.injective) (Equiv.refl _)).trans (Equiv.Set.sumCompl (Set.range eA))
  have hbase : BarePrep (sumTensor p (zeroBasis (W:=A))) c := by
    refine ⟨gs,hv,hc,?_⟩
    have hz : embedClean (W:=W) (A:=A) zeroBasis = zeroBasis := by rw [embedClean_tensor,sumTensor_zero]
    have he' : eval gs (embedClean (A:=A) zeroBasis) = embedClean p := by
      convert he using 1 <;> congr <;> exact Subsingleton.elim _ _
    have hh : eval gs zeroBasis = sumTensor p zeroBasis := by rw [← hz,he',embedClean_tensor]
    convert hh using 1 <;> congr <;> exact Subsingleton.elim _ _
  have hB := bare_sum hbase (bare_zero B)
  let e' : (W⊕A)⊕B ≃ W⊕(Fin K×Fin m) :=
    (Equiv.sumAssoc W A B).trans (Equiv.sumCongr (Equiv.refl W) e)
  have hstate : relabel e' (sumTensor (sumTensor p (zeroBasis (W:=A))) (zeroBasis (W:=B))) =
      sumTensor p (zeroBasis (W:=Fin K×Fin m)) := by
    rw [← relabel_zero e,← sumTensor_zero (W:=A) (V:=B)]
    funext x
    simp [relabel,sumTensor,e',mul_assoc]
  refine ⟨K,?_⟩
  unfold workspacePrep
  rw [← hstate]
  simpa using bare_mono (bare_relabel e' hB) (by omega : c+0≤c)

#print axioms workspace_from_clean
end
end NoAncilla
