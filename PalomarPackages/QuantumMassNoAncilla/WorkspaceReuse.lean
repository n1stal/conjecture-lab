module
public import BareCompose
@[expose] public section
open scoped BigOperators
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
namespace NoAncilla
noncomputable section
open QuantumGate

def swizzle1 (W U V : Type) : (W⊕V)⊕U ≃ (W⊕U)⊕V where
  toFun := Sum.elim (Sum.elim (fun w=>.inl (.inl w)) Sum.inr) (fun u=>.inl (.inr u))
  invFun := Sum.elim (Sum.elim (fun w=>.inl (.inl w)) Sum.inr) (fun v=>.inl (.inr v))
  left_inv x := by rcases x with (w|v)|u <;> rfl
  right_inv x := by rcases x with (w|u)|v <;> rfl

def swizzle2 (W U V : Type) : (U⊕V)⊕W ≃ (W⊕U)⊕V where
  toFun := Sum.elim (Sum.elim (fun u=>.inl (.inr u)) Sum.inr) (fun w=>.inl (.inl w))
  invFun := Sum.elim (Sum.elim Sum.inr (fun u=>.inl (.inl u))) (fun v=>.inl (.inr v))
  left_inv x := by rcases x with (u|v)|w <;> rfl
  right_inv x := by rcases x with (w|u)|v <;> rfl

theorem swizzle1_tensor {W U V : Type} (p : State W) (q : State U) (z : State V) :
    relabel (swizzle1 W U V) (sumTensor (sumTensor p z) q) = sumTensor (sumTensor p q) z := by
  funext x
  simp [relabel,sumTensor,swizzle1]
  ring

theorem swizzle2_tensor {W U V : Type} (p : State W) (q : State U) (z : State V) :
    relabel (swizzle2 W U V) (sumTensor (sumTensor q z) p) = sumTensor (sumTensor p q) z := by
  funext x
  simp [relabel,sumTensor,swizzle2]
  ring

theorem workspace_add {W U V : Type} {p : State W} {q : State U} {c d : ℕ}
    (hp : workspacePrep (V:=V) p c) (hq : workspacePrep (V:=V) q d) :
    workspacePrep (V:=V) (sumTensor p q) (c+d) := by
  classical
  obtain ⟨gs,hv,hc,he⟩ := hp
  obtain ⟨hs,hv',hd,he'⟩ := hq
  let e1 := swizzle1 W U V
  let e2 := swizzle2 W U V
  let l := (gs.map (Gate.map (Function.Embedding.inl : W⊕V ↪ (W⊕V)⊕U))).map (Gate.map e1.toEmbedding)
  let r := (hs.map (Gate.map (Function.Embedding.inl : U⊕V ↪ (U⊕V)⊕W))).map (Gate.map e2.toEmbedding)
  refine ⟨l++r,?_,?_,?_⟩
  · intro g hg
    rcases List.mem_append.mp hg with hg|hg
    · obtain ⟨g',hg',rfl⟩ := List.mem_map.mp hg
      obtain ⟨g'',hg'',rfl⟩ := List.mem_map.mp hg'
      exact Gate.map_valid _ _ (Gate.map_valid _ _ (hv g'' hg''))
    · obtain ⟨g',hg',rfl⟩ := List.mem_map.mp hg
      obtain ⟨g'',hg'',rfl⟩ := List.mem_map.mp hg'
      exact Gate.map_valid _ _ (Gate.map_valid _ _ (hv' g'' hg''))
  · rw [cost_append,map_cost,map_cost,map_cost,map_cost]; omega
  · have h1 : eval gs zeroBasis = sumTensor p (zeroBasis (W:=V)) := by
      convert he using 1 <;> congr <;> exact Subsingleton.elim _ _
    have h2 : eval hs zeroBasis = sumTensor q (zeroBasis (W:=V)) := by
      convert he' using 1 <;> congr <;> exact Subsingleton.elim _ _
    have z1 : relabel e1 (sumTensor (zeroBasis (W:=W⊕V)) (zeroBasis (W:=U))) = zeroBasis := by
      rw [sumTensor_zero,relabel_zero]
    have e_l : eval l zeroBasis = sumTensor (sumTensor p (zeroBasis (W:=U))) (zeroBasis (W:=V)) := by
      rw [← z1,eval_relabel,map_left_tensor,h1,swizzle1_tensor]
    have e_l' : eval l zeroBasis = relabel e2 (sumTensor (zeroBasis (W:=U⊕V)) p) := by
      rw [e_l,← sumTensor_zero (W:=U) (V:=V)]
      exact (swizzle2_tensor p zeroBasis zeroBasis).symm
    have hfinal : eval (l++r) zeroBasis = sumTensor (sumTensor p q) (zeroBasis (W:=V)) := by
      rw [eval_append,e_l',eval_relabel,map_left_tensor,h2,swizzle2_tensor]
    convert hfinal using 1 <;> congr <;> exact Subsingleton.elim _ _

theorem workspace_finalize {W V : Type} {p : State W} {q : State V} {c d : ℕ}
    (hp : workspacePrep (V:=V) p c) (hq : BarePrep q d) : BarePrep (sumTensor p q) (c+d) := by
  classical
  obtain ⟨gs,hv,hc,he⟩ := hp
  obtain ⟨hs,hv',hd,he'⟩ := hq
  let r := hs.map (Gate.map (Function.Embedding.inr : V ↪ W⊕V))
  refine ⟨gs++r,?_,?_,?_⟩
  · intro g hg
    rcases List.mem_append.mp hg with hg|hg
    · exact hv g hg
    · obtain ⟨g',hg',rfl⟩ := List.mem_map.mp hg
      exact Gate.map_valid _ _ (hv' g' hg')
  · rw [cost_append,map_cost]; omega
  · have h1 : eval gs zeroBasis = sumTensor p (zeroBasis (W:=V)) := by
      convert he using 1 <;> congr <;> exact Subsingleton.elim _ _
    have h : eval (gs++r) zeroBasis = sumTensor p q := by
      rw [eval_append,h1,map_right_tensor,he']
    convert h using 1 <;> congr <;> exact Subsingleton.elim _ _

def workspaceCopies (n : ℕ) (ψ : StateFactor.State n) (K r c : ℕ) : Prop :=
  workspacePrep (V:=Fin K×Fin n) (StateFactor.tensor (fun _ : Fin r=>ψ)) c

theorem workspaceCopies_zero (n K : ℕ) (ψ : StateFactor.State n) : workspaceCopies n ψ K 0 0 := by
  have h : StateFactor.tensor (fun _ : Fin 0=>ψ) = zeroBasis := by
    classical
    funext x
    have hx : x=fun _=>false := Subsingleton.elim _ _
    simp [StateFactor.tensor,zeroBasis,hx]
  unfold workspaceCopies workspacePrep
  rw [h,sumTensor_zero]
  exact bare_zero _

theorem workspaceCopies_add {n K r s c d : ℕ} {ψ : StateFactor.State n}
    (h : workspaceCopies n ψ K r c) (k : workspaceCopies n ψ K s d) :
    workspaceCopies n ψ K (r+s) (c+d) := by
  unfold workspaceCopies workspacePrep at *
  have hh := workspace_add h k
  have hr := bare_relabel (Equiv.sumCongr (batchMerge r s n) (Equiv.refl (Fin K×Fin n))) hh
  have he : relabel (Equiv.sumCongr (batchMerge r s n) (Equiv.refl (Fin K×Fin n)))
      (sumTensor (sumTensor (StateFactor.tensor (fun _ : Fin r=>ψ)) (StateFactor.tensor (fun _ : Fin s=>ψ))) zeroBasis)
      = sumTensor (StateFactor.tensor (fun _ : Fin (r+s)=>ψ)) zeroBasis := by
    rw [← tensor_batch_merge r s n ψ]
    rfl
  rw [he] at hr
  exact hr

theorem workspaceCopies_mul {n K r c : ℕ} {ψ : StateFactor.State n}
    (h : workspaceCopies n ψ K r c) (k : ℕ) :
    workspaceCopies n ψ K (k*r) (k*c) := by
  induction k with
  | zero => simpa using workspaceCopies_zero n K ψ
  | succ k ih => simpa [Nat.succ_mul] using workspaceCopies_add ih h

theorem workspaceCopies_finalize {n K r c d : ℕ} {ψ : StateFactor.State n}
    (h : workspaceCopies n ψ K r c) (k : bareCopies n ψ K d) :
    bareCopies n ψ (r+K) (c+d) := by
  unfold workspaceCopies bareCopies at *
  have hh := bare_relabel (batchMerge r K n) (workspace_finalize h k)
  rw [tensor_batch_merge] at hh
  exact hh

#print axioms workspaceCopies_mul
#print axioms workspaceCopies_finalize
end
end NoAncilla
