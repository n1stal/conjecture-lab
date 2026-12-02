module
public import FiniteAncilla
public import TensorFactor
@[expose] public section
open scoped BigOperators
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.style.haveILetI false
namespace QuantumGate
noncomputable section

def zeroBasis {W : Type*} : State W := by
  classical
  exact fun x => if x = fun _ => false then 1 else 0

def sumTensor {W V : Type*} (p : State W) (q : State V) : State (W ⊕ V) :=
  fun x => p (fun w => x (.inl w)) * q (fun v => x (.inr v))

theorem sumTensor_zero {W V : Type*} :
    sumTensor (zeroBasis (W:=W)) (zeroBasis (W:=V)) = zeroBasis := by
  classical
  funext x
  have hx : x = (fun _ => false) ↔ ((fun w : W => x (.inl w)) = fun _ => false) ∧
      ((fun v : V => x (.inr v)) = fun _ => false) := by
    constructor
    · intro h; subst x; simp
    · rintro ⟨h,k⟩
      funext z
      cases z with
      | inl w => exact congrFun h w
      | inr v => exact congrFun k v
  by_cases h : (fun w : W => x (.inl w)) = fun _ => false <;>
    by_cases k : (fun v : V => x (.inr v)) = fun _ => false <;>
    simp [sumTensor, zeroBasis, hx, h, k]

theorem map_left_tensor_gate {W V : Type*} [DecidableEq W] [DecidableEq V]
    (g : Gate W) (p : State W) (q : State V) :
    (g.map Function.Embedding.inl).eval (sumTensor p q) = sumTensor (g.eval p) q := by
  funext x
  have h (i : W) (b : Bool) : (fun v : V => Function.update x (Function.Embedding.inl i) b (.inr v)) =
      (fun v : V => x (.inr v)) := by funext v; simp [Function.update, Function.Embedding.inl]
  cases g with
  | one i U =>
    simp only [Gate.map,Gate.eval,sumTensor,h]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro b hb
    rw [← mul_assoc]
    congr 2
    exact congrArg p (update_comp_emb Function.Embedding.inl x i b)
  | cx c t =>
    simp only [Gate.map,Gate.eval,sumTensor,h]
    congr 2
    exact update_comp_emb Function.Embedding.inl x t _

theorem map_right_tensor_gate {W V : Type*} [DecidableEq W] [DecidableEq V]
    (g : Gate V) (p : State W) (q : State V) :
    (g.map Function.Embedding.inr).eval (sumTensor p q) = sumTensor p (g.eval q) := by
  funext x
  have h (i : V) (b : Bool) : (fun w : W => Function.update x (Function.Embedding.inr i) b (.inl w)) =
      (fun w : W => x (.inl w)) := by funext w; simp [Function.update, Function.Embedding.inr]
  cases g with
  | one i U =>
    simp only [Gate.map,Gate.eval,sumTensor,h]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b hb
    rw [mul_left_comm]
    congr 2
    exact congrArg q (update_comp_emb Function.Embedding.inr x i b)
  | cx c t =>
    simp only [Gate.map,Gate.eval,sumTensor,h]
    congr 2
    exact update_comp_emb Function.Embedding.inr x t _

theorem map_left_tensor {W V : Type*} [DecidableEq W] [DecidableEq V]
    (gs : List (Gate W)) (p : State W) (q : State V) :
    eval (gs.map (Gate.map Function.Embedding.inl)) (sumTensor p q) = sumTensor (eval gs p) q := by
  induction gs generalizing p with
  | nil => rfl
  | cons g gs ih => simp [eval,map_left_tensor_gate,ih]

theorem map_right_tensor {W V : Type*} [DecidableEq W] [DecidableEq V]
    (gs : List (Gate V)) (p : State W) (q : State V) :
    eval (gs.map (Gate.map Function.Embedding.inr)) (sumTensor p q) = sumTensor p (eval gs q) := by
  induction gs generalizing q with
  | nil => rfl
  | cons g gs ih => simp [eval,map_right_tensor_gate,ih]

def relabel {W V : Type*} (e : W ≃ V) (p : State W) : State V :=
  fun x => p (fun w => x (e w))

theorem eval_relabel_gate {W V : Type*} [DecidableEq W] [DecidableEq V]
    (e : W ≃ V) (g : Gate W) (p : State W) :
    (g.map e.toEmbedding).eval (relabel e p) = relabel e (g.eval p) := by
  funext x
  cases g with
  | one i U =>
    simp only [Gate.map, Gate.eval, relabel]
    apply Finset.sum_congr rfl
    intro b hb
    congr 1
    exact congrArg p (update_comp_emb e.toEmbedding x i b)
  | cx c t =>
    exact congrArg p (update_comp_emb e.toEmbedding x t _)

theorem eval_relabel {W V : Type*} [DecidableEq W] [DecidableEq V]
    (e : W ≃ V) (gs : List (Gate W)) (p : State W) :
    eval (gs.map (Gate.map e.toEmbedding)) (relabel e p) = relabel e (eval gs p) := by
  induction gs generalizing p with
  | nil => rfl
  | cons g gs ih => simp [eval, eval_relabel_gate, ih]

def shuffle (W V A B : Type*) : (W ⊕ A) ⊕ (V ⊕ B) ≃ (W ⊕ V) ⊕ (A ⊕ B) where
  toFun := Sum.elim (Sum.elim (fun w => .inl (.inl w)) (fun a => .inr (.inl a)))
    (Sum.elim (fun v => .inl (.inr v)) (fun b => .inr (.inr b)))
  invFun := Sum.elim (Sum.elim (fun w => .inl (.inl w)) (fun v => .inr (.inl v)))
    (Sum.elim (fun a => .inl (.inr a)) (fun b => .inr (.inr b)))
  left_inv x := by rcases x with (w|a)|(v|b) <;> rfl
  right_inv x := by rcases x with (w|v)|(a|b) <;> rfl

theorem shuffle_clean {W V A B : Type*} (p : State W) (q : State V) :
    relabel (shuffle W V A B) (sumTensor (embedClean (A:=A) p) (embedClean (A:=B) q)) =
      embedClean (A:=A ⊕ B) (sumTensor p q) := by
  classical
  funext x
  have h : (∀ a : A⊕B, x (.inr a)=false) ↔
      (∀ a : A, x (.inr (.inl a))=false) ∧ (∀ b : B, x (.inr (.inr b))=false) := by
    constructor
    · intro h; exact ⟨fun a => h (.inl a),fun b => h (.inr b)⟩
    · rintro ⟨h,k⟩ (a|b)
      · exact h a
      · exact k b
  by_cases ha : ∀ a : A, x (.inr (.inl a))=false <;>
    by_cases hb : ∀ b : B, x (.inr (.inr b))=false <;>
    simp [relabel, shuffle, sumTensor, embedClean, h, ha,hb]

def PrepCost {W : Type} (ψ : State W) (c : ℕ) : Prop := by
  classical
  exact ∃ (A : Type) (_ : Finite A), ∃ gs : List (Gate (W ⊕ A)),
      (∀ g ∈ gs, g.valid) ∧ cost gs ≤ c ∧ eval gs (embedClean zeroBasis) = embedClean ψ

theorem prep_sum {W V : Type} {p : State W} {q : State V} {c d : ℕ}
    (hp : PrepCost p c) (hq : PrepCost q d) : PrepCost (sumTensor p q) (c+d) := by
  classical
  obtain ⟨A,hA,gs,hgs,hc,he⟩ := hp
  obtain ⟨B,hB,hs,hhs,hd,hf⟩ := hq
  letI : Finite A := hA
  letI : Finite B := hB
  let l := gs.map (Gate.map (Function.Embedding.inl : W ⊕ A ↪ (W ⊕ A) ⊕ (V ⊕ B)))
  let r := hs.map (Gate.map (Function.Embedding.inr : V ⊕ B ↪ (W ⊕ A) ⊕ (V ⊕ B)))
  have hv : ∀ g ∈ l ++ r, g.valid := by
    intro g hg
    rcases List.mem_append.mp hg with hg|hg
    · obtain ⟨g',hg',rfl⟩ := List.mem_map.mp hg
      exact Gate.map_valid _ _ (hgs _ hg')
    · obtain ⟨g',hg',rfl⟩ := List.mem_map.mp hg
      exact Gate.map_valid _ _ (hhs _ hg')
  refine ⟨A ⊕ B, inferInstance, (l ++ r).map (Gate.map (shuffle W V A B).toEmbedding),?_,?_,?_⟩
  · intro g hg
    obtain ⟨g',hg',rfl⟩ := List.mem_map.mp hg
    exact Gate.map_valid _ _ (hv _ hg')
  · rw [map_cost, cost_append, map_cost, map_cost]; omega
  · have hp : eval ((l ++ r).map (Gate.map (shuffle W V A B).toEmbedding)) (embedClean zeroBasis) = embedClean (sumTensor p q) := by
      rw [← sumTensor_zero (W:=W) (V:=V), ← shuffle_clean (A:=A) (B:=B),
        eval_relabel, eval_append, map_left_tensor, he,map_right_tensor,hf,shuffle_clean]
    convert hp using 1 <;> congr <;> exact Subsingleton.elim _ _

#print axioms prep_sum
end
end QuantumGate
