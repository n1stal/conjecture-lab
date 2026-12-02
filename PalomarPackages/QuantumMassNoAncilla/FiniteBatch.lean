module
public import BatchCompile
public import FiniteAncilla
@[expose] public section
open scoped BigOperators
namespace QuantumGate
noncomputable section

theorem compile_normalized_batch_finite {r n B : ℕ} {A : Type*} [DecidableEq A]
    (hDiag : DiagonalBound r n B A)
    (ψ : StateFactor.State n) (h : ∑ x, ‖ψ x‖ ^ 2 = 1) :
    ∃ s : Finset A, ∃ gs : List (Gate ((Fin r × Fin n) ⊕ {a // a∈s})),
      (∀ g ∈ gs, g.valid) ∧ cost gs ≤ (n+1)*B ∧
      eval gs (embedClean (fun x : StateFactor.Batch r n => if x = fun _ => false then 1 else 0)) =
        embedClean (StateFactor.tensor (fun _ : Fin r => ψ)) := by
  classical
  obtain ⟨ops,hv,hl,hd,he⟩ := StateFactor.exact_batch_state_factorization r n ψ h
  obtain ⟨gs,hv',hc,hi⟩ := compile_ops hDiag ops hv
  obtain ⟨s,hs,hv'',hc',hi'⟩ := finite_ancilla_compress gs hv' _ hi
  exact ⟨s,hs,hv'',by rw [hc']; exact hd ▸ hc,by rw [hi',he]⟩

#print axioms compile_normalized_batch_finite
end
end QuantumGate
