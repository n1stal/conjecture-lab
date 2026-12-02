module
public import ParityCircuit
public import BatchAsymptotic
@[expose] public section
open scoped BigOperators
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
namespace NoAncilla
noncomputable section
open QuantumGate

theorem expPhase_add (a b : ℝ) : expPhase (a+b)=expPhase a * expPhase b := by
  simp [expPhase,add_mul,Complex.exp_add]

theorem expPhase_sum {W : Type} (S : Finset W) (c : W→ℝ) :
    expPhase (∑ w∈S,c w)=∏ w∈S,expPhase (c w) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [expPhase]
  | @insert w S hw ih =>
    rw [Finset.sum_insert hw,Finset.prod_insert hw,expPhase_add,ih]

theorem phase_product_circuit (n : ℕ) (hn : 0<n) (c : StateFactor.Bits n→ℝ) (S : Finset (StateFactor.Bits n)) :
    ∃ gs : List (Gate (Fin n)), (∀ g∈gs,g.valid) ∧ ∀ p : State (Fin n),
      eval gs p = fun x => (∏ q∈S,expPhase (c q * walsh q x))*p x := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨[],by simp,by intro p; simp [eval]⟩
  | @insert q S hq ih =>
    obtain ⟨gs,hv,he⟩ := walsh_phase_circuit n hn q (c q)
    obtain ⟨hs,hv',he'⟩ := ih
    refine ⟨gs++hs,?_,?_⟩
    · intro g hg
      rcases List.mem_append.mp hg with h|h
      · exact hv g h
      · exact hv' g h
    · intro p
      rw [eval_append,he,he']
      funext x
      rw [Finset.prod_insert hq]
      ring

theorem arbitrary_diagonal (n : ℕ) (hn : 0<n) (f : StateFactor.Bits n→ℂ)
    (hf : ∀ x, Complex.normSq (f x)=1) :
    ∃ gs : List (Gate (Fin n)), (∀ g∈gs,g.valid) ∧ ∀ p : State (Fin n),
      eval gs p = fun x => f x * p x := by
  obtain ⟨c,hc⟩ := walsh_expansion n (fun x => Complex.arg (f x))
  obtain ⟨gs,hv,he⟩ := phase_product_circuit n hn c Finset.univ
  refine ⟨gs,hv,?_⟩
  intro p
  rw [he]
  funext x
  rw [← expPhase_sum,← hc]
  have hnorm : ‖f x‖=1 := by
    have h := hf x
    rw [Complex.normSq_eq_norm_sq] at h
    nlinarith [norm_nonneg (f x)]
  have h := Complex.norm_mul_exp_arg_mul_I (f x)
  rw [hnorm] at h
  simpa [expPhase] using congrArg (fun z : ℂ => z * p x) h

theorem compile_single_op (n : ℕ) (hn : 0<n) (op : StateFactor.Op n) (h : op.valid) :
    ∃ gs : List (Gate (Fin n)), (∀ g∈gs,g.valid) ∧ ∀ p : State (Fin n),
      eval gs p = op.eval p := by
  cases op with
  | diag f => exact arbitrary_diagonal n hn f h
  | one i U => exact ⟨[.one i U],by intro g hg; have := List.mem_singleton.mp hg; subst g; exact h,fun _ => rfl⟩

theorem compile_single_ops (n : ℕ) (hn : 0<n) (ops : List (StateFactor.Op n))
    (h : ∀ op∈ops,op.valid) :
    ∃ gs : List (Gate (Fin n)), (∀ g∈gs,g.valid) ∧ ∀ p : State (Fin n),
      eval gs p = StateFactor.eval ops p := by
  induction ops with
  | nil => exact ⟨[],by simp,fun _ => rfl⟩
  | cons op tail ih =>
    obtain ⟨gs,hv,he⟩ := compile_single_op n hn op (h op (by simp))
    obtain ⟨hs,hv',he'⟩ := ih (fun o ho => h o (by simp [ho]))
    refine ⟨gs++hs,?_,?_⟩
    · intro g hg
      rcases List.mem_append.mp hg with hg|hg
      · exact hv g hg
      · exact hv' g hg
    · intro p
      rw [eval_append,he,he']
      rfl

def BarePrep {W : Type} (ψ : State W) (c : ℕ) : Prop := by
  classical
  exact ∃ gs : List (Gate W), (∀ g∈gs,g.valid) ∧ cost gs≤c ∧ eval gs zeroBasis=ψ

theorem bare_prep_single (n : ℕ) (hn : 0<n) (ψ : StateFactor.State n)
    (h : ∑ x, ‖ψ x‖^2=1) : ∃ c, BarePrep ψ c := by
  obtain ⟨ops,hv,hl,hd,he⟩ := StateFactor.exact_state_factorization n ψ h
  obtain ⟨gs,hv',he'⟩ := compile_single_ops n hn ops hv
  refine ⟨cost gs,gs,hv',le_rfl,?_⟩
  classical
  have hz : (zeroBasis : State (Fin n)) = StateFactor.zeroState n := by
    funext x
    by_cases hx : x=(fun _=>false) <;> simp [zeroBasis,StateFactor.zeroState,hx]
  have heq : eval gs (zeroBasis : State (Fin n)) = ψ := by rw [hz,he',he]
  convert heq using 1 <;> congr <;> exact Subsingleton.elim _ _

#print axioms arbitrary_diagonal
#print axioms bare_prep_single
end
end NoAncilla
