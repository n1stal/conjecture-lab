module
public import PureStep

@[expose] public section
noncomputable section
namespace PurePrefactor
open scoped BigOperators
open Finset
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false

/-- A genuine finite local adaptive policy. Each fresh copy is measured
at the node determined by past *classical* outcomes, with no retained
quantum state. Outcome counts and auxiliary measurement dimensions
may differ at every history. The index is the actual unnormalized
posterior at that node. -/
inductive Plan {m:ℕ}(Γ:Gram m):(n:ℕ)→Prior m→Type
  | done (p:Prior m):Plan Γ 0 p
  | branch {n:ℕ}{p:Prior m}(M:WeightedStep Γ p)
      (next:∀ y:Fin M.outcomes,Plan Γ n (posterior M y)):Plan Γ (n+1) p

variable {m:ℕ}{Γ:Gram m}

def total (φ:Prior m→ℝ):{n:ℕ}→{p:Prior m}→Plan Γ n p→ℝ
  | _,_,.done p=>φ p
  | _,_,.branch M Q=>∑y:Fin M.outcomes,total φ (Q y)

def layer (φ:Prior m→ℝ):{N:ℕ}→{p:Prior m}→Plan Γ N p→ℕ→ℝ
  | _,_,.done p,_=>φ p
  | _,p,.branch _ _,0=>φ p
  | _,_,.branch M Q,k+1=>∑y:Fin M.outcomes,layer φ (Q y) k

@[simp] lemma layer_zero {N:ℕ}{p:Prior m}(P:Plan Γ N p)(φ:Prior m→ℝ):
    layer φ P 0=φ p := by cases P <;> rfl

lemma layer_terminal {N:ℕ}{p:Prior m}(P:Plan Γ N p)(φ:Prior m→ℝ):
    layer φ P N=total φ P := by
  induction P with
  | done p=>rfl
  | branch M Q ih=>simp [layer,total,ih]

lemma total_mono {N:ℕ}{p:Prior m}(P:Plan Γ N p)(hp:PositivePrior p)
    {φ ψ:Prior m→ℝ}(h:∀q,PositivePrior q→φ q≤ψ q):
    total φ P≤total ψ P := by
  induction P with
  | done q=>exact h q hp
  | branch M Q ih=>
    change (∑y,total φ (Q y))≤∑y,total ψ (Q y)
    exact sum_le_sum fun y _=>ih y (posterior_nonneg M y)

lemma total_nonneg {N:ℕ}{p:Prior m}(P:Plan Γ N p)(hp:PositivePrior p)
    {φ:Prior m→ℝ}(h:∀q,PositivePrior q→0≤φ q):0≤total φ P := by
  induction P with
  | done q=>exact h q hp
  | branch M Q ih=>exact sum_nonneg (fun y _=>ih y (posterior_nonneg M y))

lemma total_zero {N:ℕ}{p:Prior m}(P:Plan Γ N p):total (fun _=>0) P=0 := by
  induction P with
  | done q=>rfl
  | branch M Q ih=>simp [total,ih]

lemma total_add {N:ℕ}{p:Prior m}(P:Plan Γ N p)(φ ψ:Prior m→ℝ):
    total (fun q=>φ q+ψ q) P=total φ P+total ψ P := by
  induction P with
  | done q=>rfl
  | branch M Q ih=>simp [total,ih,sum_add_distrib]

lemma total_sub {N:ℕ}{p:Prior m}(P:Plan Γ N p)(φ ψ:Prior m→ℝ):
    total (fun q=>φ q-ψ q) P=total φ P-total ψ P := by
  induction P with
  | done q=>rfl
  | branch M Q ih=>simp [total,ih,sum_sub_distrib]

lemma total_scale {N:ℕ}{p:Prior m}(P:Plan Γ N p)(a:ℝ)(φ:Prior m→ℝ):
    total (fun q=>a*φ q) P=a*total φ P := by
  induction P with
  | done q=>rfl
  | branch M Q ih=>simp [total,ih,mul_sum]

lemma total_sum {N:ℕ}{p:Prior m}(P:Plan Γ N p){ι:Type*}[Fintype ι]
    (φ:ι→Prior m→ℝ):
    total (fun q=>∑i,φ i q) P=∑i,total (φ i) P := by
  induction P with
  | done q=>rfl
  | branch M Q ih=>
    simp only [total,ih]
    rw [sum_comm]

lemma total_label {N:ℕ}{p:Prior m}(P:Plan Γ N p)(hp:PositivePrior p)(hg:unitGram Γ)(i:Fin m):
    total (fun q=>q i) P=p i := by
  induction P with
  | done q=>rfl
  | branch M Q ih=>
    simp only [total]
    have he(y:Fin M.outcomes):total (fun q=>q i) (Q y)=posterior M y i:=
      ih y (posterior_nonneg M y)
    simp_rw [he]
    exact posterior_label_mass M hp hg i

lemma total_mass {N:ℕ}{p:Prior m}(P:Plan Γ N p)(hp:PositivePrior p)(hg:unitGram Γ):
    total mass P=mass p := by
  unfold mass
  rw [total_sum]
  exact sum_congr rfl (fun i _=>total_label P hp hg i)

/-- Every finite prefix is itself a literal local policy; its
aggregate costs agree simultaneously for all terminal functions. -/
theorem prefix_exists {N:ℕ}{p:Prior m}(P:Plan Γ N p)(k:ℕ)(hk:k≤N):
    ∃ Q:Plan Γ k p,∀φ:Prior m→ℝ,total φ Q=layer φ P k := by
  classical
  induction P generalizing k with
  | done q=>
    have he:k=0:=by omega
    subst k
    exact ⟨.done q,fun _=>rfl⟩
  | @branch n q M Q ih=>
    cases k with
    | zero=>exact ⟨.done q,fun _=>rfl⟩
    | succ k=>
      have hkn:k≤n:=by omega
      choose Q' hQ' using fun y:Fin M.outcomes=>ih y k hkn
      refine ⟨Plan.branch M Q',?_⟩
      intro φ
      simp only [total,layer]
      apply sum_congr rfl
      intro y _
      exact hQ' y φ

lemma layer_nonneg {N:ℕ}{p:Prior m}(P:Plan Γ N p)(hp:PositivePrior p)
    (k:ℕ)(hk:k≤N){φ:Prior m→ℝ}(h:∀q,PositivePrior q→0≤φ q):
    0≤layer φ P k := by
  obtain ⟨Q,hQ⟩:=prefix_exists P k hk
  rw [←hQ]
  exact total_nonneg Q hp h

lemma layer_compare {N:ℕ}{p:Prior m}(P:Plan Γ N p)(hp:PositivePrior p)(k:ℕ)(hk:k≤N)
    {φ ψ:Prior m→ℝ}(h:∀q,PositivePrior q→φ q≤ψ q):
    layer φ P k≤layer ψ P k := by
  obtain ⟨Q,hQ⟩:=prefix_exists P k hk
  rw [←hQ,←hQ]
  exact total_mono Q hp h

lemma layer_one_step {N:ℕ}{p:Prior m}(P:Plan Γ N p)(hp:PositivePrior p)
    (k:ℕ)(hk:k<N)(φ:Prior m→ℝ)(a:ℝ)
    (h:∀q,PositivePrior q→∀M:WeightedStep Γ q,
      a*φ q≤∑y:Fin M.outcomes,φ (posterior M y)):
    a*layer φ P k≤layer φ P (k+1) := by
  induction P generalizing k with
  | done q=>omega
  | @branch n q M Q ih=>
    cases k with
    | zero=>
      simp only [layer,layer_zero]
      exact h q hp M
    | succ k=>
      simp only [layer,mul_sum]
      apply sum_le_sum
      intro y _
      exact ih y (posterior_nonneg M y) k (by omega)

lemma layer_C_step {N:ℕ}{p:Prior m}(P:Plan Γ N p)(hp:PositivePrior p)
    (k:ℕ)(hk:k<N){r:ℝ}(hr:0≤r)(hg:unitGram Γ)
    (hov:∀i j:Fin m,i≠j→‖Γ i j‖=r):
    r^2*layer C P k≤layer C P (k+1) :=
  layer_one_step P hp k hk C (r^2) (fun q hq M=>all_pairs_step M hq hg hr hov)

lemma layer_G_step {N:ℕ}{p:Prior m}(P:Plan Γ N p)(hp:PositivePrior p)
    (k:ℕ)(hk:k<N){r lam c:ℝ}(hr:0≤r)(hc:0≤c)(hg:unitGram Γ)
    (hov:∀i j:Fin m,i≠j→‖Γ i j‖=r)
    (hscalar:∀u v:ℝ,0≤u→u≤1/2→0≤v→v≤1/2→v^4≤lam*u^4+c*(v-r*u)^2):
    layer G P (k+1)≤lam*layer G P k+
      c*(layer C P (k+1)-r^2*layer C P k) := by
  induction P generalizing k with
  | done q=>omega
  | @branch n q M Q ih=>
    cases k with
    | zero=>
      simp only [layer,layer_zero]
      exact all_pairs_fourth_step M hp hg hr hc hov hscalar
    | succ k=>
      simp only [layer]
      have H:(∑y:Fin M.outcomes,layer G (Q y) (k+1))≤
          ∑y:Fin M.outcomes,(lam*layer G (Q y) k+
            c*(layer C (Q y) (k+1)-r^2*layer C (Q y) k)) :=
        sum_le_sum (fun y _=>ih y (posterior_nonneg M y) k (by omega))
      simpa only [sum_add_distrib,←mul_sum,sum_sub_distrib] using H

variable [NeZero m]

lemma layer_T_step {N:ℕ}{p:Prior m}{r:ℝ}(P:Plan (negativeGram m r) N p)(hp:PositivePrior p)
    (k:ℕ)(hk:k<N)(hr:0≤r):
    r^2*layer T P k≤layer T P (k+1) :=
  layer_one_step P hp k hk T (r^2) (fun q hq M=>negative_T_step hr M hq)

-- The exact first-step strengthening propagates through an arbitrary
-- genuinely adaptive finite policy.
theorem uniform_plan_T_lower {N:ℕ}{r:ℝ}(P:Plan (negativeGram m r) N (uniformPrior m))
    (hN:0<N)(hr:0≤r):
    r^(2*N)*target m≤total T P := by
  have hfirst:r^2*target m≤layer T P 1:=by
    cases P with
    | done p=>omega
    | branch M Q=>
      simp only [layer,layer_zero]
      exact uniform_first_T hr M
  have hiter : ∀ k : ℕ, 1 ≤ k → k ≤ N → r ^ (2*k) * target m ≤ layer T P k := by
    intro k
    induction k with
    | zero=>omega
    | succ k ih=>
      intro hk hkN
      by_cases h0:k=0
      · subst k;simpa using hfirst
      · have H:=ih (by omega) (by omega)
        have H2:=mul_le_mul_of_nonneg_left H (sq_nonneg r)
        calc
          _=r^2*(r^(2*k)*target m):=by rw [show 2*(k+1)=2*k+2 by omega,pow_add];ring
          _≤r^2*layer T P k:=H2
          _≤layer T P (k+1):=layer_T_step P (uniform_nonneg _) k (by omega) hr
  rw [←layer_terminal P T]
  exact hiter N hN le_rfl

lemma plan_T_terminal_bound {N:ℕ}{p:Prior m}(P:Plan Γ N p)(hp:PositivePrior p)
    {δ:ℝ}(hd:0<δ):
    total T P≤(1+4*δ*(m:ℝ))*total C P+(4+2*δ⁻¹^3)*total G P := by
  have H:=total_mono P hp (fun q hq=>terminal_T_bound hq hd)
  rw [total_add,total_scale,total_scale] at H
  exact H

lemma plan_map_terminal_bound {N:ℕ}{p:Prior m}(P:Plan Γ N p)(hp:PositivePrior p):
    total mapError P≤total C P+4*total G P := by
  have H:=total_mono P hp (fun q hq=>map_le_C_fourG hq)
  rw [total_add,total_scale] at H
  exact H

#print axioms prefix_exists
#print axioms layer_G_step
#print axioms uniform_plan_T_lower
#print axioms plan_T_terminal_bound
end PurePrefactor
end

