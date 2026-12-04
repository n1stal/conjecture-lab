module
public import PureActualSolution

@[expose] public section
noncomputable section
namespace PurePrefactor
open scoped BigOperators
open Finset
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

/-- Phase-free aggregate pair-affinity potential, including zero mass. -/
def U {m:ℕ}(p:Prior m):ℝ := (B p)^2/mass p

lemma U_nonneg {m:ℕ}{p:Prior m}(hp:PositivePrior p):0≤U p := by
  exact div_nonneg (sq_nonneg _) (mass_nonneg hp)

lemma label_le_mass {m:ℕ}{p:Prior m}(hp:PositivePrior p)(i:Fin m):p i≤mass p :=
  single_le_sum (fun k _=>hp k) (mem_univ i)

lemma B_mass_bound {m:ℕ}{p:Prior m}(hp:PositivePrior p):B p≤(m:ℝ)^2*mass p := by
  have h:B p≤pairTotal (m:=m) (fun _ _=>mass p):=by
    unfold B
    apply pairTotal_mono
    intro i j _
    have h1:=sqrt_pair_le_half (hp i) (hp j)
    linarith [label_le_mass hp i,label_le_mass hp j]
  rw [pairTotal_const] at h
  have hm:((m-1:ℕ):ℝ)≤(m:ℝ):=by exact_mod_cast Nat.sub_le m 1
  have hM:=mass_nonneg hp
  have h2:=mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hm (show 0≤(m:ℝ) by positivity)) hM
  have h3:0≤(m:ℝ)^2*mass p:=by positivity
  nlinarith only [h,h2,h3]

variable {m:ℕ}[NeZero m]

def minorRootSum (p:Prior m):ℝ :=
  ∑i∈(univ:Finset (Fin m)).erase (winner p),
    ∑j∈(univ:Finset (Fin m)).erase (winner p),
      if i≠j then Real.sqrt (p i)*Real.sqrt (p j) else 0

lemma minorRootSum_nonneg (p:Prior m):0≤minorRootSum p := by
  unfold minorRootSum
  apply sum_nonneg
  intro i _
  apply sum_nonneg
  intro j _
  split_ifs <;> positivity

lemma B_split_roots (p:Prior m):
    B p=topRoot p*restRoot p+minorRootSum p/2 := by
  unfold B
  rw [pairTotal_split _ (winner p) (fun _ _=>mul_comm _ _)]
  unfold topRoot restRoot minorRootSum
  rw [mul_sum]

lemma U_le_rest_minor {p:Prior m}(hp:PositivePrior p):
    U p≤restRoot p^2+(m:ℝ)^2*minorRootSum p := by
  by_cases hM:mass p=0
  · simp only [U,hM,div_zero]
    exact add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (minorRootSum_nonneg p))
  have hMpos:0<mass p:=lt_of_le_of_ne (mass_nonneg hp) (Ne.symm hM)
  let a:=topRoot p
  let b:=restRoot p
  let X:=minorRootSum p/2
  have ha:0≤a:=topRoot_nonneg _
  have hb:0≤b:=restRoot_nonneg _
  have hX:0≤X:=div_nonneg (minorRootSum_nonneg p) (by norm_num)
  have hB:B p=a*b+X:=B_split_roots p
  have hBM:=B_mass_bound hp
  have hab:a*b≤B p:=by linarith
  have hsum:B p+a*b≤2*(m:ℝ)^2*mass p:=by linarith
  have hprod:=mul_le_mul_of_nonneg_left hsum hX
  have hsq:=mul_le_mul_of_nonneg_right (topRoot_le_mass hp) (sq_nonneg b)
  change a^2*b^2≤mass p*b^2 at hsq
  have hidentity:(B p)^2=(a*b)^2+X*(B p+a*b):=by rw [hB];ring
  unfold U
  apply (div_le_iff₀ hMpos).mpr
  dsimp [X] at hprod hidentity
  change (B p)^2≤(b^2+(m:ℝ)^2*minorRootSum p)*mass p
  nlinarith only [hprod,hsq,hidentity]

/-- Exact terminal comparison, with arbitrary small loss on C. -/
theorem terminal_U_bound {p:Prior m}(hp:PositivePrior p){δ:ℝ}(hd:0<δ):
    U p≤(1+4*δ*(m:ℝ)*(1+(m:ℝ)^2))*C p+
      (4+2*δ⁻¹^3*(1+(m:ℝ)^2))*G p := by
  have h0:=U_le_rest_minor hp
  have h1:=rest_square_eq hp
  change restRoot p^2=mapError p+minorRootSum p at h1
  rw [h1] at h0
  have h2:=minor_cross_bound hp hd
  change minorRootSum p≤2*δ*(m:ℝ)*mapError p+2*δ⁻¹^3*G p at h2
  have h3:=mul_le_mul_of_nonneg_left h2 (show 0≤1+(m:ℝ)^2 by positivity)
  have h4:=map_le_C_fourG hp
  have h5:=mul_le_mul_of_nonneg_left (map_le_two_C hp)
    (show 0≤2*δ*(m:ℝ)*(1+(m:ℝ)^2) by positivity)
  nlinarith only [h0,h3,h4,h5]

section Step
variable {Γ:Gram m}{p:Prior m}

theorem B_step (M:WeightedStep Γ p){r:ℝ}(hr:0≤r)
    (hov:∀i j:Fin m,i≠j→‖Γ i j‖=r):
    r*B p≤∑y:Fin M.outcomes,B (posterior M y) := by
  unfold B
  rw [←pairTotal_sum,←pairTotal_smul]
  apply pairTotal_mono
  intro i j hij
  have h:=posterior_fidelity M i j
  rw [hov i j hij] at h
  convert h using 1 <;> ring

theorem U_step (M:WeightedStep Γ p)(hp:PositivePrior p)(hg:unitGram Γ)
    {r:ℝ}(hr:0≤r)(hov:∀i j:Fin m,i≠j→‖Γ i j‖=r):
    r^2*U p≤∑y:Fin M.outcomes,U (posterior M y) := by
  by_cases hm:mass p=0
  · simp only [U,hm,div_zero,mul_zero]
    exact sum_nonneg fun y _=>U_nonneg (posterior_nonneg M y)
  have hm0:0<mass p:=lt_of_le_of_ne (mass_nonneg hp) (Ne.symm hm)
  have hz(y:Fin M.outcomes)(hy:mass (posterior M y)=0):B (posterior M y)=0:=by
    have h:=B_mass_bound (posterior_nonneg M y)
    rw [hy,mul_zero] at h
    exact le_antisymm h (B_nonneg _)
  have H:=weighted_square_Cauchy
    (fun y:Fin M.outcomes=>mass (posterior M y))
    (fun y=>B (posterior M y))
    (fun y=>mass_nonneg (posterior_nonneg M y)) hz
  rw [posterior_mass M hp hg] at H
  change (∑y:Fin M.outcomes,B (posterior M y))^2≤
    mass p*(∑y:Fin M.outcomes,U (posterior M y)) at H
  have hsq:=pow_le_pow_left₀ (mul_nonneg hr (B_nonneg p)) (B_step M hr hov) 2
  unfold U at H ⊢
  rw [mul_pow] at hsq
  rw [←mul_div_assoc]
  apply (div_le_iff₀ hm0).mpr
  nlinarith only [H,hsq]

theorem plan_U_lower {N:ℕ}(P:Plan Γ N p)(hp:PositivePrior p)(hg:unitGram Γ)
    {r:ℝ}(hr:0≤r)(hov:∀i j:Fin m,i≠j→‖Γ i j‖=r):
    r^(2*N)*U p≤total U P := by
  induction P with
  | done q=>simp [total]
  | @branch n q M Q ih=>
    simp only [total]
    calc
      _=r^(2*n)*(r^2*U q):=by rw [show 2*(n+1)=2*n+2 by omega,pow_add];ring
      _≤r^(2*n)*(∑y:Fin M.outcomes,U (posterior M y)):=
        mul_le_mul_of_nonneg_left (U_step M hp hg hr hov) (pow_nonneg hr _)
      _=∑y:Fin M.outcomes,r^(2*n)*U (posterior M y):=by rw [mul_sum]
      _≤_:=sum_le_sum fun y _=>ih y (posterior_nonneg M y)

lemma uniform_U (m:ℕ)[NeZero m]:U (uniformPrior m)=target m := by
  unfold U target
  rw [uniform_mass,uniform_B,div_one]
  ring

theorem plan_U_terminal_bound {N:ℕ}(P:Plan Γ N p)(hp:PositivePrior p)
    {δ:ℝ}(hd:0<δ):
    total U P≤(1+4*δ*(m:ℝ)*(1+(m:ℝ)^2))*total C P+
      (4+2*δ⁻¹^3*(1+(m:ℝ)^2))*total G P := by
  have H:=total_mono P hp (fun q hq=>terminal_U_bound hq hd)
  rw [total_add,total_scale,total_scale] at H
  exact H

end Step
#print axioms terminal_U_bound
#print axioms U_step
#print axioms plan_U_lower
end PurePrefactor
end

