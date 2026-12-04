module
public import BaxterCentralAnalytic

@[expose] public section
noncomputable section
namespace BaxterNLFT
open scoped BigOperators
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false

lemma scalar_sum {ι:Type*}(S:Finset ι)(f:ι→ℂ):
    scalar (∑ i ∈ S,f i)=∑ i ∈ S,scalar (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih => rw [Finset.sum_insert hi,scalar_add,ih,Finset.sum_insert hi]

lemma eval_one_coef_sum (P:Laurent):evalL P 1 one_ne_zero=∑ k ∈ supp P,coef P k := by
  rw [eval_expand]
  simp

lemma mul_as_shift_sum (P V:Laurent):
    P*V=∑ k ∈ supp P,scalar (coef P k)*shift k V := by
  calc
    _ = (∑ k ∈ supp P,mono k (coef P k))*V := congrArg (fun x=>x*V) (mono_sum P).symm
    _ = _ := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k hk
      have he:scalar (coef P k)*mono k 1=mono k (coef P k):=by simp [scalar]
      unfold shift
      rw [←mul_assoc,he]

lemma grid_shift_identity (P V:Laurent):
    P*V-scalar (evalL P 1 one_ne_zero)*V=
      ∑ k ∈ supp P,scalar (coef P k)*(shift k V-V) := by
  rw [mul_as_shift_sum P V,eval_one_coef_sum,scalar_sum,Finset.sum_mul,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  ring

lemma gridSupport_reflect {p L:ℕ}{P:Laurent}(h:GridSupport p L P):
    GridSupport p L (reflect P) := by
  intro k hk
  obtain ⟨j,hj,habs⟩:=support_reflect h k hk
  refine ⟨-j,?_,by simpa using habs⟩
  linarith [show (-j)*(p:ℤ)= -(j*(p:ℤ)) by ring]

lemma gridSupport_sub {p L:ℕ}{P Q:Laurent}(hp:GridSupport p L P)(hq:GridSupport p L Q):
    GridSupport p L (P-Q):=support_sub hp hq

/-- All central grid multipliers collapse to their value at 1 on the
linear repeated packet, with an exact absolute coefficient-norm error. -/
theorem grid_collapse (p L:ℕ)(P V:Laurent)(S:ℝ)(hP:GridSupport p L P)
    (hV:∀ j:ℤ,j.natAbs≤L→Wnorm (shift (j*(p:ℤ)) V-V)≤S):
    Wnorm (P*V-scalar (evalL P 1 one_ne_zero)*V)≤Wnorm P*S := by
  rw [grid_shift_identity]
  refine (Wnorm_sum _ _).trans ?_
  rw [show Wnorm P=∑ k ∈ supp P,‖coef P k‖ from rfl,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro k hk
  obtain ⟨j,rfl,hj⟩:=hP k hk
  exact (Wnorm_scalar_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hV j hj) (norm_nonneg _))

/-- The same collapse estimate when the genuine nonlinear packet differs
from its true linear part by a certified error. -/
theorem grid_packet_bound (p L:ℕ)(P V b:Laurent)(E S M:ℝ)
    (hP:GridSupport p L P)(hV:∀ j:ℤ,j.natAbs≤L→Wnorm (shift (j*(p:ℤ)) V-V)≤S)
    (hb:Wnorm (b-V)≤E)(hM:Wnorm V≤M):
    Wnorm (P*b)≤Wnorm P*(E+S)+‖evalL P 1 one_ne_zero‖*M := by
  let z:=evalL P 1 one_ne_zero
  have he:P*b=(P*(b-V)+(P*V-scalar z*V))+scalar z*V:=by ring
  rw [he]
  refine (Wnorm_add _ _).trans ((add_le_add (Wnorm_add _ _) le_rfl).trans ?_)
  have h₁:Wnorm (P*(b-V))≤Wnorm P*E := (Wnorm_mul _ _).trans (mul_le_mul_of_nonneg_left hb (Wnorm_nonneg _))
  have h₂:Wnorm (P*V-scalar z*V)≤Wnorm P*S:=grid_collapse p L P V S hP hV
  have h₃:Wnorm (scalar z*V)≤‖z‖*M:=(Wnorm_scalar_mul_le _ _).trans (mul_le_mul_of_nonneg_left hM (norm_nonneg _))
  exact (add_le_add (add_le_add h₁ h₂) h₃).trans_eq (by ring)

theorem grid_packet_reflect_bound (p L:ℕ)(P V b:Laurent)(E S M:ℝ)
    (hP:GridSupport p L P)(hV:∀ j:ℤ,j.natAbs≤L→Wnorm (shift (j*(p:ℤ)) V-V)≤S)
    (hb:Wnorm (b-V)≤E)(hM:Wnorm V≤M):
    Wnorm (P*reflect b)≤Wnorm P*(E+S)+‖evalL P 1 one_ne_zero‖*M := by
  have h:=grid_packet_bound p L (reflect P) V b E S M (gridSupport_reflect hP) hV hb hM
  rw [Wnorm_reflect,eval_reflect P 1 (by simp),norm_star] at h
  rw [←Wnorm_reflect (P*reflect b),reflect_mul,reflect_reflect]
  exact h

#print axioms grid_collapse
#print axioms grid_packet_bound
#print axioms grid_packet_reflect_bound
end BaxterNLFT
end
