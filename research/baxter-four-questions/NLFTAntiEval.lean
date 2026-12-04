module
public import NLFTCircle
public import NLFTQuadratic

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

/-- Exterior analytic evaluation in the coordinate w=1/z. For
nonpositive Laurent support this is the actual analytic polynomial, also
at w=0 (the point infinity in the exterior disk). -/
def antiEval (p:Laurent)(w:ℂ):ℂ :=
  ∑ k ∈ supp p,coef p k*w^(-k).toNat

def antiEvalAdd (w:ℂ):Laurent→+ℂ where
  toFun p:=antiEval p w
  map_zero' := by simp [antiEval]
  map_add' p q := by
    change (p.coeff+q.coeff).sum (fun i c=>c*w^(-i).toNat)=
      p.coeff.sum (fun i c=>c*w^(-i).toNat)+q.coeff.sum (fun i c=>c*w^(-i).toNat)
    classical
    exact Finsupp.sum_add_index' (h:=fun (i:ℤ) (c:ℂ)=>c*w^(-i).toNat) (by simp) (by intro i a b;ring)

@[simp] lemma antiEval_zero (w:ℂ):antiEval 0 w=0:=map_zero (antiEvalAdd w)
@[simp] lemma antiEval_add (p q:Laurent)(w:ℂ):
    antiEval (p+q) w=antiEval p w+antiEval q w:=map_add (antiEvalAdd w) _ _
@[simp] lemma antiEval_neg (p:Laurent)(w:ℂ):
    antiEval (-p) w= -(antiEval p w):=map_neg (antiEvalAdd w) _
@[simp] lemma antiEval_sub (p q:Laurent)(w:ℂ):
    antiEval (p-q) w=antiEval p w-antiEval q w:=map_sub (antiEvalAdd w) _ _

lemma antiEval_sum {ι:Type*}(S:Finset ι)(f:ι→Laurent)(w:ℂ):
    antiEval (∑ i ∈ S,f i) w=∑ i ∈ S,antiEval (f i) w:=map_sum (antiEvalAdd w) _ _

@[simp] lemma antiEval_mono (k:ℤ)(c w:ℂ):
    antiEval (mono k c) w=c*w^(-k).toNat := by
  change (Finsupp.single k c).sum (fun i a=>a*w^(-i).toNat)=_
  rw [Finsupp.sum_single_index]
  simp

@[simp] lemma antiEval_scalar (c w:ℂ):antiEval (scalar c) w=c:=by simp [scalar]
@[simp] lemma antiEval_one (w:ℂ):antiEval 1 w=1:=by rw [←scalar_one,antiEval_scalar]

/-- True multiplicativity on exterior analytic polynomials, not on
arbitrary Laurent polynomials across the origin. -/
lemma antiEval_mul (p q:Laurent)(w:ℂ)(hp:HasSupport p (fun j=>j≤0))
    (hq:HasSupport q (fun j=>j≤0)):
    antiEval (p*q) w=antiEval p w*antiEval q w := by
  rw [mul_expand,antiEval_sum]
  simp_rw [antiEval_sum,antiEval_mono]
  unfold antiEval
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have h: (-(i+j)).toNat=(-i).toNat+(-j).toNat:=by have :=hp i hi;have :=hq j hj;omega
  rw [h,pow_add]
  ring

@[simp] lemma antiEval_scalar_mul (c:ℂ)(p:Laurent)(w:ℂ):
    antiEval (scalar c*p) w=c*antiEval p w := by
  rw [←mono_sum p,Finset.mul_sum,antiEval_sum,antiEval_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [scalar,mono_mul_mono,zero_add,antiEval_mono,antiEval_mono,mul_assoc]

lemma antiEval_shift (p:Laurent)(n:ℕ)(w:ℂ)
    (hp:HasSupport p (fun j=>j≤0)):
    antiEval (shift (-(n:ℤ)) p) w=w^n*antiEval p w := by
  unfold shift
  rw [antiEval_mul _ _ _ (support_mono _ _ _ (by omega)) hp,antiEval_mono]
  simp

lemma antiEval_norm_le (p:Laurent)(w:ℂ)(hw:‖w‖≤1):‖antiEval p w‖≤Wnorm p := by
  unfold antiEval Wnorm
  refine (norm_sum_le _ _).trans ?_
  apply Finset.sum_le_sum
  intro i hi
  rw [norm_mul,norm_pow]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hw)

lemma antiEval_one_eval (p:Laurent):
    antiEval p 1=evalL p 1 one_ne_zero := by
  rw [eval_expand]
  simp [antiEval]

lemma antiEval_at_zero (p:Laurent)(hp:HasSupport p (fun j=>j≤0)):
    antiEval p 0=coef p 0 := by
  classical
  unfold antiEval
  rw [Finset.sum_eq_single 0]
  · simp
  · intro j hj hne
    have hneg:=hp j hj
    have hn:(-j).toNat≠0:=by omega
    rw [zero_pow hn,mul_zero]
  · intro h
    rw [coef_eq_zero_of_notMem h,zero_mul]

lemma antiEval_inv (p:Laurent)(w:ℂ)(hw:w≠0)
    (hp:HasSupport p (fun j=>j≤0)):
    antiEval p w=evalL p w⁻¹ (inv_ne_zero hw) := by
  rw [eval_expand]
  unfold antiEval
  apply Finset.sum_congr rfl
  intro j hj
  rw [inv_zpow']
  have he:(((-j).toNat:ℕ):ℤ)= -j:=by have :=hp j hj;omega
  have hpow:w^(-j).toNat=w^(-j):=by
    calc
      _ = w^(((-j).toNat:ℕ):ℤ):=by rw [zpow_natCast]
      _ = _:=congrArg (fun i:ℤ=>w^i) he
  rw [hpow]

/-- Literal finite exterior outerness hypothesis: an analytic finite
polynomial has no zero on the closed disk in reciprocal coordinate and
has the positive normalization at infinity. This stronger zero-free
condition implies Hardy outerness (and avoids any boundary-zero issue). -/
def FiniteOuter (a:Laurent):Prop :=
  HasSupport a (fun j=>j≤0) ∧ (∃ a0:ℝ,0<a0 ∧ coef a 0=(a0:ℂ)) ∧
    ∀ w:ℂ,‖w‖≤1→antiEval a w≠0

theorem positive_exterior_outer (a:Laurent)(hp:HasSupport a (fun j=>j≤0))
    (h0:∃ a0:ℝ,0<a0 ∧ coef a 0=(a0:ℂ))
    (h:∀ w:ℂ,‖w‖≤1→0<(antiEval a w).re):FiniteOuter a := by
  refine ⟨hp,h0,?_⟩
  intro w hw hz
  have H:=h w hw
  rw [hz,Complex.zero_re] at H
  exact (lt_irrefl 0 H)

#print axioms antiEval_mul
#print axioms antiEval_inv
#print axioms positive_exterior_outer
end BaxterNLFT
end
