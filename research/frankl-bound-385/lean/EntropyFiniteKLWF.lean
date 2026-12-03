import EntropyLatentBudgetWF
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
namespace FranklEntropy
attribute [local instance] Classical.propDecidable
variable {A B:Type*} [Fintype A] [Fintype B]

/-- Relative entropy of finite laws, used only when absolute continuity holds. -/
def KL (P Q:Law A):ℝ := ∑ a,P.mass a*(Real.log (P.mass a)-Real.log (Q.mass a))

def AbsC (P Q:Law A):Prop := ∀ a,Q.mass a=0→P.mass a=0

theorem kl_term_lower {x y:ℝ} (hx:0≤x) (hy:0≤y) (hac:y=0→x=0):
    x-y≤x*(Real.log x-Real.log y):=by
  by_cases hx0:x=0
  · simpa [hx0] using (neg_nonpos.mpr hy)
  · have hx':0<x:=lt_of_le_of_ne hx (Ne.symm hx0)
    have hy':0<y:=lt_of_le_of_ne hy (fun he=>hx0 (hac he.symm))
    have h:=Real.log_le_sub_one_of_pos (div_pos hy' hx')
    rw [Real.log_div hy'.ne' hx'.ne'] at h
    have hm:=mul_le_mul_of_nonneg_left h hx
    have hcan:x*(y/x-1)=y-x:=by field_simp
    rw [hcan] at hm
    linarith

theorem KL_nonneg (P Q:Law A) (h:AbsC P Q):0≤KL P Q:=by
  have hh:=Finset.sum_le_sum (s:=Finset.univ) (fun a _=>kl_term_lower (P.nonneg a) (Q.nonneg a) (h a))
  rw [Finset.sum_sub_distrib,P.total,Q.total,sub_self] at hh
  exact hh

/-- Binary divergence in the cross-entropy expression, with valid boundary values
when p=q=0 or p=q=1. -/
def binKL (p q:ℝ):ℝ := -Real.binEntropy p-p*Real.log q-(1-p)*Real.log (1-q)

theorem KL_bern (p q:ℝ) (hp:0≤p) (hp':p≤1) (hq:0≤q) (hq':q≤1):
    KL (bern p hp hp') (bern q hq hq')=binKL p q:=by
  unfold KL binKL
  simp [Real.binEntropy]
  ring

theorem binKL_nonneg {p q:ℝ} (hp:0≤p) (hp':p≤1) (hq:0≤q) (hq':q≤1)
    (h0:q=0→p=0) (h1:q=1→p=1):0≤binKL p q:=by
  rw [←KL_bern p q hp hp' hq hq']
  apply KL_nonneg
  intro a
  cases a
  · simpa using h0
  · simp only [bern_true]
    intro h
    have hq1:q=1:=by linarith
    rw [h1 hq1]
    norm_num

theorem bern_cross_entropy {p q:ℝ} (hp:0≤p) (hp':p≤1) (hq:0<q) (hq':q<1):
    Real.binEntropy p≤ -p*Real.log q-(1-p)*Real.log (1-q):=by
  have h:=binKL_nonneg hp hp' hq.le hq'.le (fun h=>False.elim (hq.ne' h)) (fun h=>False.elim (hq'.ne h))
  unfold binKL at h
  linarith

theorem binKL_tangent (p q:ℝ) :
    Real.binEntropy p = Real.binEntropy q+(p-q)*(Real.log (1-q)-Real.log q)-binKL p q:=by
  unfold binKL Real.binEntropy
  simp only [Real.log_inv]
  ring

#print axioms KL_nonneg
#print axioms bern_cross_entropy
#print axioms binKL_tangent
end FranklEntropy
