module
public import MomentJumpTuple
public import MomentLowerExterior
public import Mathlib.Order.Interval.Set.Infinite
@[expose] public section
open Polynomial Finset Set MeasureTheory intervalIntegral Real
namespace WangMomentSharp
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open scoped BigOperators

def lowerRootFactor (n:ℕ)(a c:ℝ):ℝ :=
  (4/π)*(1+Real.log (2*n+1:ℕ))*Real.exp (((2*n+1:ℕ):ℝ)*Real.arcosh (a/c))

lemma scaled_exterior_even (g:ℝ[X])(n:ℕ)(a c:ℝ)(hc:0<c)(hca:c≤a)(hd:g.natDegree≤n):
    (∫ t in c..a,|g.eval (t^2)|)≤ lowerRootFactor n a c*(∫t in 0..c,|g.eval (t^2)|):=by
  let p:=g.comp ((C c*X)^2)
  have hp:p.natDegree≤2*n:=by
    have hh:(C c*X:ℝ[X]).natDegree≤1:=natDegree_mul_le.trans (by simp)
    have hq:((C c*X:ℝ[X])^2).natDegree≤2:=natDegree_pow_le.trans (by omega)
    exact natDegree_comp_le.trans ((Nat.mul_le_mul hd hq).trans (by omega))
  have he (t:ℝ):p.eval t=g.eval ((c*t)^2):=by simp [p]
  have hc1:1≤a/c:=(le_div_iff₀ hc).mpr (by simpa using hca)
  have hcosh:cosh (arcosh (a/c))=a/c:=cosh_arcosh hc1
  have h1:=exterior_L1 p (2*n) hp (arcosh (a/c)) (arcosh_nonneg hc1)
  rw [hcosh] at h1
  have h2:(∫t in (-1:ℝ)..1,|p.eval t|)=2*(∫t in (0:ℝ)..1,|p.eval t|):=by
    have hh:=integral_comp_neg (f:=fun t:ℝ=>|p.eval t|) (a:=0) (b:=1)
    have hev (t:ℝ):p.eval (-t)=p.eval t:=by rw [he,he,mul_neg,neg_sq]
    simp only [hev,neg_zero] at hh
    rw [←integral_add_adjacent_intervals (b:=0) (p.continuous.abs.intervalIntegrable ..) (p.continuous.abs.intervalIntegrable ..),←hh]
    ring
  rw [h2] at h1
  have hL:(∫t in 1..a/c,|p.eval t|)=c⁻¹*(∫t in c..a,|g.eval (t^2)|):=by
    simp only [he]
    rw [integral_comp_mul_left (fun t:ℝ=>|g.eval (t^2)|) hc.ne',mul_one,show c*(a/c)=a by field_simp,smul_eq_mul]
  have hR:(∫t in 0..1,|p.eval t|)=c⁻¹*(∫t in 0..c,|g.eval (t^2)|):=by
    simp only [he]
    rw [integral_comp_mul_left (fun t:ℝ=>|g.eval (t^2)|) hc.ne',mul_zero,mul_one,smul_eq_mul]
  rw [hL,hR] at h1
  have h3:=mul_le_mul_of_nonneg_left h1 hc.le
  have hcc:c*c⁻¹=1:=mul_inv_cancel₀ hc.ne'
  unfold lowerRootFactor
  calc
    (∫ t in c..a, |eval (t^2) g|)=c*(c⁻¹*(∫t in c..a,|g.eval (t^2)|)):=by rw [←mul_assoc,hcc,one_mul]
    _≤_:=h3
    _ = _:=by
      simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
      field_simp
      ring

lemma poly_abs_integral_pos (g:ℝ[X])(c:ℝ)(hc:0<c)(hg:g≠0):0<∫t in 0..c,|g.eval (t^2)|:=by
  have hcont:Continuous (fun t:ℝ=>|g.eval (t^2)|):=(g.continuous.comp (continuous_id.pow 2)).abs
  apply intervalIntegral.integral_pos hc hcont.continuousOn (fun _ _=>abs_nonneg _)
  let G:=g.comp (X^2)
  have hG:G≠0:=by
    dsimp [G]
    rw [comp_eq_zero_iff,not_or]; refine ⟨hg,?_⟩; intro h; have he:=congrArg natDegree h.2; simp at he
  have hf:=G.finite_setOfPred_isRoot hG
  have hs:(Set.Ioo 0 c).Infinite:=Set.Ioo_infinite hc
  obtain ⟨t,ht,hnot⟩:=hs.exists_notMem_finset hf.toFinset
  refine ⟨t,⟨ht.1.le,ht.2.le⟩,abs_pos.mpr ?_⟩
  intro hz
  apply hnot
  rw [Set.Finite.mem_toFinset]
  change G.eval t=0
  simpa [G] using hz

/-- A near-endpoint cluster of r roots in an L1-balanced polynomial.
Factoring all r roots and extending the residual polynomial across the
short interval replaces the high-order Markov estimate of source §4.4. -/
theorem clustered_roots_bound (T:Finset ℝ)(g q:ℝ[X])(n:ℕ)(a b c H:ℝ)
    (hc:0<c)(hcb:c≤b)(hba:b<a)(hH:0<H)
    (hcEq:c^2=a^2-4*(a^2-b^2))(hg:g≠0)(hd:g.natDegree≤n)
    (hT:∀u∈T,b≤u∧u≤a)(hq:q=jumpRootPoly T*g)
    (hbalance:(∫t in 0..c,|q.eval (t^2)|)≤2*H*(∫t in b..a,|q.eval (t^2)|)):
    (3:ℝ)^T.card≤2*H*lowerRootFactor n a c:=by
  let δ:=a^2-b^2
  have hb:0<b:=hc.trans_le hcb
  have ha:0<a:=hb.trans hba
  have hδ:0<δ:=by dsimp[δ];nlinarith [mul_pos (sub_pos.mpr hba) (show 0<a+b by positivity)]
  have hqc:Continuous (fun t:ℝ=>|q.eval (t^2)|):=(q.continuous.comp (continuous_id.pow 2)).abs
  have hgc:Continuous (fun t:ℝ=>|g.eval (t^2)|):=(g.continuous.comp (continuous_id.pow 2)).abs
  have hf (t:ℝ):|q.eval (t^2)|=(∏u∈T,|t^2-u^2|)*|g.eval (t^2)|:=by
    rw [hq,eval_mul,abs_mul,jumpRootPoly,eval_prod,Finset.abs_prod];simp
  have hleft:(3*δ)^T.card*(∫t in 0..c,|g.eval (t^2)|)≤(∫t in 0..c,|q.eval (t^2)|):=by
    rw [←intervalIntegral.integral_const_mul]
    apply integral_mono_on hc.le ((continuous_const.mul hgc).intervalIntegrable ..) (hqc.intervalIntegrable ..)
    intro t ht
    rw [hf]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    rw [←Finset.prod_const]
    apply Finset.prod_le_prod₀ (fun _ _=>by positivity)
    intro u hu
    have huu:=hT u hu
    have htu:t≤u:=ht.2.trans (hcb.trans huu.1)
    have hx:t^2≤c^2:=pow_le_pow_left₀ ht.1 ht.2 2
    have hy:b^2≤u^2:=pow_le_pow_left₀ hb.le huu.1 2
    rw [abs_of_nonpos (sub_nonpos.mpr (pow_le_pow_left₀ ht.1 htu 2))]
    dsimp [δ]
    linarith
  have hright:(∫t in b..a,|q.eval (t^2)|)≤δ^T.card*(∫t in b..a,|g.eval (t^2)|):=by
    rw [←intervalIntegral.integral_const_mul]
    apply integral_mono_on hba.le (hqc.intervalIntegrable ..) ((continuous_const.mul hgc).intervalIntegrable ..)
    intro t ht
    rw [hf]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    rw [←Finset.prod_const]
    apply Finset.prod_le_prod₀ (fun _ _=>abs_nonneg _)
    intro u hu
    have huu:=hT u hu
    have ht0:=hb.le.trans ht.1
    have hu0:=hb.le.trans huu.1
    have ht1:=pow_le_pow_left₀ ht0 ht.2 2
    have hu1:=pow_le_pow_left₀ hu0 huu.2 2
    have ht2:=pow_le_pow_left₀ hb.le ht.1 2
    have hu2:=pow_le_pow_left₀ hb.le huu.1 2
    rw [abs_le]
    dsimp [δ]
    constructor <;> linarith
  have hext:=scaled_exterior_even g n a c hc (hcb.trans hba.le) hd
  have hmono:(∫t in b..a,|g.eval (t^2)|)≤∫t in c..a,|g.eval (t^2)|:=
    integral_mono_interval hcb hba.le le_rfl (ae_of_all _ fun _=>abs_nonneg _) (hgc.intervalIntegrable ..)
  have hstep:=hleft.trans (hbalance.trans (mul_le_mul_of_nonneg_left (hright.trans (mul_le_mul_of_nonneg_left (hmono.trans hext) (pow_nonneg hδ.le _))) (by positivity)))
  let Z:=∫t in 0..c,|g.eval (t^2)|
  have hZ:0<Z:=poly_abs_integral_pos g c hc hg
  change (3*δ)^T.card*Z≤2*H*(δ^T.card*(lowerRootFactor n a c*Z)) at hstep
  rw [mul_pow] at hstep
  have hstep' : (3:ℝ)^T.card*(δ^T.card*Z)≤(2*H*lowerRootFactor n a c)*(δ^T.card*Z):=by
    simpa only [mul_assoc,mul_left_comm,mul_comm] using hstep
  exact le_of_mul_le_mul_right hstep' (mul_pos (pow_pos hδ _) hZ)

#print axioms clustered_roots_bound
end
end WangMomentSharp
