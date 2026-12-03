import EntropyKLDataWF
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
namespace FranklEntropy
attribute [local instance] Classical.propDecidable
variable {A:Type*} [Fintype A]

theorem bern_AbsC {p q:ℝ} (hp:0≤p) (hp':p≤1) (hq:0≤q) (hq':q≤1)
    (h0:q=0→p=0) (h1:q=1→p=1):AbsC (bern p hp hp') (bern q hq hq'):=by
  intro a
  cases a
  · simpa using h0
  · simp only [bern_true]
    intro h
    have hh:q=1:=by linarith
    rw [h1 hh];norm_num

theorem bern_or_product {s t:ℝ} (hs:0≤s) (hs':s≤1) (ht:0≤t) (ht':t≤1) :
    push (independent (bern s hs hs') (bern t ht ht')) (fun ab=>ab.1||ab.2)=
      bern (s*t) (mul_nonneg hs ht) (by nlinarith [mul_nonneg (sub_nonneg.mpr hs') ht]):=by
  apply Law.ext_mass
  funext b
  cases b
  · simp [pushMass,Fintype.sum_prod_type,independent]
  · simp [pushMass,Fintype.sum_prod_type,independent]
    ring

theorem binKL_product_le {s t u v:ℝ}
    (hs:0≤s) (hs':s≤1) (ht:0≤t) (ht':t≤1)
    (hu:0≤u) (hu':u≤1) (hv:0≤v) (hv':v≤1)
    (hu0:u=0→s=0) (hu1:u=1→s=1) (hv0:v=0→t=0) (hv1:v=1→t=1):
    binKL (s*t) (u*v)≤binKL s u+binKL t v:=by
  let P:=bern s hs hs'
  let Q:=bern u hu hu'
  let R:=bern t ht ht'
  let S:=bern v hv hv'
  have hac:AbsC P Q:=bern_AbsC hs hs' hu hu' hu0 hu1
  have hbc:AbsC R S:=bern_AbsC ht ht' hv hv' hv0 hv1
  have h:=KL_push_le (independent P R) (independent Q S) (AbsC_independent hac hbc)
    (fun ab=>ab.1||ab.2)
  rw [KL_independent _ _ _ _ hac hbc] at h
  change KL (push (independent (bern s hs hs') (bern t ht ht')) _)
    (push (independent (bern u hu hu') (bern v hv hv')) _)≤_ at h
  rw [bern_or_product,bern_or_product,KL_bern] at h
  simpa only [P,Q,R,S,KL_bern] using h

/-- Cross-entropy under a mixture equals the cross-entropy at its mean. -/
theorem binKL_expectation (P:Law A) (p:A→ℝ) (q b:ℝ)
    (hm:(∑ a,P.mass a*p a)=q):
    ∑ a,P.mass a*binKL (p a) b =
      - (∑ a,P.mass a*Real.binEntropy (p a))-q*Real.log b-(1-q)*Real.log (1-b):=by
  unfold binKL
  have hmean:(∑ a,P.mass a*(1-p a))=1-q:=by
    simp_rw [mul_sub,mul_one,Finset.sum_sub_distrib,P.total,hm]
  simp_rw [mul_sub,mul_neg,Finset.sum_sub_distrib,Finset.sum_neg_distrib,←mul_assoc]
  rw [←Finset.sum_mul,hm,←Finset.sum_mul,hmean]

/-- The exact conditional KL mixture identity, also valid at boundary means. -/
theorem binKL_mixture (P:Law A) (p:A→ℝ) (q:ℝ)
    (hm:(∑ a,P.mass a*p a)=q):
    ∑ a,P.mass a*binKL (p a) q=Real.binEntropy q-∑ a,P.mass a*Real.binEntropy (p a):=by
  rw [binKL_expectation P p q q hm]
  unfold Real.binEntropy
  simp only [Real.log_inv]
  ring

theorem binKL_mixture_fixed (P:Law A) (p:A→ℝ) (q b:ℝ)
    (hm:(∑ a,P.mass a*p a)=q):
    ∑ a,P.mass a*binKL (p a) b=binKL q b+Real.binEntropy q-∑ a,P.mass a*Real.binEntropy (p a):=by
  rw [binKL_expectation P p q b hm]
  unfold binKL
  ring

#print axioms binKL_product_le
#print axioms binKL_mixture
#print axioms binKL_mixture_fixed
end FranklEntropy
