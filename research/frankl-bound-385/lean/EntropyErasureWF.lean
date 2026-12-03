import EntropyBinaryKLWF
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
namespace FranklEntropy
attribute [local instance] Classical.propDecidable
variable {A B:Type*} [Fintype A] [Fintype B]

/-- The OR channel with the independent mask also revealed. -/
def erasureJoint (s t:ℝ) (hs:0≤s) (hs':s≤1) (ht:0≤t) (ht':t≤1):Law (Bool×Bool):=
  attachLaw (bern t ht ht') (fun b=>if b then bern 0 (by norm_num) (by norm_num) else bern s hs hs')

theorem erasure_out {s t:ℝ} (hs:0≤s) (hs':s≤1) (ht:0≤t) (ht':t≤1):
    push (erasureJoint s t hs hs' ht ht') Prod.snd=
      bern (s*t) (by positivity) (by nlinarith [mul_nonneg (sub_nonneg.mpr hs') ht]) :=by
  apply Law.ext_mass
  funext b
  rw [←rightMarg_eq_push]
  cases b
  · simp [rightMarg,erasureJoint,attachLaw]
    ring
  · simp [rightMarg,erasureJoint,attachLaw]
    ring

theorem erasure_AbsC {s u t:ℝ} (hs:0≤s) (hs':s≤1) (hu:0≤u) (hu':u≤1) (ht:0≤t) (ht':t≤1)
    (h0:u=0→s=0) (h1:u=1→s=1):
    AbsC (erasureJoint s t hs hs' ht ht') (erasureJoint u t hu hu' ht ht'):=by
  intro b
  rcases b with ⟨b,c⟩
  cases b <;> cases c <;> simp [erasureJoint,attachLaw]
  · intro h
    rcases h with h|h
    · simp [h]
    · simp [h0 h]
  · intro h
    rcases h with h|h
    · simp [h]
    · have hu1:u=1:=by linarith
      simp [h1 hu1]

theorem erasure_joint_KL {s u t:ℝ} (hs:0≤s) (hs':s≤1) (hu:0≤u) (hu':u≤1) (ht:0≤t) (ht':t≤1)
    (h0:u=0→s=0) (h1:u=1→s=1):
    KL (erasureJoint s t hs hs' ht ht') (erasureJoint u t hu hu' ht ht') = t*binKL s u:=by
  unfold KL erasureJoint
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,attachLaw,bern_false,bern_true,Bool.false_eq_true,ite_false,ite_true,
    mul_zero,sub_self,add_zero]
  by_cases ht0:t=0
  · simp [ht0]
  · have hfalse:t*s*(Real.log (t*s)-Real.log (t*u))=
        t*(s*(Real.log s-Real.log u)):=by
      by_cases hs0:s=0
      · simp [hs0]
      · have hu0:u≠0:=fun h=>hs0 (h0 h)
        rw [Real.log_mul ht0 hs0,Real.log_mul ht0 hu0]
        ring
    have htrue:t*(1-s)*(Real.log (t*(1-s))-Real.log (t*(1-u)))=
      t*((1-s)*(Real.log (1-s)-Real.log (1-u))):=by
      by_cases hs0:1-s=0
      · simp [hs0]
      · have hu0:1-u≠0:=by
          intro h
          have hu1:u=1:=by linarith
          exact hs0 (by rw [h1 hu1];norm_num)
        rw [Real.log_mul ht0 hs0,Real.log_mul ht0 hu0]
        ring
    rw [hfalse,htrue]
    unfold binKL Real.binEntropy
    simp only [Real.log_inv]
    ring

theorem binKL_erasure_le {s u t:ℝ} (hs:0≤s) (hs':s≤1) (hu:0≤u) (hu':u≤1) (ht:0≤t) (ht':t≤1)
    (h0:u=0→s=0) (h1:u=1→s=1):
    binKL (s*t) (u*t)≤t*binKL s u:=by
  have h:=KL_push_le _ _ (erasure_AbsC hs hs' hu hu' ht ht' h0 h1) Prod.snd
  rw [erasure_out,erasure_out,KL_bern,erasure_joint_KL _ _ _ _ _ _ h0 h1] at h
  exact h

/-- Positively weighted points agree with a boundary mean. -/
theorem mean_zero_point {P:Law A} {p:A→ℝ} (hp:∀a,0≤p a) (hm:(∑ a,P.mass a*p a)=0)
    (a:A) (ha:0<P.mass a):p a=0:=by
  have h:=Finset.single_le_sum (s:=Finset.univ) (fun i _=>mul_nonneg (P.nonneg i) (hp i)) (Finset.mem_univ a)
  rw [hm] at h
  exact le_antisymm (nonpos_of_mul_nonpos_right h ha) (hp a)

theorem mean_one_point {P:Law A} {p:A→ℝ} (hp:∀a,p a≤1) (hm:(∑ a,P.mass a*p a)=1)
    (a:A) (ha:0<P.mass a):p a=1:=by
  have hmean:(∑ i,P.mass i*(1-p i))=0:=by
    simp_rw [mul_sub,mul_one,Finset.sum_sub_distrib,P.total,hm,sub_self]
  have h:=mean_zero_point (P:=P) (p:=fun i=>1-p i) (fun i=>sub_nonneg.mpr (hp i)) hmean a ha
  linarith

/-- Exact entropy loss for revealing a random native posterior through
an independent bit of zero probability t. -/
theorem erasure_mixture_le (P:Law A) (p:A→ℝ) (u t:ℝ)
    (hp:∀a,0≤p a) (hp':∀a,p a≤1) (hu:0≤u) (hu':u≤1) (ht:0≤t) (ht':t≤1)
    (hm:(∑ a,P.mass a*p a)=u):
    Real.binEntropy (u*t)-∑ a,P.mass a*Real.binEntropy (p a*t)
      ≤t*(Real.binEntropy u-∑ a,P.mass a*Real.binEntropy (p a)):=by
  have hm':(∑ a,P.mass a*(p a*t))=u*t:=by simp_rw [←mul_assoc,←Finset.sum_mul,hm]
  rw [←binKL_mixture P (fun a=>p a*t) (u*t) hm',←binKL_mixture P p u hm]
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a _
  by_cases ha:P.mass a=0
  · simp [ha]
  · have ha':0<P.mass a:=lt_of_le_of_ne (P.nonneg a) (Ne.symm ha)
    have hh:=binKL_erasure_le (hp a) (hp' a) hu hu' ht ht'
      (fun h=>mean_zero_point hp (hm.trans h) a ha')
      (fun h=>mean_one_point hp' (hm.trans h) a ha')
    rw [←mul_assoc t, mul_comm t (P.mass a),mul_assoc]
    exact mul_le_mul_of_nonneg_left hh (P.nonneg a)

#print axioms binKL_erasure_le
#print axioms erasure_mixture_le
end FranklEntropy
