import EntropyFiniteKLWF
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
namespace FranklEntropy
attribute [local instance] Classical.propDecidable
variable {A B:Type*} [Fintype A] [Fintype B]

theorem AbsC_push {P Q:Law A} (h:AbsC P Q) (f:A→B):
    AbsC (push P f) (push Q f):=by
  intro b hb
  rw [push_mass]
  unfold pushMass
  apply Finset.sum_eq_zero
  intro a _
  by_cases hf:f a=b
  · have ha:Q.mass a=0:=by
      have hh:=mass_le_push Q f a
      rw [hf,hb] at hh
      exact le_antisymm hh (Q.nonneg a)
    simp [hf,h a ha]
  · simp [hf]

/-- Exact finite relative entropy data processing under any deterministic map. -/
theorem KL_push_le (P Q:Law A) (hac:AbsC P Q) (f:A→B):
    KL (push P f) (push Q f)≤KL P Q:=by
  let p:=push P f
  let q:=push Q f
  have hterm:∀a:A,P.mass a-Q.mass a*(p.mass (f a)/q.mass (f a))
      ≤ P.mass a*(Real.log (P.mass a)-Real.log (Q.mass a))-
        P.mass a*(Real.log (p.mass (f a))-Real.log (q.mass (f a))) :=by
    intro a
    have hp:=p.nonneg (f a)
    have hq:=q.nonneg (f a)
    have hQ:=Q.nonneg a
    have hr:0≤Q.mass a*(p.mass (f a)/q.mass (f a)):=mul_nonneg hQ (div_nonneg hp hq)
    by_cases ha:P.mass a=0
    · simp [ha,hr]
    · have hpa:0<P.mass a:=lt_of_le_of_ne (P.nonneg a) (Ne.symm ha)
      have hqa:0<Q.mass a:=lt_of_le_of_ne hQ (fun h=>ha (hac a h.symm))
      have hp':0<p.mass (f a):=hpa.trans_le (mass_le_push P f a)
      have hq':0<q.mass (f a):=hqa.trans_le (mass_le_push Q f a)
      have hh:=kl_term_lower (P.nonneg a) hr (fun h=>False.elim ((mul_pos hqa (div_pos hp' hq')).ne' h))
      rw [Real.log_mul hqa.ne' (div_pos hp' hq').ne',Real.log_div hp'.ne' hq'.ne'] at hh
      linarith
  have hs:=Finset.sum_le_sum (s:=Finset.univ) (fun a _=>hterm a)
  simp only [Finset.sum_sub_distrib,P.total] at hs
  have h1:(∑ a,Q.mass a*(p.mass (f a)/q.mass (f a)))=1:=by
    rw [←sum_pushMass_mul Q.mass f (fun b=>p.mass b/q.mass b)]
    change (∑ b,q.mass b*(p.mass b/q.mass b))=1
    rw [←p.total]
    apply Finset.sum_congr rfl
    intro b _
    by_cases h:q.mass b=0
    · have hp:=AbsC_push hac f b h
      change p.mass b=0 at hp
      simp [h,hp]
    · field_simp
  have h2:(∑ a,P.mass a*(Real.log (p.mass (f a))-Real.log (q.mass (f a))))=KL p q:=by
    rw [←sum_pushMass_mul P.mass f (fun b=>Real.log (p.mass b)-Real.log (q.mass b))]
    rfl
  rw [h1,h2,sub_self] at hs
  exact sub_nonneg.mp hs

theorem AbsC_independent {P Q:Law A} {R S:Law B} (h:AbsC P Q) (h':AbsC R S):
    AbsC (independent P R) (independent Q S):=by
  intro z
  change Q.mass z.1*S.mass z.2=0→P.mass z.1*R.mass z.2=0
  intro hz
  rcases mul_eq_zero.mp hz with hz|hz
  · simp [h _ hz]
  · simp [h' _ hz]

theorem KL_independent (P Q:Law A) (R S:Law B) (hac:AbsC P Q) (hbc:AbsC R S):
    KL (independent P R) (independent Q S)=KL P Q+KL R S:=by
  unfold KL
  rw [Fintype.sum_prod_type]
  have he:∀a b,(P.mass a*R.mass b)*(Real.log (P.mass a*R.mass b)-Real.log (Q.mass a*S.mass b))=
      (P.mass a*(Real.log (P.mass a)-Real.log (Q.mass a)))*R.mass b+
      (R.mass b*(Real.log (R.mass b)-Real.log (S.mass b)))*P.mass a:=by
    intro a b
    by_cases ha:P.mass a=0
    · simp [ha]
    by_cases hb:R.mass b=0
    · simp [hb]
    have hq:Q.mass a≠0:=fun h=>ha (hac _ h)
    have hs:S.mass b≠0:=fun h=>hb (hbc _ h)
    rw [Real.log_mul ha hb,Real.log_mul hq hs]
    ring
  change (∑ a,∑ b,(P.mass a*R.mass b)*(Real.log (P.mass a*R.mass b)-Real.log (Q.mass a*S.mass b)))=_
  simp_rw [he,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.sum_mul,R.total,mul_one]
  rw [←Finset.mul_sum,P.total,mul_one]

#print axioms KL_push_le
#print axioms KL_independent
end FranklEntropy
