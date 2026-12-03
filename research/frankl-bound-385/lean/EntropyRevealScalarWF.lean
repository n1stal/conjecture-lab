import EntropyErasureWF
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
namespace FranklEntropy
attribute [local instance] Classical.propDecidable
variable {A B:Type*} [Fintype A] [Fintype B]

def meanH (P:Law A) (s:A→ℝ):ℝ:=∑ a,P.mass a*Real.binEntropy (s a)
def pairH (P:Law A) (Q:Law B) (s:A→ℝ) (t:B→ℝ):ℝ:=
  ∑ a,P.mass a*(∑ b,Q.mass b*Real.binEntropy (s a*t b))

/-- Two-sided erasure reveal bound on arbitrary independent native posteriors. -/
theorem reveal_erasure_scalar (P:Law A) (Q:Law B) (s:A→ℝ) (t:B→ℝ) (u v:ℝ)
    (hs:∀a,0≤s a) (hs':∀a,s a≤1) (ht:∀b,0≤t b) (ht':∀b,t b≤1)
    (hu:0≤u) (hu':u≤1) (hv:0≤v) (hv':v≤1)
    (hmu:(∑ a,P.mass a*s a)=u) (hmv:(∑ b,Q.mass b*t b)=v):
    Real.binEntropy (u*v)-pairH P Q s t≤
      v*(Real.binEntropy u-meanH P s)+u*(Real.binEntropy v-meanH Q t):=by
  have h1:=erasure_mixture_le P s u v hs hs' hu hu' hv hv' hmu
  have h2:∀a,Real.binEntropy (s a*v)-∑ b,Q.mass b*Real.binEntropy (s a*t b)≤
      s a*(Real.binEntropy v-meanH Q t):=by
    intro a
    simpa only [meanH,mul_comm] using
      erasure_mixture_le Q t v (s a) ht ht' hv hv' (hs a) (hs' a) hmv
  have h3:=Finset.sum_le_sum (s:=Finset.univ) (fun a _=>mul_le_mul_of_nonneg_left (h2 a) (P.nonneg a))
  simp_rw [mul_sub,Finset.sum_sub_distrib,←mul_assoc,←Finset.sum_mul,hmu] at h3
  unfold pairH meanH at *
  linarith

/-- Scalar local reveal reduction under a global product tangent inequality.
No assumptions about how the posteriors were produced are needed. -/
theorem reveal_tangent_scalar (P:Law A) (Q:Law B) (s:A→ℝ) (t:B→ℝ) (u v AA BB:ℝ)
    (hs:∀a,0≤s a) (hs':∀a,s a≤1) (ht:∀b,0≤t b) (ht':∀b,t b≤1)
    (hmu:(∑ a,P.mass a*s a)=u) (hmv:(∑ b,Q.mass b*t b)=v)
    (hker:∀x y:ℝ,0≤x→x≤1→0≤y→y≤1→
      (AA*y+BB)*Real.binEntropy x+(AA*x+BB)*Real.binEntropy y≤Real.binEntropy (x*y)):
    Real.binEntropy (u*v)-pairH P Q s t≤
      (AA*v+BB)*(Real.binEntropy u-meanH P s)+(AA*u+BB)*(Real.binEntropy v-meanH Q t)+
      (Real.binEntropy (u*v)-(AA*v+BB)*Real.binEntropy u-(AA*u+BB)*Real.binEntropy v):=by
  have hsumQ:(∑ b,Q.mass b*(AA*t b+BB))=AA*v+BB:=by
    simp_rw [mul_add,Finset.sum_add_distrib, mul_left_comm (Q.mass _),←Finset.mul_sum,←Finset.sum_mul,hmv,Q.total,one_mul]
  have hsumP:(∑ a,P.mass a*(AA*s a+BB))=AA*u+BB:=by
    simp_rw [mul_add,Finset.sum_add_distrib,mul_left_comm (P.mass _),←Finset.mul_sum,←Finset.sum_mul,hmu,P.total,one_mul]
  have hq:∀a,(AA*v+BB)*Real.binEntropy (s a)+(AA*s a+BB)*meanH Q t≤
      ∑ b,Q.mass b*Real.binEntropy (s a*t b):=by
    intro a
    have hh:=Finset.sum_le_sum (s:=Finset.univ) (fun b _=>mul_le_mul_of_nonneg_left
      (hker (s a) (t b) (hs a) (hs' a) (ht b) (ht' b)) (Q.nonneg b))
    simp_rw [mul_add,Finset.sum_add_distrib,←mul_assoc,←Finset.sum_mul,hsumQ] at hh
    have he:∑ b,Q.mass b*(AA*s a+BB)*Real.binEntropy (t b)=(AA*s a+BB)*meanH Q t:=by
      unfold meanH
      simp_rw [mul_assoc,mul_left_comm (Q.mass _),←Finset.mul_sum]
    rw [he] at hh
    exact hh
  have hh:=Finset.sum_le_sum (s:=Finset.univ) (fun a _=>mul_le_mul_of_nonneg_left (hq a) (P.nonneg a))
  simp_rw [mul_add,Finset.sum_add_distrib,←mul_assoc] at hh
  have hA:(∑ a,P.mass a*(AA*v+BB)*Real.binEntropy (s a))=(AA*v+BB)*meanH P s:=by
    unfold meanH
    simp_rw [mul_assoc,mul_left_comm (P.mass _),←Finset.mul_sum]
  rw [hA,←Finset.sum_mul,hsumP] at hh
  unfold pairH
  linarith

#print axioms reveal_erasure_scalar
#print axioms reveal_tangent_scalar
end FranklEntropy
