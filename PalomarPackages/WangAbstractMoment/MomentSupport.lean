module
public import MomentResidue
@[expose] public section
open Polynomial Finset BigOperators
namespace WangMomentSharp
noncomputable section
set_option linter.unusedSectionVars false
variable {I:Type*}[Fintype I][DecidableEq I]

def sqNodes (r:I→ℝ):I→ℝ:=fun i=>(r i)^2
def slopeR (c:ℝ)(h:ℝ[X])(r:ℝ):ℝ := 2*c*(1-2*r*h.derivative.eval (r^2))
def interior (τ σ:I):Finset I:=(Finset.univ.erase τ).erase σ

/-- Distinct nonzero support grouped from individual-coordinate stationarity and Hessian. -/
structure SupportConditions (k:ℕ)(τ σ:I)(r:I→ℝ)(m:I→ℕ)(c:ℝ)(h:ℝ[X]):Prop where
  kpos:1≤k
  top:1<r τ
  minval:r σ= -1
  bound:∀i,-1≤r i
  topmax:∀i≠τ,r i<r τ
  nonzero:∀i,r i≠0
  inj:Function.Injective (sqNodes r)
  mpos:∀i,0<m i
  mtop:m τ=1
  cpos:0<c
  hdegree:h.natDegree≤k
  hzero:h.eval 0=0
  htop:2*c*(r τ-h.eval ((r τ)^2))=2*r τ-1
  hmin:2*c*(-1-h.eval 1)=r τ/(m σ:ℝ)
  hinner:∀i≠τ,i≠σ→h.eval ((r i)^2)=r i
  moments:∀j:ℕ,j<k→ ∑i,(m i:ℝ)*(r i)^(2*j+3)=0
  tangent:∀v:I→ℝ,v σ=0→(∀j:ℕ,j<k→∑i,(m i:ℝ)*(r i)^(2*j+2)*v i=0)→
    2*(v τ)^2≤∑i,(m i:ℝ)*slopeR c h (r i)*(v i)^2
  split:∀i≠τ,i≠σ→2≤m i→0≤slopeR c h (r i)

lemma support_top_ne_min {k:ℕ}{τ σ:I}{r m c h}(H:SupportConditions k τ σ r m c h):τ≠σ:=by
  intro he
  have ht:=H.top
  rw [he,H.minval] at ht
  linarith

lemma support_sq_pos {k:ℕ}{τ σ:I}{r m c h}(H:SupportConditions k τ σ r m c h)(i:I):0<sqNodes r i:=
  sq_pos_of_ne_zero (H.nonzero i)

lemma support_sq_lt_top {k:ℕ}{τ σ:I}{r m c h}(H:SupportConditions k τ σ r m c h)(i:I)(hi:i≠τ):
    sqNodes r i<sqNodes r τ:=by
  unfold sqNodes
  have h1:=H.bound i
  have h2:=H.topmax i hi
  have ha:=H.top
  have hp:0<(r τ-r i)*(r τ+r i):=mul_pos (sub_pos.mpr h2) (by linarith)
  nlinarith

lemma support_moment_weights {k:ℕ}{τ σ:I}{r m c h}(H:SupportConditions k τ σ r m c h):
    ∀j:ℕ,j<k→∑i,(m i:ℝ)*(r i)^3*(sqNodes r i)^j=0 :=by
  intro j hj
  have he:(∑i,(m i:ℝ)*(r i)^3*(sqNodes r i)^j)=∑i,(m i:ℝ)*(r i)^(2*j+3):=by
    apply Finset.sum_congr rfl
    intro i _
    unfold sqNodes
    rw [← pow_mul,pow_add]
    ring
  rw [he,H.moments j hj]

lemma support_card_lower {k:ℕ}{τ σ:I}{r m c h}(H:SupportConditions k τ σ r m c h):
    k+1≤Fintype.card I:=by
  by_contra! hbad
  let w:I→ℝ:=fun i=>(m i:ℝ)*(r i)^3
  have hm:∀j:ℕ,j<(univ:Finset I).card→∑i∈univ,w i*(sqNodes r i)^j=0:=by
    intro j hj
    rw [card_univ] at hj
    exact support_moment_weights H j (by omega)
  have hz:=moment_weights_zero univ (sqNodes r) w H.inj hm τ (mem_univ τ)
  have hp:(0:ℝ)<m τ:=by exact_mod_cast H.mpos τ
  have hR:0<r τ:=by linarith [H.top]
  exact (ne_of_gt (mul_pos hp (pow_pos hR 3))) hz

lemma slope_div_mult_le {k:ℕ}{τ σ:I}{r m c h}(H:SupportConditions k τ σ r m c h)
    (i:I)(hi:i≠τ)(his:i≠σ): slopeR c h (r i)/(m i:ℝ)≤slopeR c h (r i):=by
  have hm:(0:ℝ)<m i:=by exact_mod_cast H.mpos i
  by_cases he:m i=1
  · simp [he]
  · have hs:=H.split i hi his (by have hp:=H.mpos i;omega)
    apply (div_le_iff₀ hm).mpr
    have h1:(1:ℝ)≤m i:=by exact_mod_cast H.mpos i
    nlinarith [mul_nonneg hs (sub_nonneg.mpr h1)]

theorem support_tangent_nodal {k:ℕ}{τ σ:I}{r m c h}(H:SupportConditions k τ σ r m c h)
    (s:Finset I)(hs:s.card=k+1)(hσ:σ∉s):
    (if τ∈s then 2/((sqNodes r τ)^2*(nodeDen s (sqNodes r) τ)^2) else 0)≤
      ∑i∈s,slopeR c h (r i)/((m i:ℝ)*(sqNodes r i)^2*(nodeDen s (sqNodes r) i)^2):=by
  let y:=sqNodes r
  let D:=nodeDen s y
  let v:I→ℝ:=fun i=>if i∈s then (1:ℝ)/((m i:ℝ)*y i*D i) else 0
  have hv:v σ=0:=by simp [v,hσ]
  have hD(i:I):D i≠0:=nodeDen_ne_zero s y H.inj i
  have hy(i:I):y i≠0:=(support_sq_pos H i).ne'
  have hm(i:I):(m i:ℝ)≠0:=by exact_mod_cast (Nat.ne_of_gt (H.mpos i))
  have ht(j:ℕ)(hj:j<k):∑i,(m i:ℝ)*(r i)^(2*j+2)*v i=0:=by
    have he:(∑i,(m i:ℝ)*(r i)^(2*j+2)*v i)=∑i∈s,(y i)^j/D i:=by
      simp only [v,mul_ite,mul_zero,←Finset.sum_filter]
      rw [show univ.filter (·∈s)=s by ext i;simp]
      apply Finset.sum_congr rfl
      intro i hi
      have hpow:(r i)^(2*j+2)=y i^j*y i:=by unfold y sqNodes;rw [←pow_mul,pow_add]
      rw [hpow]
      field_simp [hm i,hy i,hD i]
    rw [he]
    have hd:(X^j:ℝ[X]).natDegree<s.card-1:=by rw [natDegree_X_pow,hs];omega
    have HH:=lagrange_zero s y H.inj (X^j) hd
    simpa [D] using HH
  have HH:=H.tangent v hv ht
  have heL:2*(v τ)^2=(if τ∈s then 2/((y τ)^2*(D τ)^2) else 0):=by
    by_cases hτ:τ∈s
    · simp [v,hτ,H.mtop]
      ring
    · simp [v,hτ]
  have heR:(∑i,(m i:ℝ)*slopeR c h (r i)*(v i)^2)=
      ∑i∈s,slopeR c h (r i)/((m i:ℝ)*(y i)^2*(D i)^2):=by
    simp only [v,ite_pow,zero_pow (by decide:2≠0),mul_ite,mul_zero,←Finset.sum_filter]
    rw [show univ.filter (·∈s)=s by ext i;simp]
    apply Finset.sum_congr rfl
    intro i hi
    field_simp [hm i,hy i,hD i]
  rw [heL,heR] at HH
  exact HH
#print axioms support_tangent_nodal
end
end WangMomentSharp
