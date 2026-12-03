module
public import ScalarOnesConcentration

@[expose] public section
open Finset
open scoped BigOperators
namespace SchmidtTwo
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
variable {K:Type*}[DecidableEq K]

def gradientStep(r:ℝ):ℝ:=min (r/6) (1/2)
theorem gradientStep_pos(r:ℝ)(hr:0<r):0<gradientStep r:=by unfold gradientStep;positivity

/-- A uniform radius of Gamma₂ multiplier tests forces one-hot
concentration as the balanced effective rank approaches 1. No
derivatives/limit argument or dimension-dependent constants. -/
theorem gamma_two_multiplier_one_hot(s:Finset K)(x:K→ℝ)(L e r:ℝ)
    (hL:L=∑i∈s,x i)(hB:L=∑i∈s,x i^2)
    (hLo:1≤L)(hHi:L≤1+e)(he:0≤e)(he1:e≤1)(hr:0<r)
    (hx:∀i∈s,x i≤1)
    (hγ:∀f:K→ℝ,(∑i∈s,(f i-1)^2)≤r^2 → gamma 2 s (fun i=>x i*f i)):
    ∃p∈s,(∑i∈s,(x i-(if i=p then 1 else 0))^2)≤
      e+2*Real.sqrt (2*e/gradientStep r):=by
  let g(i:K):ℝ:=x i*(L-x i)
  let G:ℝ:=∑i∈s,(g i)^2
  let t:=gradientStep r
  let f(i:K):ℝ:=1-t*g i
  let C:ℝ:=∑i∈s,x i*g i
  let D:ℝ:=∑i∈s,(x i)^2*g i
  let E:ℝ:=∑i∈s,(x i)^2*(g i)^2
  have L2:L≤2:=by linarith
  have Ln:0≤L:=by linarith
  have Gn:0≤G:=sum_nonneg (fun _ _=>sq_nonneg _)
  have En:0≤E:=sum_nonneg (fun _ _=>mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have Gup:G≤32:=by
    have e1:G≤16*L:=by
      unfold G
      rw [hB,Finset.mul_sum]
      apply sum_le_sum
      intro i hi
      have xi2:(x i)^2≤L:=hB.symm ▸ single_le_sum (f:=fun j=>(x j)^2) (fun j _=>sq_nonneg _) hi
      have xim:-2≤x i:=by nlinarith only [xi2,L2,sq_nonneg (x i+2)]
      have d0:0≤L-x i:=by linarith [hx i hi]
      have d4:L-x i≤4:=by linarith
      have e2:(L-x i)^2≤16:=by
        nlinarith only [mul_nonneg d0 (sub_nonneg.mpr d4),d4]
      unfold g
      rw [mul_pow]
      nlinarith only [mul_le_mul_of_nonneg_left e2 (sq_nonneg (x i))]
    linarith only [e1,L2]
  have tp:0<t:=gradientStep_pos r hr
  have t1:t≤1/2:=min_le_right _ _
  have tr:t≤r/6:=min_le_left _ _
  have dev:(∑i∈s,(f i-1)^2)≤r^2:=by
    have eq:(∑i∈s,(f i-1)^2)=t^2*G:=by
      unfold f G
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro i _
      ring
    rw [eq]
    have hi:t^2≤(r/6)^2:=(sq_le_sq₀ tp.le (by positivity)).mpr tr
    calc
      _≤(r/6)^2*G:=mul_le_mul_of_nonneg_right hi Gn
      _≤(r/6)^2*32:=mul_le_mul_of_nonneg_left Gup (sq_nonneg _)
      _≤_:=by nlinarith only [sq_nonneg r]
  have z:=hγ f dev 2 le_rfl
  have eq:=elementary_two s (fun i=>x i*f i)
  have sum1:(∑i∈s,x i*f i)=L-t*C:=by
    unfold f C
    have e1(i:K):x i*(1-t*g i)=x i-t*(x i*g i):=by ring
    simp_rw [e1,sum_sub_distrib,←Finset.mul_sum,←hL]
  have sum2:(∑i∈s,(x i*f i)^2)=L-2*t*D+t^2*E:=by
    unfold f D E
    have e1(i:K):(x i*(1-t*g i))^2=(x i)^2-(2*t)*((x i)^2*g i)+t^2*((x i)^2*(g i)^2):=by ring
    simp_rw [e1,sum_add_distrib,sum_sub_distrib,←Finset.mul_sum,←hB]
  rw [sum1,sum2] at eq
  have grad:L*C-D=G:=by
    unfold C D G
    rw [Finset.mul_sum,←Finset.sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    unfold g
    ring
  have cauchy:C^2≤L*G:=by
    unfold C G
    rw [hB]
    exact Finset.sum_mul_sq_le_sq_mul_sq s x g
  have Fbound:0≤L^2-L-2*t*G+t^2*L*G:=by
    have e1:0≤(L-t*C)^2-(L-2*t*D+t^2*E):=by linarith only [eq,z]
    have e2:(L-t*C)^2-(L-2*t*D+t^2*E)=L^2-L-2*t*G+t^2*(C^2-E):=by
      rw [←grad]
      ring
    rw [e2] at e1
    have e3:=mul_le_mul_of_nonneg_left (show C^2-E≤L*G by linarith) (sq_nonneg t)
    nlinarith only [e1,e3]
  have lt:t*L≤1:=by
    have e1:=mul_le_mul t1 L2 Ln (by norm_num:0≤(1/2:ℝ))
    norm_num at e1
    exact e1
  have tterm:t^2*L*G≤t*G:=by
    nlinarith only [mul_le_mul_of_nonneg_right lt (mul_nonneg tp.le Gn)]
  have Fup:L^2-L≤2*e:=by
    have e1:=mul_le_mul L2 (show L-1≤e by linarith) (by linarith:0≤L-1) (by norm_num:0≤(2:ℝ))
    nlinarith only [e1]
  have Gbd:G≤2*e/t:=by
    apply (le_div_iff₀ tp).mpr
    nlinarith only [Fbound,tterm,Fup]
  have Qbd:(∑i∈s,(x i)^2*(1-x i)^2)≤G:=by
    unfold G
    apply sum_le_sum
    intro i hi
    have e1:0≤1-x i:=sub_nonneg.mpr (hx i hi)
    have e2:1-x i≤L-x i:=by linarith
    have sq:(1-x i)^2≤(L-x i)^2:=(sq_le_sq₀ e1 (e1.trans e2)).mpr e2
    unfold g
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left sq (sq_nonneg _)
  obtain ⟨p,hp,bd⟩:=gradient_one_hot s x L (2*e/t) hB hLo hx (by positivity) (Qbd.trans Gbd)
  exact ⟨p,hp,bd.trans (by linarith only [hHi])⟩
end
end SchmidtTwo
#print axioms SchmidtTwo.gamma_two_multiplier_one_hot
