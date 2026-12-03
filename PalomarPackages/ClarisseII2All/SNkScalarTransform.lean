module
public import SN2SpectralReal

@[expose] public section
open Finset
open scoped BigOperators
namespace SchmidtTwo
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 650000
variable {K:Type*}[Fintype K][DecidableEq K]
/-- Optimized radius-one spectral perturbation. This is the exact real
calculation in the all-k argument; no Gamma condition assumed here.
The subsequent positivity of the new trace is supplied by the
physical elementary-symmetric frame theorem. -/
theorem unclipped_spectral_perturbation (l:K→ℝ)(p:K)
    (ht:(∑i,l i)=1)(ha:∀i,l i≤l p)(ha0:0<l p)
    (hnc:l p≤∑i,l i^2)(hs:(∑i,l i^2)≤1/2)
    (hneg:∃i,l i<0):
    ∃f:K→ℝ,(∑i,(f i-1)^2)=1 ∧
      (∃i,l i*f i<0) ∧
      (let μ:=fun i=>l i*f i
       let T:=∑i,μ i
       let W:=∑i,(μ i)^2
       0<W ∧ (0≤T→T^2≤((∑i,l i^2)⁻¹-1)*W ∧
         ∀i,μ i*T≤W)):=by
  let S:ℝ:=∑i,l i^2
  let a:ℝ:=l p
  have ap:0<a:=ha0
  have aS:a≤S:=hnc
  have sPos:0<S:=lt_of_lt_of_le ap aS
  have sHalf:S≤1/2:=hs
  have aHalf:a≤1/2:=aS.trans sHalf
  have a2:a^2≤S^2:=pow_le_pow_left₀ ap.le aS 2
  have Ssq:S^2≤S/2:=by nlinarith only [mul_nonneg sPos.le (show 0≤1/2-S by linarith)]
  have rSqPos:0<S-a^2:=by linarith
  let r:=Real.sqrt (S-a^2)
  have rp:0<r:=Real.sqrt_pos_of_pos rSqPos
  have r2:r^2=S-a^2:=Real.sq_sqrt rSqPos.le
  have rsum:r^2=∑i∈univ.erase p,l i^2:=by
    have e:=split_sum p (fun i=>l i^2)
    change S=a^2+∑i∈univ.erase p,l i^2 at e
    linarith
  let q:=Real.sqrt ((1-S)/S)
  have qarg:1≤(1-S)/S:=(le_div_iff₀ sPos).mpr (by linarith)
  have qn:0≤q:=Real.sqrt_nonneg _
  have q2:q^2=(1-S)/S:=Real.sq_sqrt (by linarith)
  have qg:1≤q:=by
    apply (sq_le_sq₀ (by norm_num:0≤(1:ℝ)) qn).mp
    rw [one_pow,q2]
    exact qarg
  have qa0:0≤q*a:=mul_nonneg qn ap.le
  have qarg2:r^2-(q*a)^2=S-a^2/S:=by
    rw [r2,mul_pow,q2]
    field_simp [sPos.ne'] <;> ring
  have rge:q*a≤r:=by
    apply (sq_le_sq₀ qa0 rp.le).mp
    have nn:0≤S-a^2/S:=by
      rw [sub_nonneg,div_le_iff₀ sPos]
      simpa [pow_two] using a2
    linarith
  let b:=r-q*a
  have bp:0≤b:=sub_nonneg.mpr rge
  have bR:b≤r:=by unfold b;linarith
  have abR:a+b≤r:=by
    have e:=mul_le_mul_of_nonneg_right qg ap.le
    unfold b
    linarith
  let g:=Real.sqrt (a^2+b^2)
  have gp:0<g:=Real.sqrt_pos_of_pos (by nlinarith [sq_pos_of_pos ap,sq_nonneg b])
  have g2:g^2=a^2+b^2:=Real.sq_sqrt (by positivity)
  have gR:g≤r:=by
    have e:g^2≤(a+b)^2:=by nlinarith only [g2,mul_nonneg ap.le bp]
    exact ((sq_le_sq₀ gp.le (add_nonneg ap.le bp)).mp e).trans abR
  let x:=a/g
  let t:=b/g
  let v:=a*t/r
  have xp:0≤x:=div_nonneg ap.le gp.le
  have tp:0≤t:=div_nonneg bp gp.le
  have vp:0≤v:=div_nonneg (mul_nonneg ap.le tp) rp.le
  have xt:x^2+t^2=1:=by
    unfold x t
    field_simp [gp.ne']
    nlinarith only [g2]
  have xle:x≤1:=by
    apply (sq_le_sq₀ xp (by norm_num:0≤(1:ℝ))).mp
    nlinarith only [xt,sq_nonneg t]
  have vHalf:v≤1/2:=by
    have e:2*a*b≤g^2:=by nlinarith only [g2,sq_nonneg (a-b)]
    have e2:g^2≤r*g:=by nlinarith only [mul_le_mul_of_nonneg_right gR gp.le]
    unfold v t
    rw [mul_div_assoc,div_div,←mul_div_assoc]
    apply (div_le_iff₀ (mul_pos gp rp)).mpr
    nlinarith only [e,e2]
  have vx:v≤x:=by
    have e:a*b≤a*r:=mul_le_mul_of_nonneg_left bR ap.le
    unfold v x t
    rw [mul_div_assoc,div_div,←mul_div_assoc]
    apply (div_le_iff₀ (mul_pos gp rp)).mpr
    have rr:a/g*(g*r)=a*r:=by field_simp [gp.ne'] <;> ring
    rwa [rr]
  have aqrgap:(1-a)^2-(q*r)^2=(S-a)^2/S:=by
    rw [mul_pow,q2,r2]
    field_simp [sPos.ne'] <;> ring
  have qrg:q*r≤1-a:=by
    apply (sq_le_sq₀ (mul_nonneg qn rp.le) (by linarith)).mp
    linarith only [aqrgap,div_nonneg (sq_nonneg (S-a)) sPos.le]
  have gg:g^2-(1-q*r)^2=2*q*r*(1-a-q*r):=by
    rw [g2]
    unfold b
    have e:q^2*S=1-S:=by rw [q2];exact div_mul_cancel₀ _ sPos.ne'
    have hq:q^2*r^2=q^2*(S-a^2):=by rw [r2]
    nlinarith only [r2,e,hq]
  have gLow:1-q*r≤g:=by
    by_cases h:0≤1-q*r
    · apply (sq_le_sq₀ h gp.le).mp
      have e:0≤2*q*r*(1-a-q*r):=mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) qn) rp.le) (by linarith)
      linarith
    · exact (le_of_not_ge h).trans gp.le
  have comb:a*x+(r-q*a)*t=g:=by
    unfold x t
    change a*(a/g)+b*(b/g)=g
    field_simp [gp.ne']
    nlinarith only [g2]
  have scoreBound:1-a*x-r*t≤q*(r-a*t):=by
    nlinarith only [comb,gLow]
  let f(i:K):ℝ:=if i=p then 1-x else 1-t*l i/r
  have dev:(∑i,(f i-1)^2)=1:=by
    rw [split_sum p (fun i=>(f i-1)^2)]
    have e:(∑i∈univ.erase p,(f i-1)^2)=t^2/r^2*(∑i∈univ.erase p,l i^2):=by
      rw [Finset.mul_sum];apply sum_congr rfl;intro i hi
      simp only [f,ite_eq_right (mem_erase.mp hi).1]
      field_simp [rp.ne'] <;> ring
    rw [e,←rsum]
    have er:t^2/r^2*r^2=t^2:=div_mul_cancel₀ _ (pow_ne_zero 2 rp.ne')
    rw [er]
    simp only [f,ite_true]
    nlinarith only [xt]
  let μ(i:K):ℝ:=l i*f i
  have ne:∃i,μ i<0:=by
    obtain ⟨i,hi⟩:=hneg
    have nip:i≠p:=by intro e;subst i;exact (not_lt_of_ge ap.le) hi
    refine ⟨i,?_⟩
    change l i*f i<0
    have fpos:0<f i:=by
      simp only [f,ite_eq_right nip]
      have e:=div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos tp hi.le) rp.le
      linarith
    exact mul_neg_of_neg_of_pos hi fpos
  let T:ℝ:=∑i,μ i
  let W:ℝ:=∑i,(μ i)^2
  have score:T=1-a*x-r*t:=by
    unfold T μ
    rw [split_sum p (fun i=>l i*f i)]
    have e:(∑i∈univ.erase p,l i*f i)=∑i∈univ.erase p,(l i-(t/r)*l i^2):=by
      apply sum_congr rfl;intro i hi;simp only [f,ite_eq_right (mem_erase.mp hi).1];ring
    rw [e,sum_sub_distrib,←Finset.mul_sum,←rsum]
    have es:=split_sum p l
    rw [ht] at es
    have er:t/r*r^2=t*r:=by field_simp [rp.ne'] <;> ring
    rw [er]
    simp only [f,ite_true]
    change a*(1-x)+((∑ i∈univ.erase p,l i)-t*r)=1-a*x-r*t
    linarith only [es]
  have μupper(i:K):μ i≤a*(1-v):=by
    by_cases h:i=p
    · subst i;simp only [μ,f,ite_eq_left rfl]
      exact mul_le_mul_of_nonneg_left (sub_le_sub_left vx 1) ap.le
    · change l i*f i≤_
      rw [show f i=1-t*l i/r by simp [f,h]]
      have diff:a*(1-v)-l i*(1-t*l i/r)=(a-l i)*(1-(t/r)*(a+l i)):=by unfold v;ring
      have e:(t/r)*(a+l i)≤2*v:=by
        calc
          _≤(t/r)*(2*a):=mul_le_mul_of_nonneg_left (show a+l i≤2*a by linarith [ha i]) (div_nonneg tp rp.le)
          _=2*v:=by unfold v;ring
      have e2:0≤(a-l i)*(1-(t/r)*(a+l i)):=mul_nonneg (sub_nonneg.mpr (ha i)) (by linarith)
      linarith
  have rloss:0<r-a*t:=by
    have e:r*v=a*t:=by unfold v;field_simp [rp.ne'] <;> ring
    have e2:r*v≤r/2:=by nlinarith only [mul_le_mul_of_nonneg_left vHalf rp.le]
    linarith
  have Wlower:(r-a*t)^2≤W:=by
    calc
      (r-a*t)^2=(1-v)^2*(∑i∈univ.erase p,l i^2):=by
        rw [←rsum];unfold v;field_simp [rp.ne'] <;> ring
      _=∑i∈univ.erase p,(1-v)^2*l i^2:=by rw [Finset.mul_sum]
      _≤∑i∈univ.erase p,(μ i)^2:=by
        apply sum_le_sum;intro i hi
        have ge:1-v≤f i:=by
          simp only [f,ite_eq_right (mem_erase.mp hi).1,v]
          exact sub_le_sub_left (div_le_div_of_nonneg_right (by simpa [mul_comm] using mul_le_mul_of_nonneg_left (ha i) tp) rp.le) 1
        change _≤(l i*f i)^2
        rw [mul_pow,mul_comm ((l i)^2)]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) ge 2) (sq_nonneg _)
      _≤W:=sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun i _ _=>sq_nonneg _)
  have Wp:0<W:=(sq_pos_of_pos rloss).trans_le Wlower
  refine ⟨f,dev,ne,Wp,?_⟩
  intro hT
  change 0≤T at hT
  have Tbd:T≤q*(r-a*t):=score.trans_le scoreBound
  have qsq:q^2=S⁻¹-1:=by rw [q2];field_simp [sPos.ne'] <;> ring
  constructor
  · change T^2≤(S⁻¹-1)*W
    rw [←qsq]
    have e:=pow_le_pow_left₀ hT Tbd 2
    rw [mul_pow] at e
    exact e.trans (mul_le_mul_of_nonneg_left Wlower (sq_nonneg q))
  · intro i
    change μ i*T≤W
    have aPos:0≤a*(1-v):=mul_nonneg ap.le (by linarith)
    have eq:r*(1-v)=r-a*t:=by unfold v;field_simp [rp.ne'] <;> ring
    have e: a*(1-v)*(q*(r-a*t))=(a*q/r)*(r-a*t)^2:=by
      rw [show 1-v=(r-a*t)/r from (eq_div_iff rp.ne').2 (by rw [mul_comm];exact eq)]
      ring
    calc
      μ i*T≤a*(1-v)*T:=mul_le_mul_of_nonneg_right (μupper i) hT
      _≤a*(1-v)*(q*(r-a*t)):=mul_le_mul_of_nonneg_left Tbd aPos
      _=(a*q/r)*(r-a*t)^2:=e
      _≤1*(r-a*t)^2:=mul_le_mul_of_nonneg_right ((div_le_one rp).mpr (by simpa [mul_comm] using rge)) (sq_nonneg _)
      _≤W:=by rw [one_mul];exact Wlower
#print axioms unclipped_spectral_perturbation
end
end SchmidtTwo
