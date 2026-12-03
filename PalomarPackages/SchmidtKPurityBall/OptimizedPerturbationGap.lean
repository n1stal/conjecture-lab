module
public import SNkGammaConcentration
public import SNkSpectral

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
set_option maxHeartbeats 1000000
variable {K:Type*}[Fintype K][DecidableEq K]

/-- Quantitative refinement of the sealed v2 unclipped_spectral_perturbation
calculation. Retains its exact optimized radius-one perturbation (replayed
below with stronger conclusion), and extracts stability of the largest
original eigenvalue from the lower effective-rank inequality. -/
theorem optimized_spectral_gap (k:ℕ)(hk:2≤k)(kd:k≤Fintype.card K)
    (l:K→ℝ)(p:K)
    (ht:(∑i,l i)=1)(ha:∀i,l i≤l p)(ha0:0<l p)
    (hnc:l p≤∑i,l i^2)(hs:(∑i,l i^2)≤1/2)
    (hneg:∃i,l i<0)(hγ:spectralGammaCondition k l)
    (ε:ℝ)(hε:0≤ε)(hε1:ε≤1)(hL:(∑i,l i^2)⁻¹≤(k:ℝ)+ε):
    ((∑i,l i^2)-l p)^2≤4*((k:ℝ)+1)*ε:=by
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
  have gm:gamma k univ μ:=hγ.2 f dev.le
  have hT:0≤T:=by
    have e:=gm 1 (by omega)
    rw [elementary_one] at e
    exact e
  have Tp:0<T:=by
    have eq:=elementary_two univ μ
    have en:=gm 2 hk
    change 2*elementary univ μ 2=T^2-W at eq
    by_contra! non
    have tz:T=0:=le_antisymm non hT
    rw [tz,zero_pow (by decide:2≠0)] at eq
    linarith
  have Tbd:T≤q*(r-a*t):=score.trans_le scoreBound
  have qsq:q^2=S⁻¹-1:=by rw [q2];field_simp [sPos.ne'] <;> ring
  have umax(i:K):μ i*T≤W:=by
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
  have negmu:∃i∈(univ:Finset K),μ i<0:=by simpa using ne
  have lb:=gamma_effective_rank hk (by simpa using kd) gm negmu T W rfl rfl Tp Wp
    (fun i _=>umax i)
  have lower:((k:ℝ)-1)*W≤T^2:=(le_div_iff₀ Wp).mp lb
  let d:=r-a*t
  have dp:0<d:=rloss
  have dR:d≤r:=by unfold d;linarith [mul_nonneg ap.le tp]
  have r1:r≤1:=by
    apply (sq_le_sq₀ rp.le zero_le_one).mp
    nlinarith only [r2,sHalf,sq_nonneg a]
  have d1:d≤1:=dR.trans r1
  have kn:0≤(k:ℝ)-1:=by
    have e:(1:ℝ)≤k:=by exact_mod_cast (show 1≤k by omega)
    linarith
  have dlow:((k:ℝ)-1)*d^2≤T^2:=
    (mul_le_mul_of_nonneg_left Wlower kn).trans lower
  have hL':S⁻¹≤(k:ℝ)+ε:=hL
  have qup:q^2≤(k:ℝ)-1+ε:=by
    rw [qsq]
    linarith
  have gapn:0≤q*d-T:=sub_nonneg.mpr Tbd
  have dd:(q*d-T)*(q*d+T)≤ε*d^2:=by
    have h:=mul_le_mul_of_nonneg_right qup (sq_nonneg d)
    nlinarith only [h,dlow]
  have dq:d≤q*d+T:=by
    have e:=mul_le_mul_of_nonneg_right qg dp.le
    nlinarith only [e,hT]
  have gap1:(q*d-T)*d≤ε*d^2:=(mul_le_mul_of_nonneg_left dq gapn).trans dd
  have gap2:q*d-T≤ε*d:=by
    apply le_of_mul_le_mul_right _ dp
    simpa only [pow_two,mul_assoc] using gap1
  have gap:q*d-T≤ε:=gap2.trans (by nlinarith only [mul_le_mul_of_nonneg_left d1 hε])
  have gapEq:q*d-T=g-(1-q*r):=by unfold d;rw [score];linarith [comb]
  let β:=1-a-q*r
  have bn:0≤β:=by unfold β;linarith [qrg]
  have gbd:g+1-q*r≤2:=by nlinarith [mul_nonneg qn rp.le]
  have hGG:2*q*r*β≤2*ε:=by
    have ee:g^2-(1-q*r)^2=(g-(1-q*r))*(g+1-q*r):=by ring
    change 2*q*r*(1-a-q*r)≤_
    rw [←gg,ee,←gapEq]
    calc
      _≤(q*d-T)*2:=mul_le_mul_of_nonneg_left gbd gapn
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right gap (by norm_num:0≤(2:ℝ))]
  have klo:0≤(k:ℝ)+1:=by positivity
  have Slo:1≤((k:ℝ)+1)*S:=by
    calc
      _=S⁻¹*S:=(inv_mul_cancel₀ sPos.ne').symm
      _≤((k:ℝ)+1)*S:=mul_le_mul_of_nonneg_right (by linarith [hL']) sPos.le
  have rS:S/2≤r:=by
    nlinarith only [r2,a2,Ssq,mul_nonneg rp.le (sub_nonneg.mpr r1)]
  have qrS:S≤2*q*r:=by
    nlinarith only [rS,mul_nonneg rp.le (sub_nonneg.mpr qg)]
  have qrscale:1≤((k:ℝ)+1)*(2*q*r):=
    Slo.trans (mul_le_mul_of_nonneg_left qrS klo)
  have bb:β≤2*((k:ℝ)+1)*ε:=by
    calc
      _=1*β:=by ring
      _≤(((k:ℝ)+1)*(2*q*r))*β:=mul_le_mul_of_nonneg_right qrscale bn
      _=((k:ℝ)+1)*(2*q*r*β):=by ring
      _≤((k:ℝ)+1)*(2*ε):=mul_le_mul_of_nonneg_left hGG klo
      _ = _ := by ring
  have βplus:1-a+q*r≤2:=by linarith [qrg]
  have hres:(S-a)^2/S≤4*((k:ℝ)+1)*ε:=by
    rw [←aqrgap]
    calc
      _=β*(1-a+q*r):=by unfold β;ring
      _≤β*2:=mul_le_mul_of_nonneg_left βplus bn
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right bb (by norm_num:0≤(2:ℝ))]
  have hres':(S-a)^2≤(4*((k:ℝ)+1)*ε)*S:=(div_le_iff₀ sPos).mp hres
  exact hres'.trans (by nlinarith only [mul_le_mul_of_nonneg_left (show S≤1 by linarith) (by positivity:0≤4*((k:ℝ)+1)*ε)])
#print axioms optimized_spectral_gap
end
end SchmidtTwo
