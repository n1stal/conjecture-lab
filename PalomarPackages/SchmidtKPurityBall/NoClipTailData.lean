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
variable {K:Type*}[Fintype K][DecidableEq K]

def noClipTailConstant(k:ℕ):ℝ:=1+8*((k:ℝ)+1)^3
def noClipNormConstant(k:ℕ):ℝ:=8*((k:ℝ)+1)^2
def noClipTopConstant(k:ℕ):ℝ:=4*((k:ℝ)+1)^3

/-- Once the top slot is forced close to S by the optimized gap,
the original residual list (not the perturbed list) already has
effective rank close to k-1 and uniform normalization proximity. -/
theorem no_clip_tail_estimates(k:ℕ)(hk:2≤k)(hd:k<Fintype.card K)
    (l:K→ℝ)(p:K)(hγ:spectralGammaCondition k l)
    (ha:∀i,l i≤l p)(ha0:0<l p)(hneg:∃i,l i<0)
    (hnc:l p≤∑i,l i^2)(hhalf:(∑i,l i^2)≤1/2)
    (e:ℝ)(he:0≤e)(he1:e≤1)(hL:(∑i,l i^2)⁻¹≤(k:ℝ)+e):
    let F:=univ.erase p
    let S:=∑i,l i^2
    let T:=∑i∈F,l i
    let R:=∑i∈F,l i^2
    let y:=fun i=>(T/R)*l i
    let L:=T^2/R
    0<T∧0<R∧(∃i∈F,y i<0)∧(∀i∈F,y i≤1)∧
    gamma k F y∧L=∑i∈F,y i∧L=∑i∈F,y i^2∧
    ((k:ℝ)-1)≤L∧L≤(k:ℝ)-1+noClipTailConstant k*e∧
    (∑i∈F,(l i/S-y i)^2)≤noClipNormConstant k*e∧
    (l p/S-1)^2≤noClipTopConstant k*e:=by
  let F:=univ.erase p
  let S:ℝ:=∑i,l i^2
  let a:ℝ:=l p
  let T:ℝ:=∑i∈F,l i
  let R:ℝ:=∑i∈F,l i^2
  let y(i:K):ℝ:=(T/R)*l i
  let L:ℝ:=T^2/R
  let c:ℝ:=(k:ℝ)+1
  have cp:0<c:=by unfold c;positivity
  have ap:0<a:=ha0
  have aS:a≤S:=hnc
  have Sp:0<S:=ap.trans_le aS
  have S2:S≤1/2:=hhalf
  have ht:T=1-a:=by have h:=split_sum p l;rw [hγ.1] at h;change 1=a+T at h;linarith only [h]
  have hR:R=S-a^2:=by have h:=split_sum p (fun i=>l i^2);change S=a^2+R at h;linarith only [h]
  have Tp:0<T:=by rw [ht];linarith
  have a2:a^2≤S^2:=(sq_le_sq₀ ap.le Sp.le).mpr aS
  have Ssq:S^2≤S/2:=by nlinarith only [mul_nonneg Sp.le (show 0≤1/2-S by linarith)]
  have Rlo:S/2≤R:=by linarith only [a2,Ssq,hR]
  have Rp:0<R:=(by linarith:0<S/2).trans_le Rlo
  have ng:∃i∈F,l i<0:=by
    obtain ⟨i,hi⟩:=hneg
    have h:i≠p:=by intro he;subst i;exact (not_lt_of_ge ap.le) hi
    exact ⟨i,mem_erase.mpr ⟨h,mem_univ _⟩,hi⟩
  have hYneg:∃i∈F,y i<0:=by
    obtain ⟨i,hi,hl⟩:=ng
    exact ⟨i,hi,mul_neg_of_pos_of_neg (div_pos Tp Rp) hl⟩
  have maxTail:∀i∈F,l i*T≤R:=by
    intro i hi
    have e1:=mul_le_mul_of_nonneg_right (ha i) Tp.le
    change l i*T≤a*T at e1
    have e2:a*T≤R:=by rw [ht,hR];nlinarith only [aS]
    exact e1.trans e2
  have yMax:∀i∈F,y i≤1:=by
    intro i hi
    unfold y
    rw [div_mul_eq_mul_div]
    apply (div_le_one Rp).mpr
    simpa only [mul_comm] using maxTail i hi
  have gF:gamma k F l:=zero_slot_gamma hγ p
  have gY:gamma k F y:=gamma_scale gF (T/R) (div_nonneg Tp.le Rp.le)
  have hFc:k≤F.card:=by unfold F;rw [card_erase_of_mem (mem_univ p),card_univ];omega
  have llo:((k:ℝ)-1)≤L:=gamma_effective_rank hk hFc gF ng T R rfl rfl Tp Rp maxTail
  have lsum:L=∑i∈F,y i:=by unfold L y;rw [←Finset.mul_sum,show (∑i∈F,l i)=T from rfl];field_simp
  have lsq:L=∑i∈F,y i^2:=by
    unfold y L
    simp_rw [mul_pow,←Finset.mul_sum]
    rw [show (∑i∈F,l i^2)=R from rfl]
    field_simp
  have gap:(S-a)^2≤4*c*e:=optimized_spectral_gap k hk hd.le l p hγ.1 ha ha0 hnc hhalf hneg hγ e he he1 hL
  have hSlo:1≤c*S:=by
    have hL':S⁻¹≤(k:ℝ)+e:=hL
    have g:S⁻¹≤c:=by unfold c;linarith only [hL',he1]
    have g2:=mul_le_mul_of_nonneg_right g Sp.le
    rwa [inv_mul_cancel₀ Sp.ne'] at g2
  have hRlo:1≤2*c*R:=by
    nlinarith only [mul_le_mul_of_nonneg_left Rlo cp.le,hSlo]
  have hSR:1≤2*c^2*(S*R):=by
    have g:=mul_le_mul hSlo hRlo (by norm_num:0≤(1:ℝ)) (by positivity:0≤c*S)
    nlinarith only [g]
  have hSS:1≤c^2*S^2:=by
    have g:=mul_le_mul hSlo hSlo (by norm_num:0≤(1:ℝ)) (by positivity:0≤c*S)
    nlinarith only [g]
  have LF:L=S⁻¹-1+(S-a)^2/(S*R):=by
    unfold L
    rw [ht,hR]
    have h:S-a^2≠0:=by rw [←hR];exact Rp.ne'
    field_simp [Sp.ne',h]
    ring
  have frac:(S-a)^2/(S*R)≤8*c^3*e:=by
    apply (div_le_iff₀ (mul_pos Sp Rp)).mpr
    have g:=mul_le_mul_of_nonneg_left hSR (by positivity:0≤4*c*e)
    nlinarith only [g,gap]
  have lhi:L≤(k:ℝ)-1+noClipTailConstant k*e:=by
    rw [LF]
    have hL':S⁻¹≤(k:ℝ)+e:=hL
    change _≤(k:ℝ)-1+(1+8*c^3)*e
    nlinarith only [hL',frac]
  have diff:(∑i∈F,(l i/S-y i)^2)=(a/S)^2*((S-a)^2/R):=by
    have e1(i:K):l i/S-y i=(a*(S-a)/(S*R))*l i:=by
      unfold y
      rw [ht,hR]
      have h:S-a^2≠0:=by rw [←hR];exact Rp.ne'
      field_simp [Sp.ne',h]
      ring
    simp_rw [e1,mul_pow,←Finset.mul_sum]
    rw [show (∑i∈F,l i^2)=R from rfl]
    field_simp [Sp.ne',Rp.ne']
  have df:(S-a)^2/R≤8*c^2*e:=by
    apply (div_le_iff₀ Rp).mpr
    have h:=mul_le_mul_of_nonneg_left hRlo (by positivity:0≤4*c*e)
    nlinarith only [h,gap]
  have topS:(a/S)^2≤1:=by
    have hh:0≤a/S:=div_nonneg ap.le Sp.le
    have h1:a/S≤1:=(div_le_one Sp).mpr aS
    nlinarith only [mul_nonneg hh (sub_nonneg.mpr h1),h1]
  have df2:(∑i∈F,(l i/S-y i)^2)≤noClipNormConstant k*e:=by
    rw [diff]
    calc
      _≤1*((S-a)^2/R):=mul_le_mul_of_nonneg_right topS (div_nonneg (sq_nonneg _) Rp.le)
      _≤_:=by rw [one_mul];exact df
  have top:(l p/S-1)^2≤noClipTopConstant k*e:=by
    change (a/S-1)^2≤4*c^3*e
    have eq:(a/S-1)^2=(S-a)^2/S^2:=by field_simp [Sp.ne'];ring
    rw [eq]
    apply (div_le_iff₀ (sq_pos_of_pos Sp)).mpr
    have h:=mul_le_mul_of_nonneg_left hSS (by positivity:0≤4*c*e)
    nlinarith only [h,gap]
  exact ⟨Tp,Rp,hYneg,yMax,gY,lsum,lsq,llo,lhi,df2,top⟩

theorem append_top_slot_bound(l y:K→ℝ)(p:K)(w:Finset K)
    (hw:w⊆univ.erase p)(d t s:ℝ)
    (hDiff:∑i∈univ.erase p,(l i-y i)^2≤d)
    (hTop:(l p-1)^2≤t)
    (hTail:∑i∈univ.erase p,(y i-(if i∈w then 1 else 0))^2≤s):
    (∑i,(l i-(if i∈insert p w then 1 else 0))^2)≤t+2*d+2*s:=by
  have e:(∑i∈univ.erase p,(l i-(if i∈insert p w then 1 else 0))^2)≤
      2*(∑i∈univ.erase p,(l i-y i)^2)+2*(∑i∈univ.erase p,(y i-(if i∈w then 1 else 0))^2):=by
    rw [Finset.mul_sum,Finset.mul_sum,←sum_add_distrib]
    apply sum_le_sum
    intro i hi
    have he:(i∈insert p w)↔i∈w:=by simp [(mem_erase.mp hi).1]
    simp only [he]
    nlinarith only [sq_nonneg ((l i-y i)-(y i-(if i∈w then 1 else 0)))]
  rw [split_sum p (fun i=>(l i-(if i∈insert p w then 1 else 0))^2)]
  simp only [mem_insert_self,ite_true]
  linarith

end
end SchmidtTwo
#print axioms SchmidtTwo.no_clip_tail_estimates
#print axioms SchmidtTwo.append_top_slot_bound
