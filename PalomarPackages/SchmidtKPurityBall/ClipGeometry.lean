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
set_option maxHeartbeats 800000
variable {K:Type*}[Fintype K][DecidableEq K]

/-- Exact Pythagorean inequality even for negative pairing. The extra
off-diagonal physical Frobenius terms will be added separately. -/
theorem clip_negative_pythagorean(l y:K→ℝ)(t:ℝ)(ht:0≤t)
    (hs:clipScore l t=0)(hy:∀i,0≤y i)(hn:∑i,l i*y i≤0):
    (∑i,(clip t (l i)-1)^2)+(∑i,(y i-clip t (l i))^2)≤∑i,(y i-1)^2:=by
  have each(i:K):(clip t (l i)-1)^2+(y i-clip t (l i))^2≤
      (y i-1)^2+2*t*l i*(y i-clip t (l i)):=by
    unfold clip
    by_cases h:0≤1-t*l i
    · rw [max_eq_left h]
      ring_nf
      exact le_rfl
    · rw [max_eq_right (le_of_not_ge h)]
      nlinarith only [mul_nonneg (hy i) (show 0≤t*l i-1 by linarith)]
  have e:=sum_le_sum (s:=univ) (fun i _=>each i)
  rw [sum_add_distrib,sum_add_distrib] at e
  have eq:(∑i,2*t*l i*(y i-clip t (l i)))=2*t*(∑i,l i*y i):=by
    have q(i:K):2*t*l i*(y i-clip t (l i))=(2*t)*(l i*y i-l i*clip t (l i)):=by ring
    simp_rw [q,←Finset.mul_sum,sum_sub_distrib,show (∑i,l i*clip t (l i))=0 from hs,sub_zero]
  rw [eq] at e
  have neg:2*t*(∑i,l i*y i)≤0:=mul_nonpos_of_nonneg_of_nonpos (by positivity) hn
  linarith

/-- A zero-score clipped vector cannot lie in the open interior of a
certified PSD-relative radius ball: perturb a genuinely negative
coordinate a sufficiently small positive amount. -/
theorem clip_distance_lower(l:K→ℝ)(t R:ℝ)(ht:0≤t)(hp:clipScore l t=0)
    (hn:∃i,l i<0)(hRad:∀y:K→ℝ,(∀i,0≤y i)→(∑i,(y i-1)^2)≤R→0≤∑i,l i*y i):
    R≤∑i,(clip t (l i)-1)^2:=by
  by_contra! h
  let b(i:K):ℝ:=clip t (l i)
  let D:=∑i,(b i-1)^2
  have hD:D<R:=h
  obtain ⟨p,hpneg⟩:=hn
  let δ:=min 1 ((R-D)/(4*(|b p-1|+1)))
  have δp:0<δ:=by unfold δ;positivity
  have δ1:δ≤1:=min_le_left _ _
  have δbd:δ*(4*(|b p-1|+1))≤R-D:=by
    unfold δ
    apply (le_div_iff₀ (by positivity)).mp
    exact min_le_right _ _
  let y(i:K):ℝ:=b i+(if i=p then δ else 0)
  have hy:∀i,0≤y i:=by
    intro i
    have h1:0≤b i:=le_max_right _ _
    by_cases hi:i=p
    · unfold y;rw [ite_eq_left hi];exact add_nonneg h1 δp.le
    · unfold y;rw [ite_eq_right hi,add_zero];exact h1
  have enc:(∑i,(y i-1)^2)=D+2*δ*(b p-1)+δ^2:=by
    rw [split_sum p (fun i=>(y i-1)^2)]
    have eq:(∑i∈univ.erase p,(y i-1)^2)=∑i∈univ.erase p,(b i-1)^2:=by
      apply sum_congr rfl;intro i hi;simp [y,(mem_erase.mp hi).1]
    rw [eq,show D=(b p-1)^2+(∑i∈univ.erase p,(b i-1)^2) from split_sum p (fun i=>(b i-1)^2)]
    simp only [y,ite_true]
    ring
  have d2:2*δ*(b p-1)+δ^2≤δ*(4*(|b p-1|+1)):=by
    have h1:=mul_le_mul_of_nonneg_left (le_abs_self (b p-1)) δp.le
    have h2:=mul_le_mul_of_nonneg_left δ1 δp.le
    nlinarith only [h1,h2,mul_nonneg δp.le (abs_nonneg (b p-1))]
  have normY:(∑i,(y i-1)^2)≤R:=by rw [enc];linarith
  have score:(∑i,l i*y i)=δ*l p:=by
    unfold y
    simp only [mul_add,sum_add_distrib]
    have h0:(∑i,l i*b i)=0:=hp
    rw [h0,zero_add]
    have e(i:K):l i*(if i=p then δ else 0)=if i=p then l p*δ else 0:=by
      by_cases hi:i=p <;> simp [hi]
    simp_rw [e]
    simp [mul_comm]
  have hs:=hRad y hy normY
  rw [score] at hs
  exact (not_lt_of_ge hs) (mul_neg_of_pos_of_neg δp hpneg)

/-- Clipped root, exact residual norm balance and original-distance
formula, all from the literal zero-score clip function. -/
theorem normalized_clip_root_data(l:K→ℝ)(t:ℝ)(ht:0<t)(hscore:clipScore l t=0)
    (hn:∃i,l i<0):
    let F:=freeSet l t
    let M:=clipSet l t
    let T:=∑i∈F,l i
    let S:=∑i∈F,l i^2
    let x:=fun i=>t*l i
    let L:=t^2*S
    0<T∧0<S∧T=t*S∧(∃i∈F,x i<0)∧(∀i∈F,x i≤1)∧
    L=∑i∈F,x i∧L=∑i∈F,x i^2∧
    (∑i,(clip t (l i)-1)^2)=(M.card:ℝ)+L:=by
  let F:=freeSet l t
  let M:=clipSet l t
  let T:=∑i∈F,l i
  let S:=∑i∈F,l i^2
  let x (i:K):ℝ:=t*l i
  let L:=t^2*S
  obtain ⟨p,hpneg⟩:=hn
  have hp:p∈F:=neg_free l t ht.le hpneg
  have Sp:0<S:=(sq_pos_of_ne_zero hpneg.ne).trans_le
    (single_le_sum (f:=fun i=>l i^2) (fun _ _=>sq_nonneg _) hp)
  have eq:T=t*S:=by rw [clipped_score_sum] at hscore;exact sub_eq_zero.mp hscore
  have Tp:0<T:=by rw [eq];positivity
  have xs:∀i∈F,x i≤1:=by
    intro i hi
    have hh:0<1-t*l i:=(mem_filter.mp hi).2
    unfold x
    linarith
  have hsum:L=∑i∈F,x i:=by unfold x L;rw [←Finset.mul_sum,show (∑i∈F,l i)=T from rfl,eq];ring
  have hsq:L=∑i∈F,x i^2:=by unfold x L S;simp_rw [mul_pow,←Finset.mul_sum]
  exact ⟨Tp,Sp,eq,⟨p,hp,mul_neg_of_pos_of_neg ht hpneg⟩,xs,hsum,hsq,clipped_distance_sum l t⟩

end
end SchmidtTwo
#print axioms SchmidtTwo.clip_negative_pythagorean
#print axioms SchmidtTwo.clip_distance_lower
#print axioms SchmidtTwo.normalized_clip_root_data
