module
public import SN2SpectralReal
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Tactic.FunProp

@[expose] public section
open Finset Set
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
def clip(t a:ℝ):ℝ:=max (1-t*a) 0
def clipScore(l:K→ℝ)(t:ℝ):ℝ:=∑i,l i*clip t (l i)
theorem clipScore_cont(l:K→ℝ):Continuous (clipScore l):=by
  unfold clipScore clip
  apply continuous_finsetSum
  intro i _
  fun_prop
theorem clipScore_zero(l:K→ℝ)(ht:∑i,l i=1):clipScore l 0=1:=by
  simpa [clipScore,clip] using ht
theorem clip_bound (t a:ℝ)(ht:0≤t):a*clip t a≤|a|:=by
  by_cases h:0≤a
  · have hi:clip t a≤1:=by
      unfold clip
      exact max_le (by linarith [mul_nonneg ht h]) (by norm_num)
    rw [abs_of_nonneg h]
    simpa using mul_le_mul_of_nonneg_left hi h
  · have h0:a≤0:=le_of_not_ge h
    exact (mul_nonpos_of_nonpos_of_nonneg h0 (le_max_right _ _)).trans (abs_nonneg _)
theorem clipScore_has_root(l:K→ℝ)(ht:∑i,l i=1)(hn:∃i,l i<0):
    ∃t:ℝ,0<t∧clipScore l t=0:=by
  obtain ⟨p,hp⟩:=hn
  let L:ℝ:=∑i,|l i|
  have LP:0≤L:=sum_nonneg fun i _=>abs_nonneg _
  let T:ℝ:=(L+1)/(l p)^2
  have Tp:0<T:=div_pos (by linarith) (sq_pos_of_ne_zero hp.ne)
  have e:clip T (l p)=1-T*l p:=by
    unfold clip
    exact max_eq_left (by linarith [mul_nonpos_of_nonneg_of_nonpos Tp.le hp.le])
  have score:clipScore l T<0:=by
    unfold clipScore
    rw [SchmidtTwo.split_sum p (fun i=>l i*clip T (l i)),e]
    have bound:(∑i∈univ.erase p,l i*clip T (l i))≤L:=by
      apply le_trans (sum_le_sum (fun i _=>clip_bound T (l i) Tp.le))
      exact sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun i _ _=>abs_nonneg _)
    have Tmul:T*(l p)^2=L+1:=div_mul_cancel₀ _ (pow_ne_zero 2 hp.ne)
    nlinarith only [bound,Tmul,hp]
  have z:0∈Icc (clipScore l T) (clipScore l 0):=⟨score.le,by rw [clipScore_zero l ht];norm_num⟩
  obtain ⟨t,hI,hz⟩:=intermediate_value_Icc' Tp.le (clipScore_cont l).continuousOn z
  have tp:0<t:=by
    apply lt_of_le_of_ne hI.1
    intro e
    have h0:clipScore l 0=0:=e.symm ▸ hz
    rw [clipScore_zero l ht] at h0
    norm_num at h0
  exact ⟨t,tp,hz⟩

/-- Exact closest nonnegative point on the spectral zero-score hyperplane. -/
theorem clip_closest (l y:K→ℝ)(t:ℝ)(ht:0≤t)(hclip:clipScore l t=0)
    (hy:∀i,0≤y i)(hscore:∑i,l i*y i=0):
    (∑i,(clip t (l i)-1)^2)≤∑i,(y i-1)^2:=by
  have each(i:K):(clip t (l i)-1)^2≤(y i-1)^2+2*t*l i*(y i-clip t (l i)):=by
    unfold clip
    by_cases h:0≤1-t*l i
    · rw [max_eq_left h]
      nlinarith only [sq_nonneg (y i-(1-t*l i))]
    · rw [max_eq_right (le_of_not_ge h)]
      have e:0≤y i*(t*l i-1):=mul_nonneg (hy i) (by linarith)
      nlinarith only [e,sq_nonneg (y i)]
  have e:=sum_le_sum (s:=univ) fun i _=>each i
  rw [sum_add_distrib] at e
  have r:(∑i,2*t*l i*(y i-clip t (l i)))=0:=by
    have eq(i:K):2*t*l i*(y i-clip t (l i))=(2*t)*(l i*y i-l i*clip t (l i)):=by ring
    simp_rw [eq]
    rw [←Finset.mul_sum,sum_sub_distrib,hscore,show (∑i,l i*clip t (l i))=0 from hclip]
    ring
  rw [r,add_zero] at e
  exact e

theorem negative_to_zero (l y:K→ℝ)(ht:∑i,l i=1)(hy:∀i,0≤y i)
    (hscore:∑i,l i*y i<0)(R:ℝ)(Rp:0<R)(hR:(∑i,(y i-1)^2)≤R):
    ∃z:K→ℝ,(∀i,0≤z i)∧(∑i,l i*z i)=0∧(∑i,(z i-1)^2)<R:=by
  let c:ℝ:=∑i,l i*y i
  let t:ℝ:=(1-c)⁻¹
  have tp:0<t:=inv_pos.mpr (by linarith)
  have tl:t<1:=by
    dsimp [t]
    rw [←one_div]
    exact (div_lt_iff₀ (by linarith :0<1-c)).mpr (by linarith)
  let z(i:K):ℝ:=1+t*(y i-1)
  have zp:∀i,0≤z i:=fun i=>by
    have e:=mul_nonneg tp.le (hy i)
    dsimp [z]
    nlinarith only [tl,e]
  have score:(∑i,l i*z i)=0:=by
    have eq:∀i,l i*z i=l i+t*(l i*y i-l i):=by intro i;unfold z;ring
    simp_rw [eq,sum_add_distrib,←Finset.mul_sum,sum_sub_distrib,ht]
    change 1+t*(c-1)=0
    unfold t
    field_simp [show 1-c≠0 by linarith] <;> ring
  have dist:(∑i,(z i-1)^2)=t^2*(∑i,(y i-1)^2):=by
    rw [Finset.mul_sum]
    apply sum_congr rfl;intro i _
    unfold z
    ring
  have lt:t^2<1:=by
    have e:=mul_pos (sub_pos.mpr tl) (by linarith :0<1+t)
    nlinarith only [e]
  have bound:t^2*(∑i,(y i-1)^2)<R:=
    (mul_le_mul_of_nonneg_left hR (sq_nonneg _)).trans_lt (by
      simpa using mul_lt_mul_of_pos_right lt Rp)
  exact ⟨z,zp,score,dist.trans_lt bound⟩

def freeSet(l:K→ℝ)(t:ℝ):Finset K:=univ.filter fun i=>0<1-t*l i
def clipSet(l:K→ℝ)(t:ℝ):Finset K:=univ.filter fun i=>1-t*l i≤0
theorem clip_free_complement(l:K→ℝ)(t:ℝ):(univ:Finset K)\clipSet l t=freeSet l t:=by
  ext i;simp [clipSet,freeSet,not_le]
theorem free_clip_value(l:K→ℝ)(t:ℝ){i:K}(hi:i∈freeSet l t):clip t (l i)=1-t*l i:=by
  unfold freeSet at hi
  exact max_eq_left (mem_filter.mp hi).2.le
theorem clipped_value(l:K→ℝ)(t:ℝ){i:K}(hi:i∈clipSet l t):clip t (l i)=0:=by
  unfold clipSet at hi
  exact max_eq_right (mem_filter.mp hi).2
theorem neg_free(l:K→ℝ)(t:ℝ)(ht:0≤t){i:K}(hi:l i<0):i∈freeSet l t:=by
  unfold freeSet
  apply mem_filter.mpr
  exact ⟨Finset.mem_univ i,by linarith [mul_nonpos_of_nonneg_of_nonpos ht hi.le]⟩
theorem clipped_score_sum(l:K→ℝ)(t:ℝ):
    clipScore l t=(∑i∈freeSet l t,l i)-t*(∑i∈freeSet l t,l i^2):=by
  have eq:clipScore l t=∑i∈freeSet l t,l i*(1-t*l i):=by
    unfold clipScore freeSet
    rw [Finset.sum_filter]
    apply sum_congr rfl;intro i _
    by_cases hi:0<1-t*l i
    · simp [hi,clip,max_eq_left hi.le]
    · simp [hi,clip,max_eq_right (le_of_not_gt hi)]
  rw [eq]
  have e:∀i,l i*(1-t*l i)=l i-t*l i^2:=by intro i;ring
  simp_rw [e,sum_sub_distrib,←Finset.mul_sum]
theorem clipped_distance_sum(l:K→ℝ)(t:ℝ):
    (∑i,(clip t (l i)-1)^2)=(clipSet l t).card+t^2*(∑i∈freeSet l t,l i^2):=by
  have e:=Finset.sum_filter_add_sum_filter_not univ (fun i=>1-t*l i≤0) (fun i=>(clip t (l i)-1)^2)
  have n:(univ.filter fun i=>¬1-t*l i≤0)=freeSet l t:=by ext i;simp [freeSet,not_le]
  rw [n] at e
  change (∑i∈clipSet l t,(clip t (l i)-1)^2)+(∑i∈freeSet l t,(clip t (l i)-1)^2)=_ at e
  rw [←e]
  have a:(∑i∈clipSet l t,(clip t (l i)-1)^2)=((clipSet l t).card:ℝ):=by
    rw [Finset.card_eq_sum_ones,Nat.cast_sum]
    apply sum_congr rfl;intro i hi
    rw [clipped_value l t hi]
    norm_num
  have b:(∑i∈freeSet l t,(clip t (l i)-1)^2)=t^2*(∑i∈freeSet l t,l i^2):=by
    rw [Finset.mul_sum]
    apply sum_congr rfl;intro i hi
    rw [free_clip_value l t hi]
    ring
  rw [a,b]

/-- The exact clipped support, residual nonPSD property, and effective rank
bound needed by the all-k theorem. -/
theorem closest_clip_data (l y:K→ℝ)(ht:∑i,l i=1)(hy:∀i,0≤y i)
    (hn:∑i,l i*y i<0)(R:ℝ)(Rp:0<R)(hR:(∑i,(y i-1)^2)≤R):
    ∃t:ℝ,0<t∧
      (let F:=freeSet l t
       let M:=clipSet l t
       let T:=∑i∈F,l i
       let S:=∑i∈F,l i^2
       0<T∧0<S∧(∃i∈F,l i<0)∧(∀i∈F,l i*T≤S)∧
         ((M.card:ℝ)+T^2/S<R)):=by
  have hneg:∃i,l i<0:=by
    by_contra! h
    exact (not_lt_of_ge (sum_nonneg fun i _=>mul_nonneg (h i) (hy i))) hn
  obtain ⟨z,hz,hscore,hzR⟩:=negative_to_zero l y ht hy hn R Rp hR
  obtain ⟨t,tp,ts⟩:=clipScore_has_root l ht hneg
  have d:(∑i,(clip t (l i)-1)^2)<R:=(clip_closest l z t tp.le ts hz hscore).trans_lt hzR
  let F:=freeSet l t
  let M:=clipSet l t
  let T:ℝ:=∑i∈F,l i
  let S:ℝ:=∑i∈F,l i^2
  obtain ⟨p,hnp⟩:=hneg
  have hp:p∈F:=neg_free l t tp.le hnp
  have Sp:0<S:=(sq_pos_of_ne_zero hnp.ne).trans_le (single_le_sum (fun i _=>sq_nonneg _) hp)
  have traceEq:T=t*S:=by
    rw [clipped_score_sum] at ts
    exact sub_eq_zero.mp ts
  have Tp:0<T:=by rw [traceEq];exact mul_pos tp Sp
  have maxBound:∀i∈F,l i*T≤S:=by
    intro i hi
    have e:0<1-t*l i:=(mem_filter.mp hi).2
    have q:t*l i≤1:=by linarith
    rw [traceEq]
    calc
      _=S*(t*l i):=by ring
      _≤S*1:=mul_le_mul_of_nonneg_left q Sp.le
      _=S:=mul_one _
  rw [clipped_distance_sum] at d
  change (M.card:ℝ)+t^2*S<R at d
  have eq:T^2/S=t^2*S:=by
    rw [traceEq]
    field_simp [Sp.ne'] <;> ring
  exact ⟨t,tp,Tp,Sp,⟨p,hp,hnp⟩,maxBound,by rw [eq];exact d⟩
#print axioms closest_clip_data
end
end SchmidtTwo
