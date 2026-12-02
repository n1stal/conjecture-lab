module
public import MomentJumpWeighted
public import Mathlib.Algebra.Polynomial.Eval.Defs
@[expose] public section
open Set Finset MeasureTheory Polynomial
namespace WangMomentSharp
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

def jumpRootPoly (S:Finset ℝ):ℝ[X]:=∏ u∈S,(X-C (u^2))
lemma tailSign_mul {x y:ℝ}(hx:x≠0)(hy:y≠0):tailSign (x*y)=tailSign x*tailSign y:=by
  rcases lt_or_gt_of_ne hx with h|h <;> rcases lt_or_gt_of_ne hy with k|k
  · simp [tailSign,not_le.mpr h,not_le.mpr k,(mul_pos_of_neg_of_neg h k).le]
  · simp [tailSign,not_le.mpr h,k.le,not_le.mpr (mul_neg_of_neg_of_pos h k)]
  · simp [tailSign,h.le,not_le.mpr k,not_le.mpr (mul_neg_of_pos_of_neg h k)]
  · simp [tailSign,h.le,k.le,(mul_pos h k).le]
lemma jumpRootPoly_eval_ne (S:Finset ℝ)(t:ℝ)(ht:0<t)(hS:∀u∈S,0<u)(hn:t∉S):
    (jumpRootPoly S).eval (t^2)≠0:=by
  classical
  rw [jumpRootPoly,eval_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro u hu
  simp only [eval_sub,eval_X,eval_C]
  have h:=hS u hu
  have htu:t≠u:=fun he=>hn (he.symm ▸ hu)
  exact sub_ne_zero.mpr (by intro he;rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with he|he;exact htu he;linarith)
lemma jumpRootPoly_sign (S:Finset ℝ)(t:ℝ)(ht:0<t)(hS:∀u∈S,0<u)(hn:t∉S):
    tailSign ((jumpRootPoly S).eval (t^2))=rootStep S t:=by
  classical
  induction S using Finset.induction_on with
  | empty=>simp [jumpRootPoly,rootStep,tailSign]
  | insert u S hu ih=>
    have hu0:=hS u (mem_insert_self _ _)
    have htu:t≠u:=fun he=>hn (he.symm ▸ mem_insert_self _ _)
    have hnS:t∉S:=fun he=>hn (mem_insert_of_mem he)
    have hSP:∀x∈S,0<x:=fun x hx=>hS x (mem_insert_of_mem hx)
    have hz:(t^2-u^2)≠0:=by intro he;have he':t^2=u^2:=sub_eq_zero.mp he;rcases sq_eq_sq_iff_eq_or_eq_neg.mp he' with he'|he';exact htu he';linarith
    rw [jumpRootPoly,prod_insert hu,eval_mul,eval_sub,eval_X,eval_C,←jumpRootPoly,
      tailSign_mul hz (jumpRootPoly_eval_ne S t ht hSP hnS),ih hSP hnS,rootStep_insert S u t hu]
    by_cases h:t≤u
    · have hh:t<u:=lt_of_le_of_ne h htu
      have hq:t^2-u^2<0:=by nlinarith [mul_pos (sub_pos.mpr hh) (show 0<t+u by linarith)]
      simp [tailSign,h,not_le.mpr hq]
    · have hh:u<t:=lt_of_not_ge h
      have hq:0≤t^2-u^2:=by nlinarith [mul_pos (sub_pos.mpr hh) (show 0<t+u by linarith)]
      simp [tailSign,h,hq]
lemma listTail_nonpos (l:List ℝ)(t:ℝ)(ht:t≤0):listTail l t=0:=by
  induction l with
  | nil=>simp [listTail]
  | cons x l ih=>rw [listTail_cons,ih];simp [Set.indicator_of_notMem,Set.mem_Ioc,not_lt.mpr ht]
lemma weighted_jump_integral (S:Finset ℝ)(a b:ℝ)(H j:ℕ)(ha:1<a)(hb:0<b)(hb1:b<1)
    (hS:∀u∈S,0<u∧u<1)(l:List ℝ)
    (htail:∀t:ℝ,0<t→listTail l t=if t≤b then rootStep S t else if t≤1 then (H:ℝ)*rootStep S t else if t≤a then 1 else 0):
    (∑i:Fin l.length,(l.get i)^(2*j+1))/((2*j+1:ℕ):ℝ) =
      (∫ t in 0..1,(if b≤t then (H:ℝ) else 1)*tailSign ((jumpRootPoly S).eval (t^2))*t^(2*j))+
      ∫t in 1..a,t^(2*j):=by
  let f:ℝ→ℝ:=fun t=>t^(2*j)*signedTail l.get t
  have hf:Integrable f volume:=tail_integrable l.get j
  have h0a:(0:ℝ)≤a:=by linarith
  have hfSupp:f=(Ioc 0 a).indicator f:=by
    funext t
    by_cases h:t∈Ioc 0 a
    · simp [h]
    · rw [indicator_of_notMem h]
      dsimp [f]
      rw [←listTail_tuple]
      by_cases ht:0<t
      · have hA:¬t≤a:=fun he=>h ⟨ht,he⟩
        have h1:¬t≤1:=by linarith
        have hB:¬t≤b:=by linarith
        simp [htail t ht,hA,h1,hB]
      · simp [listTail_nonpos l t (le_of_not_gt ht)]
  have h1: (∫ t in 0..1,f t)=∫t in 0..1,(if b≤t then (H:ℝ) else 1)*tailSign ((jumpRootPoly S).eval (t^2))*t^(2*j):=by
    apply intervalIntegral.integral_congr_ae
    have hAE : ∀ᵐ t : ℝ ∂volume, t ∉ insert b S := MeasureTheory.ae_iff.mpr (by
      have he : {t:ℝ | ¬t ∉ insert b S} = (↑(insert b S):Set ℝ) := by ext t; simp only [Set.mem_ofPred_eq,Finset.mem_coe,not_not]
      rw [he]; exact (Finset.finite_toSet (insert b S)).measure_zero volume)
    filter_upwards [hAE] with t ht htI
    have htn:t∉insert b S:=ht
    have htb:t≠b:=fun he=>htn (he.symm ▸ mem_insert_self _ _)
    have hts:t∉S:=fun hh=>htn (mem_insert_of_mem hh)
    rw [Set.uIoc_of_le (by norm_num : (0:ℝ)≤1)] at htI
    dsimp [f]
    rw [←listTail_tuple,htail t htI.1,jumpRootPoly_sign S t htI.1 (fun u hu=>(hS u hu).1) hts]
    by_cases h:t≤b
    · have hh:¬b≤t:=not_le.mpr (lt_of_le_of_ne h htb)
      simp [h,hh];ring
    · have hh:b≤t:=(lt_of_not_ge h).le
      simp [h,hh,htI.2];ring
  have h2:(∫t in 1..a,f t)=∫t in 1..a,t^(2*j):=by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [] with t htI
    rw [Set.uIoc_of_le ha.le] at htI
    have ht:0<t:=by linarith [htI.1]
    dsimp[f]
    rw [←listTail_tuple,htail t ht]
    simp [show ¬t≤b by linarith [htI.1],not_le.mpr htI.1,htI.2]
  rw [←tail_integral_exact l.get j]
  change (∫ t,f t)=_
  calc
    _ = ∫t,(Ioc 0 a).indicator f t:=congrArg (fun g:ℝ→ℝ=>∫t,g t) hfSupp
    _ = ∫t in 0..a,f t:=by rw [integral_indicator measurableSet_Ioc,intervalIntegral.integral_of_le h0a]
    _ = (∫t in 0..1,f t)+ ∫t in 1..a,f t:= (intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable) (hf.intervalIntegrable)).symm
    _ = _:=by rw [h1,h2]

/-- Actual finite real vector with all required vanished odd moments, with
one distinguished entry a>1 and all remaining entries of magnitude ≤1. -/
theorem weighted_jump_tuple (S:Finset ℝ)(a b:ℝ)(H n:ℕ)(ha:1<a)(hb:0<b)(hb1:b<1)(hH:1≤H)
    (hS:∀u∈S,0<u∧u<1)
    (horth:∀j<n,(∫ t in 0..1,(if b≤t then (H:ℝ) else 1)*tailSign ((jumpRootPoly S).eval (t^2))*t^(2*j))+
      ∫t in 1..a,t^(2*j)=0):
    ∃ N:ℕ,∃τ:Fin N,∃v:Fin N→ℝ,v τ=a∧(∀i≠τ,|v i|≤1)∧(∀j<n,∑i,(v i)^(2*j+1)=0)∧
      (∑i,(v i)^2)≤a^2+2*(∑u∈S,u^2)+2*((H:ℝ)-1)*(((S.filter (b≤·)).card:ℝ)+1):=by
  obtain ⟨l,hl,hq,ht⟩:=weighted_jump_list S a b H ha hb hb1 hH hS
  let L:=a::l
  refine ⟨L.length,⟨0,by simp [L]⟩,L.get,rfl,?_,?_,?_⟩
  · intro i hi
    have hn:i.val≠0:=fun hh=>hi (Fin.ext hh)
    have hm:L.get i∈L:=List.get_mem _ _
    obtain ⟨k,hk⟩:=Nat.exists_eq_succ_of_ne_zero hn
    have hlt:k<l.length:=by simpa [L,hk] using i.isLt
    have hv:L.get i=l.get ⟨k,hlt⟩:=by cases i; simp_all [L,List.get_cons_succ]
    rw [hv]
    exact hl _ (List.get_mem _ _)
  · intro j hj
    have h:=weighted_jump_integral S a b H j ha hb hb1 hS L ht
    rw [horth j hj] at h
    exact (div_eq_zero_iff.mp h).resolve_right (by positivity)
  · rw [←listQuad_tuple]
    exact hq
#print axioms weighted_jump_tuple
end
end WangMomentSharp
