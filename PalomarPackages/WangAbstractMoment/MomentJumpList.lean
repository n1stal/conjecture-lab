module
public import MomentTail
public import Mathlib.Data.Finset.Max
@[expose] public section
open Set Finset MeasureTheory
namespace WangMomentSharp
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

def listTail (l:List ℝ)(t:ℝ):ℝ:=
  (l.map (fun x=>(Ioc 0 |x|).indicator (fun _=>tailSign x) t)).sum
def listQuad (l:List ℝ):ℝ:=(l.map (fun x=>x^2)).sum
def rootStep (S:Finset ℝ)(t:ℝ):ℝ:=
  ∏ u∈S, if t≤u then (-1:ℝ) else 1

lemma rootStep_insert (S:Finset ℝ)(u t:ℝ)(hu:u∉S) : rootStep (insert u S) t=(if t≤u then (-1:ℝ) else 1)*rootStep S t:=by
  unfold rootStep
  rw [Finset.prod_insert hu]

lemma rootStep_sign (S:Finset ℝ)(t:ℝ):rootStep S t=1∨rootStep S t= -1:=by
  classical
  induction S using Finset.induction_on with
  | empty=>left;simp [rootStep]
  | insert u S hu ih=>
    rw [rootStep_insert S u t hu]
    rcases ih with hp|hn
    · by_cases ht:t≤u <;> simp [hp,ht]
    · by_cases ht:t≤u <;> simp [hn,ht]

lemma rootStep_one_of_above (S:Finset ℝ)(t:ℝ)(h:∀u∈S,u<t):rootStep S t=1:=by
  unfold rootStep
  apply Finset.prod_eq_one
  intro u hu
  simp [not_le.mpr (h u hu)]

lemma listTail_append (l m:List ℝ)(t:ℝ):
    listTail (l++m) t=listTail l t+listTail m t:=by simp [listTail,List.sum_append]
lemma listQuad_append (l m:List ℝ):listQuad (l++m)=listQuad l+listQuad m:=by simp [listQuad,List.sum_append]
lemma listTail_cons (x:ℝ)(l:List ℝ)(t:ℝ):
    listTail (x::l) t=(Ioc 0 |x|).indicator (fun _=>tailSign x) t+listTail l t:=by
  simp [listTail]
lemma listQuad_cons (x:ℝ)(l:List ℝ):listQuad (x::l)=x^2+listQuad l:=by simp [listQuad]
lemma tailSign_neg {x:ℝ}(hx:x≠0):tailSign (-x)= -tailSign x:=by
  by_cases hp:0<x
  · simp [tailSign,hp.le,not_le.mpr (neg_neg_of_pos hp)]
  · have hn:x<0:=lt_of_le_of_ne (le_of_not_gt hp) hx
    simp [tailSign,not_le.mpr hn,neg_nonneg.mpr hn.le]

lemma listTail_neg (l:List ℝ)(t:ℝ)(hn:∀x∈l,x≠0):
    listTail (l.map Neg.neg) t= -listTail l t:=by
  induction l with
  | nil=>simp [listTail]
  | cons x l ih=>
    rw [List.map_cons,listTail_cons,listTail_cons,ih (fun y hy=>hn y (List.mem_cons_of_mem _ hy)),abs_neg,
      tailSign_neg (hn x (List.mem_cons_self ..))]
    by_cases ht:t∈Ioc 0 |x| <;> simp [ht] <;> ring

lemma listQuad_neg (l:List ℝ):listQuad (l.map Neg.neg)=listQuad l:=by
  induction l with
  | nil=>rfl
  | cons x l ih=>rw [List.map_cons,listQuad_cons,listQuad_cons,ih];ring

/-- Produce two signed entries per simple positive root, by adding roots
from small to large. Each new maximum flips all previous signs and appends
two negative copies of that maximum; the signed tail telescopes exactly. -/
theorem root_jump_list (S:Finset ℝ)(hS:∀u∈S,0<u):
    ∃l:List ℝ,(∀x∈l,|x|∈S)∧listQuad l=2*∑u∈S,u^2∧
      ∀t:ℝ,0<t→listTail l t=rootStep S t-1:=by
  classical
  induction S using Finset.induction_on_max with
  | empty=>exact ⟨[],by simp,by simp [listQuad],fun t _=>by simp [listTail,rootStep]⟩
  | insert u S hu ih=>
    have hu0:0<u:=hS u (mem_insert_self _ _)
    have hn:u∉S:=fun h=>(lt_irrefl _ (hu u h)).elim
    obtain ⟨l,hl,hq,ht⟩:=ih (fun x hx=>hS x (mem_insert_of_mem hx))
    let L:=(-u)::(-u)::l.map Neg.neg
    have hl0:∀x∈l,x≠0:=by
      intro x hx h
      have hp:=hS |x| (mem_insert_of_mem (hl x hx))
      simp [h] at hp
    refine ⟨L,?_,?_,?_⟩
    · intro x hx
      simp only [L,List.mem_cons,List.mem_map] at hx
      rcases hx with h|h|⟨y,hy,rfl⟩
      · simp [h,abs_of_pos hu0]
      · simp [h,abs_of_pos hu0]
      · simpa only [abs_neg] using mem_insert_of_mem (hl y hy)
    · rw [show L=(-u)::(-u)::l.map Neg.neg from rfl,listQuad_cons,listQuad_cons,listQuad_neg,hq,
        sum_insert hn]
      ring
    · intro t ht0
      rw [show L=(-u)::(-u)::l.map Neg.neg from rfl,listTail_cons,listTail_cons,listTail_neg l t hl0,ht t ht0]
      rw [rootStep_insert S u t hn]
      rw [abs_neg,abs_of_pos hu0]
      simp only [tailSign,not_le.mpr (neg_neg_of_pos hu0),ite_eq_right,Set.mem_Ioc,ht0,true_and]
      by_cases huT:t≤u
      · simp [Set.indicator_of_mem,Set.mem_Ioc,ht0,huT];ring
      · have hAbove:rootStep S t=1:=rootStep_one_of_above S t (fun x hx=>(hu x hx).trans (lt_of_not_ge huT))
        simp [Set.indicator_of_notMem,Set.mem_Ioc,ht0,huT,hAbove]

lemma listTail_tuple (l:List ℝ)(t:ℝ):listTail l t=signedTail l.get t:=by
  unfold listTail signedTail
  have H:=congrArg (fun xs:List ℝ=>(xs.map (fun x=>(Ioc 0 |x|).indicator (fun _=>tailSign x) t)).sum) (List.ofFn_get l)
  simpa only [List.map_ofFn,List.sum_ofFn,Function.comp_def] using H.symm
lemma listQuad_tuple (l:List ℝ):listQuad l=∑i:Fin l.length,(l.get i)^2:=by
  unfold listQuad
  have H:=congrArg (fun xs:List ℝ=>(xs.map (fun x=>x^2)).sum) (List.ofFn_get l)
  simpa only [List.map_ofFn,List.sum_ofFn,Function.comp_def] using H.symm

#print axioms root_jump_list
end
end WangMomentSharp
