module
public import MomentJumpList
@[expose] public section
open Set Finset MeasureTheory
namespace WangMomentSharp
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

def repeatList (n:ℕ)(l:List ℝ):List ℝ:=(List.replicate n l).flatten
lemma listTail_repeat (n:ℕ)(l:List ℝ)(t:ℝ):listTail (repeatList n l) t=(n:ℝ)*listTail l t:=by
  induction n with
  | zero=>simp [repeatList,listTail]
  | succ n ih=>
    rw [show repeatList (n+1) l=l++repeatList n l by simp [repeatList,List.replicate_succ]]
    rw [listTail_append,ih]
    push_cast
    ring
lemma listQuad_repeat (n:ℕ)(l:List ℝ):listQuad (repeatList n l)=(n:ℝ)*listQuad l:=by
  induction n with
  | zero=>simp [repeatList,listQuad]
  | succ n ih=>
    rw [show repeatList (n+1) l=l++repeatList n l by simp [repeatList,List.replicate_succ]]
    rw [listQuad_append,ih]
    push_cast
    ring
lemma mem_repeatList {n:ℕ}{l:List ℝ}{x:ℝ}(h:x∈repeatList n l):x∈l:=by
  obtain ⟨a,ha,hx⟩:=List.mem_flatten.mp h
  exact (List.eq_of_mem_replicate ha) ▸ hx

lemma rootStep_filter_gt (S:Finset ℝ)(b t:ℝ)(ht:b<t):
    rootStep (S.filter (b<·)) t=rootStep S t:=by
  classical
  unfold rootStep
  rw [Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro u hu
  by_cases hb:b<u
  · simp [hb]
  · have hn:¬t≤u:=by linarith
    simp [hb,hn]
lemma rootStep_filter_const (S:Finset ℝ)(b t:ℝ)(ht:t≤b):
    rootStep (S.filter (b<·)) t=rootStep (S.filter (b<·)) b:=by
  unfold rootStep
  apply Finset.prod_congr rfl
  intro u hu
  have hbu: b<u:=(mem_filter.mp hu).2
  simp [ht.trans hbu.le,hbu.le]

lemma tailSign_mul_sign (s b:ℝ)(hs:s=1∨s= -1)(hb:0<b):
    |-s*b|=b∧tailSign (-s*b)= -s:=by
  rcases hs with h|h <;> rw [h] <;> simp [tailSign,abs_of_pos hb,abs_of_neg (neg_neg_of_pos hb),hb.le,not_le.mpr (neg_neg_of_pos hb)]

/-- Unweighted root list plus the high-weight correction. At a root equal
to b, the two contributions may be left separate; their squares give
exactly the same upper bound as merging the coincident jumps. -/
theorem weighted_jump_list (S:Finset ℝ)(a b:ℝ)(H:ℕ)
    (ha:1<a)(hb0:0<b)(hb1:b<1)(hH:1≤H)
    (hS:∀u∈S,0<u∧u<1):
    ∃ l:List ℝ,(∀x∈l,|x|≤1)∧
      listQuad (a::l)≤a^2+2*(∑u∈S,u^2)+2*((H:ℝ)-1)*(((S.filter (b≤·)).card:ℝ)+1)∧
      ∀t:ℝ,0<t→listTail (a::l) t=
        if t≤b then rootStep S t else if t≤1 then (H:ℝ)*rootStep S t
        else if t≤a then 1 else 0:=by
  classical
  obtain ⟨l,hl,hql,htl⟩:=root_jump_list S (fun u hu=>(hS u hu).1)
  let Sh:Finset ℝ:=S.filter (b<·)
  obtain ⟨m,hm,hqm,htm⟩:=root_jump_list Sh (fun u hu=>(hS u (mem_filter.mp hu).1).1)
  let s:=rootStep Sh b
  obtain ⟨hab,hsg⟩:=tailSign_mul_sign s b (rootStep_sign Sh b) hb0
  let c:List ℝ:=1::(-s*b)::m
  let L:=l++repeatList (H-1) c
  refine ⟨L,?_,?_,?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with h|h
    · exact (hS |x| (hl x h)).2.le
    · have hc:=mem_repeatList h
      simp only [c,List.mem_cons] at hc
      rcases hc with he|he|he
      · simp [he]
      · rw [he,hab];exact hb1.le
      · exact (hS |x| (mem_filter.mp (hm x he)).1).2.le
  · have hqc:listQuad c=1+b^2+2*∑u∈Sh,u^2:=by
      rw [show c=1::(-s*b)::m from rfl,listQuad_cons,listQuad_cons,hqm]
      have hs:s^2=1:=by rcases rootStep_sign Sh b with he|he <;> simp [s,he]
      nlinarith only [congrArg (fun t:ℝ=>t*b^2) hs]
    have hcard: (∑ u∈Sh,u^2)≤((S.filter (b≤·)).card:ℝ):=by
      have hh:Sh⊆S.filter (b≤·):=by intro x hx;exact mem_filter.mpr ⟨(mem_filter.mp hx).1,(mem_filter.mp hx).2.le⟩
      calc
        _≤(Sh.card:ℝ):=by
          convert Finset.sum_le_sum (s:=Sh) (fun x hx=>show x^2≤(1:ℝ) by
            have H:=hS x (mem_filter.mp hx).1
            nlinarith [mul_nonneg H.1.le (sub_nonneg.mpr H.2.le)]) using 1
          simp
        _≤_:=by exact_mod_cast Finset.card_le_card hh
    have hbc:b^2≤1:=by nlinarith [mul_nonneg hb0.le (sub_nonneg.mpr hb1.le)]
    rw [listQuad_cons,listQuad_append,listQuad_repeat,hql,hqc]
    push_cast [Nat.cast_sub hH]
    have hH':(0:ℝ)≤(H:ℝ)-1:=by exact sub_nonneg.mpr (by exact_mod_cast hH)
    have hsum:1+b^2+2*∑u∈Sh,u^2≤2*(((S.filter (b≤·)).card:ℝ)+1):=by linarith
    nlinarith [mul_le_mul_of_nonneg_left hsum hH']
  · intro t ht0
    have htbase:listTail (a::l) t=(if t≤a then rootStep S t else 0):=by
      rw [listTail_cons,htl t ht0,abs_of_pos (show 0<a by linarith)]
      by_cases ht:t≤a
      · simp [Set.indicator_of_mem,Set.mem_Ioc,ht0,ht,tailSign,show 0≤a by linarith]
      · have H1:rootStep S t=1:=rootStep_one_of_above S t (fun u hu=>by linarith [(hS u hu).2])
        simp [Set.indicator_of_notMem,Set.mem_Ioc,ht0,ht,H1]
    have htc:listTail c t=(if b<t∧t≤1 then rootStep S t else 0):=by
      rw [show c=1::(-s*b)::m from rfl,listTail_cons,listTail_cons,htm t ht0,hab,hsg]
      by_cases htB:t≤b
      · have ht1:t≤1:=htB.trans hb1.le
        rw [rootStep_filter_const S b t htB]
        simp [not_lt.mpr htB,Sh,s,Set.indicator_of_mem,Set.mem_Ioc,ht0,ht1,htB,tailSign]
        ring
      · by_cases ht1:t≤1
        · have hbt:b<t:=lt_of_not_ge htB
          have hroot:rootStep Sh t=rootStep S t:=rootStep_filter_gt S b t hbt
          simp [Set.indicator_of_mem,Set.indicator_of_notMem,Set.mem_Ioc,ht0,ht1,htB,hroot,tailSign,hbt]
        · have hroot:rootStep Sh t=1:=rootStep_one_of_above Sh t (fun u hu=>by
            have HH:=hS u (mem_filter.mp hu).1
            linarith)
          simp [Set.indicator_of_notMem,Set.mem_Ioc,ht0,htB,ht1,hroot]
    have he:listTail (a::L) t=listTail (a::l) t+listTail (repeatList (H-1) c) t:=by
      rw [show a::L=(a::l)++repeatList (H-1) c from rfl,listTail_append]
    rw [he,htbase,listTail_repeat,htc]
    push_cast [Nat.cast_sub hH]
    by_cases htB:t≤b
    · have htA:t≤a:=by linarith
      simp [htB,htA]
    · by_cases ht1:t≤1
      · have htA:t≤a:=by linarith
        simp [htB,ht1,htA,lt_of_not_ge htB]
        ring
      · have hs:rootStep S t=1:=rootStep_one_of_above S t (fun u hu=>by linarith [(hS u hu).2])
        by_cases htA:t≤a <;> simp [htB,ht1,htA,hs]

#print axioms weighted_jump_list
end
end WangMomentSharp
