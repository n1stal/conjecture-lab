module
public import MomentLowerRootCount
@[expose] public section
open Polynomial Finset Set MeasureTheory intervalIntegral Real
namespace WangMomentSharp
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
open scoped BigOperators

lemma jumpRootPoly_degree_le (S:Finset ℝ):(jumpRootPoly S).natDegree≤S.card:=by
  unfold jumpRootPoly
  calc
    _ ≤ ∑ x∈S,((X:ℝ[X])-C (x^2)).natDegree:=natDegree_prod_le _ _
    _ = S.card:=by simp only [natDegree_X_sub_C,Finset.sum_const,smul_eq_mul,mul_one]
lemma jumpRootPoly_ne_zero (S:Finset ℝ):jumpRootPoly S≠0:=by
  unfold jumpRootPoly
  exact Finset.prod_ne_zero_iff.mpr (fun x _=>X_sub_C_ne_zero _)
lemma tailSign_mul_self (x:ℝ):tailSign x*x=|x|:=by
  by_cases hx:0≤x <;> simp [tailSign,hx,abs_of_nonneg,abs_of_neg (lt_of_not_ge hx)]

lemma lower_tailPoly_expand {I:Type*}[Fintype I](v:I→ℝ)(p:ℝ[X])(n:ℕ)(hp:p.natDegree<n):
    (fun t=>p.eval (t^2)*signedTail v t)=fun t=>∑j∈range n,p.coeff j*(t^(2*j)*signedTail v t):=by
  funext t
  rw [eval_eq_sum_range' hp,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  rw [pow_mul]
  ring
lemma lower_tailPoly_integrable {I:Type*}[Fintype I](v:I→ℝ)(p:ℝ[X]):
    Integrable (fun t=>p.eval (t^2)*signedTail v t) volume:=by
  rw [lower_tailPoly_expand v p (p.natDegree+1) (Nat.lt_succ_self _)]
  apply integrable_finsetSum
  intro j _
  exact (tail_integrable v j).const_mul _
lemma lower_tailPoly_zero {I:Type*}[Fintype I](v:I→ℝ)(p:ℝ[X])(n:ℕ)(hp:p.natDegree<n)
    (hm:∀j<n,∑i,(v i)^(2*j+1)=0):(∫t,p.eval (t^2)*signedTail v t)=0:=by
  rw [lower_tailPoly_expand v p n hp,MeasureTheory.integral_finsetSum]
  · simp only [MeasureTheory.integral_const_mul]
    apply Finset.sum_eq_zero
    intro j hj
    rw [tail_integral_exact,hm j (mem_range.mp hj),zero_div,mul_zero]
  · intro j _
    exact (tail_integrable v j).const_mul _

/-- Mass to the left of a high-interval root is bounded by the weighted
mass on its right. Derive from the actual constructed list, hence no
assumed differentiation, root density, or abstract sign functional. -/
theorem jump_root_balance (S:Finset ℝ)(a b:ℝ)(H n:ℕ)(ha:1<a)(hb:0<b)(hb1:b<1)(hH:1≤H)
    (hS:∀u∈S,0<u∧u<1)(hSn:S.card=n)
    (horth:∀j<n,(∫ t in 0..1,(if b≤t then (H:ℝ) else 1)*tailSign ((jumpRootPoly S).eval (t^2))*t^(2*j))+
      ∫t in 1..a,t^(2*j)=0)
    (u:ℝ)(hu:u∈S)(hbu:b≤u)(c:ℝ)(hc:0<c)(hcb:c≤b):
    (∫t in 0..c,|(jumpRootPoly (S.erase u)).eval (t^2)|)≤
      (H:ℝ)*(∫t in b..a,|(jumpRootPoly (S.erase u)).eval (t^2)|):=by
  classical
  let q:=jumpRootPoly (S.erase u)
  have hd:q.natDegree<n:=by
    have hh:=jumpRootPoly_degree_le (S.erase u)
    rw [card_erase_of_mem hu,hSn] at hh
    have hpos:0<n:=by rw [←hSn];exact card_pos.mpr ⟨u,hu⟩
    exact hh.trans_lt (Nat.sub_lt hpos (by decide))
  obtain ⟨l,hl,hql,htl⟩:=weighted_jump_list S a b H ha hb hb1 hH hS
  let L:=a::l
  have hm:∀j<n,∑i:Fin L.length,(L.get i)^(2*j+1)=0:=by
    intro j hj
    have h:=weighted_jump_integral S a b H j ha hb hb1 hS L htl
    rw [horth j hj] at h
    exact (div_eq_zero_iff.mp h).resolve_right (by positivity)
  let f:ℝ→ℝ:=fun t=>q.eval (t^2)*signedTail L.get t
  have hf:Integrable f volume:=lower_tailPoly_integrable L.get q
  have hz:(∫t,f t)=0:=lower_tailPoly_zero L.get q n hd hm
  have h0a:(0:ℝ)≤a:=by linarith
  have h0u:0<u:=(hS u hu).1
  have hu1:u<1:=(hS u hu).2
  have hua:u<a:=hu1.trans ha
  have hH1:(1:ℝ)≤H:=by exact_mod_cast hH
  have hfSupp:f=(Ioc 0 a).indicator f:=by
    funext t
    by_cases h:t∈Ioc 0 a
    · simp [h]
    · rw [indicator_of_notMem h]
      dsimp[f]
      rw [←listTail_tuple]
      by_cases ht:0<t
      · have hA:¬t≤a:=fun he=>h ⟨ht,he⟩
        have h1:¬t≤1:=by linarith
        have hB:¬t≤b:=by linarith
        simp [L,htl t ht,hA,h1,hB]
      · simp [listTail_nonpos _ t (le_of_not_gt ht)]
  have hI:(∫t in 0..u,f t)+ (∫t in u..a,f t)=0:=by
    rw [integral_add_adjacent_intervals (hf.intervalIntegrable) (hf.intervalIntegrable),
      intervalIntegral.integral_of_le h0a,←MeasureTheory.integral_indicator measurableSet_Ioc,←hfSupp]
    exact hz
  have hAE:∀ᵐ t:ℝ ∂volume,t∉insert 0 S:=MeasureTheory.ae_iff.mpr (by
    rw [show {t:ℝ|¬t∉insert 0 S} = (↑(insert 0 S):Set ℝ) by ext t; simp only [Set.mem_ofPred_eq,Finset.mem_coe,not_not]]
    exact (Finset.finite_toSet _).measure_zero volume)
  have hroot (t:ℝ)(ht:0<t)(hnt:t∉S):rootStep S t=(if t≤u then (-1:ℝ) else 1)*tailSign (q.eval (t^2)):=by
    conv_lhs=>rw [←insert_erase hu]
    rw [rootStep_insert _ u t (notMem_erase _ _),jumpRootPoly_sign (S.erase u) t ht
      (fun x hx=>(hS x (mem_of_mem_erase hx)).1) (fun hx=>hnt (mem_of_mem_erase hx))]
  have hqcont:Continuous (fun t:ℝ=>|q.eval (t^2)|):=(q.continuous.comp (continuous_id.pow 2)).abs
  have hlo:(∫t in 0..u,f t)≤ -(∫t in 0..u,|q.eval (t^2)|):=by
    rw [←intervalIntegral.integral_neg]
    apply integral_mono_ae_restrict h0u.le (hf.intervalIntegrable) (hqcont.neg.intervalIntegrable ..)
    have hh:=ae_restrict_of_ae (μ:=volume) (s:=Icc 0 u) hAE
    filter_upwards [hh,ae_restrict_mem measurableSet_Icc] with t hn ht
    have hnt:t∉S:=fun hx=>hn (mem_insert_of_mem hx)
    have ht0:0<t:=lt_of_le_of_ne ht.1 (fun he=>hn (he.symm ▸ mem_insert_self _ _))
    have ht1:t≤1:=ht.2.trans hu1.le
    dsimp[f]
    rw [←listTail_tuple,show L=a::l from rfl,htl t ht0,hroot t ht0 hnt]
    have hq:=tailSign_mul_self (q.eval (t^2))
    by_cases htb:t≤b
    · simp [htb,ht.2] ; nlinarith only [hq]
    · simp [htb,ht1,ht.2]
      have hh:=mul_le_mul_of_nonneg_right hH1 (abs_nonneg (q.eval (t^2)))
      nlinarith only [hh,congrArg (fun x:ℝ=>(H:ℝ)*x) hq]
  have hhi:(∫t in u..a,f t)≤(H:ℝ)*(∫t in u..a,|q.eval (t^2)|):=by
    rw [←intervalIntegral.integral_const_mul]
    apply integral_mono_ae_restrict hua.le (hf.intervalIntegrable) ((continuous_const.mul hqcont).intervalIntegrable ..)
    have hh:=ae_restrict_of_ae (μ:=volume) (s:=Icc u a) hAE
    filter_upwards [hh,ae_restrict_mem measurableSet_Icc] with t hn ht
    have hnt:t∉S:=fun hx=>hn (mem_insert_of_mem hx)
    have hut:u<t:=lt_of_le_of_ne ht.1 (fun he=>hnt (he ▸ hu))
    have ht0:0<t:=h0u.trans hut
    have htb:¬t≤b:=by linarith
    dsimp[f]
    rw [←listTail_tuple,show L=a::l from rfl,htl t ht0]
    by_cases ht1:t≤1
    · rw [hroot t ht0 hnt]
      simp [htb,ht1,not_le.mpr hut]
      nlinarith only [congrArg (fun x:ℝ=>(H:ℝ)*x) (tailSign_mul_self (q.eval (t^2)))]
    · simp [htb,ht1,ht.2]
      exact (le_abs_self _).trans (le_mul_of_one_le_left (abs_nonneg _) hH1)
  have hmlo:(∫t in 0..c,|q.eval (t^2)|)≤∫t in 0..u,|q.eval (t^2)|:=
    integral_mono_interval le_rfl hc.le (hcb.trans hbu) (ae_of_all _ fun _=>abs_nonneg _) (hqcont.intervalIntegrable ..)
  have hmhi:(∫t in u..a,|q.eval (t^2)|)≤∫t in b..a,|q.eval (t^2)|:=
    integral_mono_interval hbu hua.le le_rfl (ae_of_all _ fun _=>abs_nonneg _) (hqcont.intervalIntegrable ..)
  exact hmlo.trans (by linarith [hI,hlo,hhi,mul_le_mul_of_nonneg_left hmhi (Nat.cast_nonneg H)])

#print axioms jump_root_balance
end
end WangMomentSharp
