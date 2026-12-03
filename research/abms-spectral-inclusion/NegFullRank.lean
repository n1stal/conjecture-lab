module
public import NegComplete

@[expose] public section
open Matrix Finset Complex
open scoped BigOperators ComplexOrder ComplexConjugate
namespace AbsoluteNegativity
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 1200000

theorem frob_convex {J:Type*}[Fintype J][DecidableEq J]
    (X Y:Matrix J J ℂ)(e:ℝ)(he:0≤e)(he1:e≤1):
    frobSq ((1-e) • X+e • Y)≤(1-e)*frobSq X+e*frobSq Y:=by
  unfold frobSq
  rw [mul_sum,mul_sum,←sum_add_distrib]
  apply sum_le_sum;intro i _
  rw [mul_sum,mul_sum,←sum_add_distrib]
  apply sum_le_sum;intro j _
  simp only [Matrix.add_apply,Matrix.smul_apply]
  let x:=‖X i j‖
  let y:=‖Y i j‖
  have h0:0≤1-e:=sub_nonneg.mpr he1
  have h:=norm_add_le ((1-e) • X i j) (e • Y i j)
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg h0,abs_of_nonneg he] at h
  have h':‖(1-e) • X i j+e • Y i j‖^2≤((1-e)*x+e*y)^2:=by
    have hp:0≤(1-e)*x+e*y:=by positivity
    exact pow_le_pow_left₀ (norm_nonneg _) h 2
  apply h'.trans
  have m:0≤e*(1-e)*(x-y)^2:=by positivity
  nlinarith only [m]

theorem frob_smul_one {J:Type*}[Fintype J][DecidableEq J](c:ℝ):
    frobSq (c • (1:Matrix J J ℂ))=(Fintype.card J:ℝ)*c^2:=by
  unfold frobSq
  have h(i:J):(∑j,‖(c • (1:Matrix J J ℂ)) i j‖^2)=c^2:=by
    rw [sum_eq_single i]
    · simp [Matrix.one_apply,Complex.real_smul,Complex.norm_real,sq_abs]
    · intro j _ hji;simp [Matrix.one_apply,Ne.symm hji]
    · simp
  simp_rw [h]
  simp [nsmul_eq_mul]

theorem reduction_add {A B:Type*}[Fintype A][Fintype B][DecidableEq A][DecidableEq B]
    (k:ℕ)(X Y:Bipartite A B):reduction k (X+Y)=reduction k X+reduction k Y:=by
  have tr:partialTraceB (X+Y)=partialTraceB X+partialTraceB Y:=by
    ext i j;simp [partialTraceB,Finset.sum_add_distrib]
  unfold reduction
  rw [tr,smul_add]
  ext p q
  simp only [Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.of_apply]
  split_ifs<;>ring

theorem reduction_one {A B:Type*}[Fintype A][Fintype B][DecidableEq A][DecidableEq B]
    (k:ℕ):reduction k (1:Bipartite A B)=
      ((Fintype.card B:ℝ)-1/(k:ℝ)) • (1:Bipartite A B):=by
  have tr(i j:A):partialTraceB (1:Bipartite A B) i j=
      if i=j then (Fintype.card B:ℂ) else 0:=by
    unfold partialTraceB
    by_cases h:i=j <;> simp [Matrix.one_apply,h,Prod.ext_iff]
  ext p q
  simp only [reduction,Matrix.sub_apply,Matrix.of_apply,Matrix.smul_apply,tr,
    Matrix.one_apply,Complex.real_smul]
  by_cases e:p=q
  · subst q;push_cast;simp
  · have h:¬(p.1=q.1∧p.2=q.2):=by intro v;exact e (Prod.ext v.1 v.2)
    split_ifs <;> first | contradiction | simp_all | ring

theorem full_rank_spectral_counterexample (k m n:ℕ)(hk:2≤k)(hm:k<m)(hn:m≤n):
    ∃X:Bipartite (Fin m) (Fin n), X.PosDef ∧
      NEGFS X (((k:ℝ)-1)/2) ∧ ¬PREDFS k X:=by
  let s:ℝ:=(n:ℝ)*((m-k:ℕ):ℝ)
  let d:ℝ:=(m:ℝ)*(n:ℝ)
  let t:ℝ:=testAmp k n
  let g:ℝ:=(1/s)*t/((k:ℝ)+1)
  let e:ℝ:=g/4
  let Y:Bipartite (Fin m) (Fin n):=(1/d) • 1
  let X:Bipartite (Fin m) (Fin n):=(1-e) • state k m n+e • Y
  have mp:0<(m:ℝ):=by exact_mod_cast (by omega:0<m)
  have np:0<(n:ℝ):=by exact_mod_cast (by omega:0<n)
  have kp:0<(k:ℝ):=by exact_mod_cast (by omega:0<k)
  have sm:1≤((m-k:ℕ):ℝ):=by exact_mod_cast (by omega:1≤m-k)
  have n1:1≤(n:ℝ):=by exact_mod_cast (by omega:1≤n)
  have k1:1≤(k:ℝ)+1:=by linarith
  have sp:0<s:=by unfold s;positivity
  have dp:0<d:=by unfold d;positivity
  have s1:1≤s:=by unfold s;nlinarith [mul_nonneg (sub_nonneg.mpr n1) (sub_nonneg.mpr sm)]
  have tp:0<t:=by unfold t testAmp;positivity
  have t1:t≤1:=by
    unfold t testAmp
    apply (div_le_iff₀ (by positivity:0<(n:ℝ)*((k:ℝ)+1))).2
    nlinarith [mul_nonneg (sub_nonneg.mpr n1) (sub_nonneg.mpr k1)]
  have gp:0<g:=by unfold g;positivity
  have g1:g≤1:=by
    unfold g
    have h:1/s≤1:=(div_le_iff₀ sp).2 (by linarith)
    have h2:(1/s)*t≤1:=by nlinarith [mul_le_mul_of_nonneg_left t1 (by positivity:0≤1/s)]
    apply (div_le_iff₀ (by positivity:0<(k:ℝ)+1)).2
    linarith
  have ep:0<e:=by unfold e;positivity
  have e1:e<1:=by unfold e;linarith
  have dcard:(Fintype.card (Fin m×Fin n):ℝ)=d:=by simp [d,Fintype.card_prod,Nat.cast_mul]
  have Ypd:Y.PosDef:=Matrix.PosDef.one.smul (by positivity:0<1/d)
  have Xpd:X.PosDef:=Matrix.PosDef.posSemidef_add
    ((state_psd k m n).smul (sub_nonneg.mpr e1.le)) (Ypd.smul ep)
  refine ⟨X,Xpd,?_,?_⟩
  · have Ytr:Y.trace=1:=by
      unfold Y;rw [trace_smul,trace_one,Complex.real_smul]
      have e':(Fintype.card (Fin m×Fin n):ℂ)=(d:ℂ):=by exact_mod_cast dcard
      rw [e',←Complex.ofReal_mul]
      congr 1
      field_simp
    have Xtr:X.trace=1:=by
      unfold X
      rw [trace_add,trace_smul,trace_smul,state_trace hm hn,Ytr]
      simp only [Complex.real_smul,mul_one]
      rw [←Complex.ofReal_add]
      congr 1
      ring
    have Yf:frobSq Y=1/d:=by
      unfold Y
      rw [frob_smul_one,dcard]
      field_simp
    have sd:s≤d:=by
      unfold s d
      have a:((m-k:ℕ):ℝ)≤(m:ℝ):=by exact_mod_cast (Nat.sub_le m k)
      nlinarith [mul_le_mul_of_nonneg_left a np.le]
    have Yle:1/d≤1/s:=(div_le_div_iff₀ dp sp).2 (by simpa using sd)
    have q:=frob_convex (state k m n) Y e ep.le e1.le
    change frobSq X≤(1-e)*frobSq (state k m n)+e*frobSq Y at q
    rw [state_frob hm hn,Yf] at q
    have Xf:frobSq X≤1/s:=q.trans (by
      change (1-e)*(1/s)+e*(1/d)≤1/s
      nlinarith [mul_le_mul_of_nonneg_left Yle ep.le])
    have bf:(Fintype.card (Fin m×Fin n):ℝ)*frobSq X≤(k:ℝ)^2:=by
      apply le_trans (mul_le_mul_of_nonneg_left Xf (Nat.cast_nonneg _))
      exact (state_frob_lt_rank_sq hk hm hn).le.trans' (by rw [state_frob hm hn])
    exact NEGFS_of_frob X Xpd.posSemidef Xtr k (Nat.cast_nonneg _) bf
  · intro h
    have p: (reduction k X).PosSemidef:=by simpa using h.2.2 (1:unitary (Bipartite (Fin m) (Fin n)))
    have b:=p.re_dotProduct_nonneg (testVec k m n)
    change 0≤quadratic (reduction k X) (testVec k m n) at b
    have q0:quadratic (reduction k (state k m n)) (testVec k m n)< -g:=by
      rw [state,reduction_smul,quad_smul]
      have h:=mul_lt_mul_of_pos_left (raw_reduction_negative hm hn (by omega:0<k))
        (by positivity:0<1/s)
      change (1/s)*quadratic (reduction k (raw k m n)) (testVec k m n)< -g
      unfold g t at *
      calc
        _ < (1/s)*(-testAmp k n/((k:ℝ)+1)):=h
        _ = -((1/s)*testAmp k n/((k:ℝ)+1)):=by ring
    have qY:quadratic (reduction k Y) (testVec k m n)≤1:=by
      unfold Y
      rw [reduction_smul,quad_smul,reduction_one,quad_smul,test_mass hm hn,Fintype.card_fin]
      change (1/d)*(((n:ℝ)-1/(k:ℝ))*((k:ℝ)+t^2))≤1
      have tm:t^2≤1:=by nlinarith [mul_nonneg (sub_nonneg.mpr t1) (add_nonneg zero_le_one tp.le)]
      have m1:(k:ℝ)+1≤(m:ℝ):=by exact_mod_cast (by omega:k+1≤m)
      have z1:((n:ℝ)-1/(k:ℝ))*((k:ℝ)+t^2)≤(n:ℝ)*((k:ℝ)+t^2):=
        mul_le_mul_of_nonneg_right (by linarith [div_nonneg zero_le_one kp.le]) (by positivity)
      have z2:(n:ℝ)*((k:ℝ)+t^2)≤(n:ℝ)*(m:ℝ):=
        mul_le_mul_of_nonneg_left (by linarith) np.le
      calc
        _ = (1/d)*(((n:ℝ)-1/(k:ℝ))*((k:ℝ)+t^2)):=by ring
        _ ≤ (1/d)*((n:ℝ)*(m:ℝ)):=mul_le_mul_of_nonneg_left (z1.trans z2) (by positivity)
        _ = 1:=by unfold d;field_simp
    unfold X at b
    rw [reduction_add,reduction_smul,reduction_smul,quad_add,quad_smul,quad_smul] at b
    have h1:=mul_lt_mul_of_pos_left q0 (sub_pos.mpr e1)
    have h2:=mul_le_mul_of_nonneg_left qY ep.le
    have hh:(1-e)*(-g)+e≤ -g/2:=by
      unfold e
      nlinarith [mul_nonneg gp.le (sub_nonneg.mpr g1)]
    linarith

#print axioms full_rank_spectral_counterexample
end
end AbsoluteNegativity
