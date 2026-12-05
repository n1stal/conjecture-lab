module
public import PowerSumInteriorPolyBase

@[expose] public section
namespace Erdos1983PowerSum
open Polynomial Finset
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 500000

/-- Positive finite ratio formula: repeated application of Pascal. -/
lemma binomRatio_positive_sum {n m:ℕ}(hm:Even m)(hmn:m≤n)
    (q:ℝ)(z:ℂ)(hD:1-(q:ℂ)*z≠0):
    (binomTrunc n m q).eval z/(1-(q:ℂ)*z)^n=
      1+∑r∈Ico m n,(r.choose m:ℂ)*((q:ℂ)*z)^(m+1)/(1-(q:ℂ)*z)^(r+1):=by
  obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le hmn
  induction d with
  | zero =>
    simp only [binomTrunc_full,binomBase_eval,Ico_self,sum_empty,add_zero]
    exact div_self (pow_ne_zero _ hD)
  | succ d ih =>
    rw [Nat.add_succ,binomTrunc_step_even _ _ _ hm]
    simp only [eval_add,eval_mul,eval_sub,eval_one,eval_C,eval_X,eval_pow]
    have hI:Ico m (m+d+1)=insert (m+d) (Ico m (m+d)):=by
      ext r
      simp only [mem_Ico,mem_insert]
      omega
    rw [hI,sum_insert (by simp)]
    calc
      _=(binomTrunc (m+d) m q).eval z/(1-(q:ℂ)*z)^(m+d)+
        ((m+d).choose m:ℂ)*((q:ℂ)*z)^(m+1)/(1-(q:ℂ)*z)^(m+d+1):=by
          rw [pow_succ (1-(q:ℂ)*z) (m+d)]
          field_simp [hD]
      _=_:=by rw [ih (by omega)]; ring

lemma ratioAtOne_eq_positive {n m:ℕ}{q:ℝ}
    (hm:Even m)(hmn:m≤n)(hq1:q<1):
    ratioAtOne n m q=
      1+∑r∈Ico m n,(r.choose m:ℝ)*q^(m+1)/(1-q)^(r+1):=by
  have hD:1-(q:ℂ)*(1:ℂ)≠0:=by
    have h:0<1-q:=sub_pos.mpr hq1
    rw [mul_one]
    exact_mod_cast h.ne'
  apply Complex.ofReal_injective
  rw [ratioAtOne_cast]
  push_cast
  simpa only [mul_one] using binomRatio_positive_sum hm hmn q 1 hD

lemma ratioAtOne_pos {n m:ℕ}{q:ℝ}(hm:Even m)(hmn:m≤n)(hq0:0<q)(hq1:q<1):
    0<ratioAtOne n m q:=by
  rw [ratioAtOne_eq_positive hm hmn hq1]
  have hs:0≤∑r∈Ico m n,(r.choose m:ℝ)*q^(m+1)/(1-q)^(r+1):=
    sum_nonneg fun _ _=>by positivity
  linarith

lemma interior_denominator_strict {q:ℝ}{z:ℂ}
    (hq0:0<q)(_hq1:q<1)(hz:‖z‖≤1)(hz1:z≠1):
    1-q<‖1-(q:ℂ)*z‖:=by
  rcases lt_or_eq_of_le hz with hlt|heq
  · have ht:‖(q:ℂ)*z‖<q:=by
      rw [norm_mul,Complex.norm_of_nonneg hq0.le]
      simpa using mul_lt_mul_of_pos_left hlt hq0
    have hb:=norm_sub_norm_le (1:ℂ) ((q:ℂ)*z)
    rw [norm_one] at hb
    linarith
  · have hr:z.re<1:=by
      have hle: z.re≤1:=(Complex.re_le_norm z).trans hz
      refine lt_of_le_of_ne hle ?_
      intro he
      have hsq:=Complex.sq_norm_sub_sq_re z
      rw [heq,he] at hsq
      have hi:z.im=0:=by nlinarith
      apply hz1
      apply Complex.ext <;> simp [he,hi]
    have hsq:‖1-(q:ℂ)*z‖^2=1-2*q*z.re+q^2:=by
      rw [Complex.sq_norm,Complex.normSq_apply]
      simp only [Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,
        Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
      have h:=Complex.sq_norm z
      rw [heq,Complex.normSq_apply] at h
      calc
        _=1-2*q*z.re+q^2*(z.re*z.re+z.im*z.im):=by ring
        _=1-2*q*z.re+q^2:=by rw [←h]; ring
    have hpos:0<q*(1-z.re):=mul_pos hq0 (sub_pos.mpr hr)
    have hd:0≤‖1-(q:ℂ)*z‖:=norm_nonneg _
    by_contra! hbad
    have hsqle:=pow_le_pow_left₀ hd hbad 2
    nlinarith

lemma binomRatio_norm_lt {n m:ℕ}{q:ℝ}{z:ℂ}(hm:Even m)(hmn:m<n)
    (hq0:0<q)(hq1:q<1)(hz:‖z‖≤1)(hz1:z≠1):
    ‖(binomTrunc n m q).eval z/(1-(q:ℂ)*z)^n‖<ratioAtOne n m q:=by
  have hd:=interior_denominator_strict hq0 hq1 hz hz1
  have hd0:0<‖1-(q:ℂ)*z‖:=(sub_pos.mpr hq1).trans hd
  have hD:1-(q:ℂ)*z≠0:=norm_pos_iff.mp hd0
  have hnum:‖(q:ℂ)*z‖≤q:=by
    rw [norm_mul,Complex.norm_of_nonneg hq0.le]
    simpa using mul_le_mul_of_nonneg_left hz hq0.le
  rw [binomRatio_positive_sum hm hmn.le q z hD,ratioAtOne_eq_positive hm hmn.le hq1]
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_one]
  apply add_lt_add_of_le_of_lt le_rfl
  refine (norm_sum_le _ _).trans_lt ?_
  apply Finset.sum_lt_sum_of_nonempty ⟨m,mem_Ico.mpr ⟨le_rfl,hmn⟩⟩
  intro r hr
  have hc:0<(r.choose m:ℝ):=by
    exact_mod_cast Nat.choose_pos (mem_Ico.mp hr).1
  have ha:0<(r.choose m:ℝ)*q^(m+1):=by positivity
  have hden:(1-q)^(r+1)<‖1-(q:ℂ)*z‖^(r+1):=
    pow_lt_pow_left₀ hd (sub_pos.mpr hq1).le (by omega)
  rw [norm_div,norm_mul,norm_pow,norm_pow,Complex.norm_natCast]
  exact (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnum _) hc.le)
    (pow_nonneg hd0.le _)).trans_lt
      (div_lt_div_of_pos_left ha (pow_pos (sub_pos.mpr hq1) _) hden)

lemma correctedPoly_eval_one {n m:ℕ}{q:ℝ}(hm:Even m)(hmn:m<n)
    (hq0:0<q)(hq1:q<1):(correctedPoly n m q).eval 1=0:=by
  have hR:0<ratioAtOne n m q:=ratioAtOne_pos hm hmn.le hq0 hq1
  have hD:1-(q:ℂ)≠0:=by
    exact_mod_cast (sub_pos.mpr hq1).ne'
  have hR':(ratioAtOne n m q:ℂ)≠0:=by exact_mod_cast hR.ne'
  have he:=ratioAtOne_cast n m q
  have he':(binomTrunc n m q).eval 1=(ratioAtOne n m q:ℂ)*(1-(q:ℂ))^n:=
    ((eq_div_iff (pow_ne_zero _ hD)).mp he).symm
  simp only [correctedPoly,eval_sub,eval_mul,eval_C,eval_X,eval_pow,one_pow,mul_one,binomBase_eval]
  rw [he']
  rw [←mul_assoc,inv_mul_cancel₀ hR',one_mul,sub_self]

lemma correctedPoly_eval_ne_zero {n m:ℕ}{q:ℝ}{z:ℂ}
    (hm:Even m)(hmn:m<n)(hq0:0<q)(hq1:q<1)(hz:‖z‖≤1)(hz1:z≠1):
    (correctedPoly n m q).eval z≠0:=by
  intro he
  have hR:=ratioAtOne_pos hm hmn.le hq0 hq1
  have hs:=binomRatio_norm_lt hm hmn hq0 hq1 hz hz1
  have hD:1-(q:ℂ)*z≠0:=
    norm_pos_iff.mp ((sub_pos.mpr hq1).trans (interior_denominator_strict hq0 hq1 hz hz1))
  simp only [correctedPoly,eval_sub,eval_mul,eval_C,eval_X,eval_pow,binomBase_eval] at he
  have hidentity:(1:ℂ)=((ratioAtOne n m q)⁻¹:ℂ)*z^(n-m)*
      ((binomTrunc n m q).eval z/(1-(q:ℂ)*z)^n):=by
    rw [←mul_div_assoc]
    apply (eq_div_iff (pow_ne_zero _ hD)).mpr
    simpa only [one_mul] using sub_eq_zero.mp he
  have hnorm:=congrArg norm hidentity
  rw [norm_one,norm_mul,norm_mul,norm_pow,norm_inv,Complex.norm_of_nonneg hR.le] at hnorm
  have hp:‖z‖^(n-m)≤1:=by simpa using pow_le_pow_left₀ (norm_nonneg _) hz (n-m)
  have h1:(ratioAtOne n m q)⁻¹*‖z‖^(n-m)≤(ratioAtOne n m q)⁻¹:=by
    simpa using mul_le_mul_of_nonneg_left hp (inv_nonneg.mpr hR.le)
  have h2:=mul_lt_mul_of_pos_left hs (inv_pos.mpr hR)
  have h3:=mul_le_mul_of_nonneg_right h1 (norm_nonneg
    ((binomTrunc n m q).eval z/(1-(q:ℂ)*z)^n))
  rw [inv_mul_cancel₀ hR.ne'] at h2
  linarith

#print axioms ratioAtOne_eq_positive
#print axioms correctedPoly_eval_ne_zero
end
end Erdos1983PowerSum
