module

public import EBMagic.Certificate
public import EBMagic.WitnessArithmetic

@[expose] public section


namespace EBMagic
open scoped BigOperators
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
noncomputable def A (x z:G):ℝ:=ch z x*u x
noncomputable def E (x z:G):ℝ:=128*(A x z)^2+(H z)^2
noncomputable def F (x z:G):ℝ:=A x z*H z
lemma A_sq (x z:G):(A x z)^2=(u x)^2:=by
  unfold A;rw[mul_pow,pow_two,ch_sq,one_mul]
lemma H2_exact:(∑z:G,(H z)^2)=128*S:=by
  unfold H
  simp_rw[pow_two]
  rw[walsh_parseval,S_exact];rfl
lemma U2_exact:(∑x:G,(u x)^2)=S:=by simp_rw[pow_two];exact S_exact
lemma H_inv (x:G):(∑ z:G,ch z x*H z)=128*u x:=by
  calc
    _ = ∑z:G,ch x z*H z := by apply Finset.sum_congr rfl;intro z _;rw[ch_comm z x]
    _ = _ := walsh_twice u x
lemma sum_F2:(∑ x:G,∑ z:G,(F x z)^2)=128*S*S:=by
  calc
    _ = ∑ x:G,(u x)^2*(∑ z:G,(H z)^2) := by
      simp only [F,mul_pow,A_sq,Finset.mul_sum]
    _ = _ := by
      simp_rw [H2_exact,←Finset.sum_mul,U2_exact]
      ring

lemma sum_E2:(∑ x:G,∑ z:G,(E x z)^2)=128^3*U4+2*128^2*S*S+128*H4:=by
  have h (x z:G):(E x z)^2=128^2*(u x)^4+2*128*(u x)^2*(H z)^2+(H z)^4:=by
    unfold E; rw [A_sq]; ring
  have hu4:(∑ x:G,(u x)^4)=U4 := U4_exact
  have hh4:(∑ z:G,(H z)^4)=H4 := H4_exact
  have h1:(∑ x:G,∑ _z:G,(128:ℝ)^2*(u x)^4)=128^3*U4:=by
    calc
      _ = ∑ x:G,(128:ℝ)^3*(u x)^4 := by
        apply Finset.sum_congr rfl; intro x _
        rw [Finset.sum_const,Finset.card_univ,card_G,d,nsmul_eq_mul]
        norm_num <;> ring
      _ = _ := by rw [←Finset.mul_sum,hu4]
  have h2:(∑ x:G,∑ z:G,2*128*(u x)^2*(H z)^2)=2*128^2*S*S:=by
    simp_rw [←Finset.mul_sum,H2_exact]
    have hterm (x:G):2*128*(u x)^2*(128*S)=((2:ℝ)*128^2*S)*(u x)^2:=by ring
    simp_rw [hterm,←Finset.mul_sum,U2_exact]
  have h3:(∑ _x:G,∑ z:G,(H z)^4)=128*H4:=by
    simp [hh4,Finset.sum_const,Finset.card_univ,card_G,d,nsmul_eq_mul]
  simp_rw [h,Finset.sum_add_distrib]
  rw [h1,h2,h3]

lemma sum_EF:(∑ x:G,∑ z:G,E x z*F x z)=128^2*U4+H4:=by
  have hx (x z:G):E x z*F x z=128*(u x)^3*(ch z x*H z)+(ch z x*u x)*(H z)^3:=by
    unfold E F;rw[A_sq,A];ring
  have hu4:(∑ x:G,(u x)^4)=U4 := U4_exact
  have hh4:(∑ z:G,(H z)^4)=H4 := H4_exact
  have h1:(∑ x:G,∑ z:G,128*(u x)^3*(ch z x*H z))=128^2*U4:=by
    simp_rw [←Finset.mul_sum,H_inv]
    have he (x:G):128*(u x)^3*(128*u x)=128^2*(u x)^4:=by ring
    simp_rw [he,←Finset.mul_sum,hu4]
  have h2:(∑ x:G,∑ z:G,(ch z x*u x)*(H z)^3)=H4:=by
    rw [Finset.sum_comm]
    simp_rw [←Finset.sum_mul]
    change (∑ z:G,H z*(H z)^3)=H4
    have h (z:G):H z*(H z)^3=(H z)^4:=by ring
    simp_rw [h,hh4]
  simp_rw [hx,Finset.sum_add_distrib]
  rw [h1,h2]
lemma sum_R:(∑x:G,∑z:G,E x z*(E x z-24*F x z))=R:=by
  have h (x z:G):E x z*(E x z-24*F x z)=(E x z)^2-24*(E x z*F x z):=by ring
  simp_rw[h,Finset.sum_sub_distrib,←Finset.mul_sum]
  rw[sum_E2,sum_EF];unfold R;ring
lemma sum_T:(16*(∑x:G,∑z:G,F x z*(E x z-24*F x z)))=T:=by
  have h (x z:G):F x z*(E x z-24*F x z)=E x z*F x z-24*(F x z)^2:=by ring
  simp_rw[h,Finset.sum_sub_distrib,←Finset.mul_sum]
  rw[sum_EF,sum_F2];unfold T;ring
lemma radical_neg:R+Real.sqrt 2*T<0:=by
  have h:0< -T:=neg_pos.mpr T_neg
  have hb:0≤Real.sqrt 2*(-T):=mul_nonneg (Real.sqrt_nonneg _) (le_of_lt h)
  have hs:(R)^2<(Real.sqrt 2*(-T))^2:=by
    have hg:=square_gap
    have hr:(Real.sqrt 2*(-T))^2=2*T*T:=by rw[mul_pow,Real.sq_sqrt (by norm_num:0≤(2:ℝ)),neg_sq];ring
    rw[hr];nlinarith
  have ht:R<Real.sqrt 2*(-T):=lt_of_pow_lt_pow_left₀ 2 hb hs
  linarith
lemma numerator_exact:(∑ x:G,∑ z:G,(E x z-24*F x z)*(E x z+16*Real.sqrt 2*F x z))=R+Real.sqrt 2*T:=by
  have h (x z:G):(E x z-24*F x z)*(E x z+16*Real.sqrt 2*F x z)=E x z*(E x z-24*F x z)+(16*Real.sqrt 2)*(F x z*(E x z-24*F x z)):=by ring
  simp_rw [h,Finset.sum_add_distrib,←Finset.mul_sum]
  rw [sum_R,←sum_T]
  ring
#print axioms sum_F2
#print axioms sum_E2
#print axioms sum_EF
#print axioms radical_neg
#print axioms numerator_exact

end EBMagic
