module
public import ActualFanVolume

@[expose] public section


namespace DouaiBarycentric
open DouaiStellar DouaiStar DouaiSharp MeasureTheory Set ENNReal Finset Matrix Classical Polynomial
variable {k:Nat}

theorem subX_coeff0 (i:ℕ) : (((1:ℚ[X])-X)^i).coeff 0=1 := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ,mul_sub,mul_one,coeff_sub,coeff_mul_X_zero,ih,sub_zero]

theorem subX_coeff1 (i:ℕ) : (((1:ℚ[X])-X)^i).coeff 1=-(i:ℚ) := by
  induction i with
  | zero => norm_num [Polynomial.coeff_one]
  | succ i ih =>
    rw [pow_succ,mul_sub,mul_one,coeff_sub,show (1:ℕ)=0+1 from rfl,coeff_mul_X,ih,subX_coeff0]
    push_cast
    ring

theorem subX_coeff2 (i:ℕ) :
    (((1:ℚ[X])-X)^i).coeff 2=(i:ℚ)*((i:ℚ)-1)/2 := by
  induction i with
  | zero => norm_num [Polynomial.coeff_one]
  | succ i ih =>
    rw [pow_succ,mul_sub,mul_one,coeff_sub,show (2:ℕ)=1+1 from rfl,coeff_mul_X,ih,subX_coeff1]
    push_cast
    ring

noncomputable def Hjet (H:ℤ[X]) : ℚ[X] :=
  (H.map (Int.castRingHom ℚ)).comp (1-X)

theorem Hjet_expand (H:ℤ[X]) :
    Hjet H=∑ i∈H.support,C ((H.coeff i:ℤ):ℚ)*(1-X)^i := by
  unfold Hjet
  let f:=Polynomial.compRingHom ((1:ℚ[X])-X)
  change f (H.map (Int.castRingHom ℚ))=_
  have he:H.map (Int.castRingHom ℚ)=(∑ i∈H.support,C (H.coeff i)*X^i).map (Int.castRingHom ℚ) :=
    congrArg (Polynomial.map (Int.castRingHom ℚ)) H.as_sum_support_C_mul_X_pow
  rw [he,Polynomial.map_sum,map_sum]
  apply sum_congr rfl
  intro i _
  rw [Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X,map_mul,map_pow]
  change (C ((H.coeff i:ℤ):ℚ)).comp (1-X)*((X:ℚ[X]).comp (1-X))^i=_
  rw [Polynomial.C_comp,Polynomial.X_comp]

theorem Hjet_coeffs (H:ℤ[X]) :
    (Hjet H).coeff 0=∑ i∈H.support,(H.coeff i:ℚ) ∧
    (Hjet H).coeff 1=-(∑ i∈H.support,(H.coeff i:ℚ)*(i:ℚ)) ∧
    (Hjet H).coeff 2=∑ i∈H.support,(H.coeff i:ℚ)*((i:ℚ)*((i:ℚ)-1)/2) := by
  rw [Hjet_expand]
  constructor
  · rw [←Polynomial.lcoeff_apply,map_sum]
    simp [Polynomial.lcoeff_apply,subX_coeff0]
  constructor
  · rw [←Polynomial.lcoeff_apply,map_sum]
    simp only [Polynomial.lcoeff_apply,coeff_C_mul,subX_coeff1,mul_neg,sum_neg_distrib]
  · rw [←Polynomial.lcoeff_apply,map_sum]
    simp only [Polynomial.lcoeff_apply,coeff_C_mul,subX_coeff2]

noncomputable def centeredSecondMoment (H:ℤ[X]) (n:ℕ):ℚ :=
  ∑ i∈H.support,(H.coeff i:ℚ)*((i:ℚ)-(n:ℚ)/2)^2

theorem centeredSecondMoment_of_jet (H:ℤ[X]) (n:ℕ) (V G:ℚ)
    (h0:(Hjet H).coeff 0=V)
    (h1:(Hjet H).coeff 1=-(n:ℚ)*V/2)
    (h2:(Hjet H).coeff 2=(3*(n:ℚ)^2-5*(n:ℚ))*V/24+G/12) :
    centeredSecondMoment H n=(n:ℚ)*V/12+G/6 := by
  obtain ⟨h0',h1',h2'⟩:=Hjet_coeffs H
  rw [h0'] at h0
  rw [h1'] at h1
  rw [h2'] at h2
  have hh:(∑ i∈H.support,(H.coeff i:ℚ)*(i:ℚ))=(n:ℚ)*V/2 := by linarith
  have hV:(∑ i:↥H.support,(H.coeff i.val:ℚ))=V := (sum_attach H.support _).trans h0
  have hfirst:(∑ i:↥H.support,(H.coeff i.val:ℚ)*(i.val:ℚ))=(n:ℚ)*V/2 :=
    (sum_attach H.support _).trans hh
  have hsecond:(∑ i:↥H.support,(H.coeff i.val:ℚ)*((i.val:ℚ)*((i.val:ℚ)-1)/2))=
      (3*(n:ℚ)^2-5*(n:ℚ))*V/24+G/12 := (sum_attach H.support _).trans h2
  have he:=Douai.centered_moment (fun i:↥H.support=>(H.coeff i.val:ℚ)) (fun i=>(i.val:ℚ)) (n:ℚ) V G hV hfirst hsecond
  unfold centeredSecondMoment
  rw [←sum_attach H.support (fun i=>(H.coeff i:ℚ)*((i:ℚ)-(n:ℚ)/2)^2)]
  exact he

#print axioms Hjet_coeffs
#print axioms centeredSecondMoment_of_jet
end DouaiBarycentric


