module
public import Algebra
public import Mathlib.Algebra.Polynomial.Eval.Algebra
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Ring.GeomSum
@[expose] public section
open Finset Polynomial
namespace FSPrefix
open scoped PowerSeries

theorem P_coeff (a k:ℕ) : (P a).coeff k=(a.choose (k+1):ℚ) := by
  unfold P
  change (Polynomial.lcoeff ℚ k) _ = _
  rw [map_sum]
  by_cases hk:k<a
  · rw [sum_eq_single k]
    · simp
    · intro b hb hne
      simp [Polynomial.coeff_X_pow,Ne.symm hne]
    · intro h
      exact (h (mem_range.mpr hk)).elim
  · have hchoose : a.choose (k+1)=0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [hchoose,Nat.cast_zero]
    apply sum_eq_zero
    intro b hb
    have hne:b≠k := by have := mem_range.mp hb; omega
    simp [Polynomial.coeff_X_pow,Ne.symm hne]

theorem P_mul_X (a:ℕ) : P a*X=(1+X)^a-1 := by
  ext k
  cases k with
  | zero => rw [add_comm (1:QPoly),Polynomial.coeff_mul_X_zero,Polynomial.coeff_sub,Polynomial.coeff_X_add_one_pow]; simp
  | succ k =>
    rw [Polynomial.coeff_mul_X,Polynomial.coeff_sub,Polynomial.coeff_one,
      ite_eq_right (Nat.succ_ne_zero _),sub_zero,P_coeff,add_comm (1:QPoly),Polynomial.coeff_X_add_one_pow]

noncomputable def G (a:ℕ) : QPoly := ∑ j∈range a, X^j

theorem G_mul (a:ℕ) : G a*(X-1)=X^a-1 := by
  unfold G
  exact geom_sum_mul _ _

theorem P_shift (a:ℕ) : (P a).comp (X-1)=G a := by
  have h:=congrArg (fun f:QPoly=>f.comp (X-1)) (P_mul_X a)
  rw [Polynomial.mul_comp,Polynomial.X_comp,Polynomial.sub_comp,
    Polynomial.pow_comp,Polynomial.add_comp,Polynomial.one_comp,Polynomial.X_comp] at h
  have hbas : (1:QPoly)+(X-1)=X := by ring
  rw [hbas,←G_mul] at h
  exact (mul_right_cancel₀ (show (X-1:QPoly)≠0 by
    intro he; have := congrArg (fun f:QPoly=>f.eval 0) he; simp at this) h)

theorem Cpoly_eq (s:ℕ) (hs:0<s) : Cpoly s=P s-Polynomial.C (s:ℚ) := by
  ext k
  cases k with
  | zero =>
    rw [Polynomial.coeff_sub,P_const s hs,Polynomial.coeff_C_zero,sub_self]
    unfold Cpoly
    change (Polynomial.lcoeff ℚ 0) _ = _
    rw [map_sum]
    apply sum_eq_zero
    intro j hj
    by_cases h:j=0
    · simp [h]
    · simp [h,Ne.symm h,Polynomial.coeff_X_pow]
  | succ k =>
    rw [Polynomial.coeff_sub,P_coeff,Polynomial.coeff_C_succ,sub_zero]
    unfold Cpoly
    change (Polynomial.lcoeff ℚ (k+1)) _=_
    rw [map_sum]
    by_cases hk:k+1<s
    · rw [sum_eq_single (k+1)]
      · simp
      · intro b hb hne
        by_cases hb0:b=0 <;> simp [hb0,Polynomial.coeff_X_pow,Ne.symm hne]
      · intro h; exact (h (mem_range.mpr hk)).elim
    · rw [Nat.choose_eq_zero_of_lt (by omega : s<k+1+1),Nat.cast_zero]
      apply sum_eq_zero
      intro b hb
      have hne:b≠k+1 := by have :=mem_range.mp hb; omega
      by_cases hb0:b=0 <;> simp [hb0,Polynomial.coeff_X_pow,Ne.symm hne]

noncomputable def Wpoly {L:ℕ} (m:Fin L→ℕ) : QPoly :=
  ∑ i,Polynomial.C (m i:ℚ) * (P (lengthAt i.val))^(m i-1) *
    ∏ j∈univ.erase i,(P (lengthAt j.val))^(m j)

noncomputable def Fpoly {L:ℕ} (m:Fin L→ℕ) : QPoly :=
  Vpoly m*Cpoly (∑ i,m i)+Wpoly m

theorem V_div_factor {L:ℕ} (m:Fin L→ℕ) (hm:∀ i,0<m i) (i:Fin L) :
    Vpoly m=P (lengthAt i.val)*((P (lengthAt i.val))^(m i-1)*
      ∏ j∈univ.erase i,(P (lengthAt j.val))^(m j)) := by
  classical
  unfold Vpoly
  rw [←prod_erase_mul _ _ (mem_univ i)]
  have hi:=hm i
  conv_lhs => rw [←show m i-1+1=m i by omega,pow_succ]
  ring

theorem Fpoly_coe {L:ℕ} (m:Fin L→ℕ) (hm:∀ i,0<m i) :
    (Fpoly m:PS)=FaceSeries m := by
  classical
  unfold Fpoly FaceSeries
  rw [Polynomial.coe_add,Polynomial.coe_mul]
  change V m*(Cpoly (∑ i,m i):PS)+(Wpoly m:PS) =
    V m*((Cpoly (∑ i,m i):PS)+invSum m)
  rw [mul_add]
  congr 1
  unfold Wpoly invSum
  change (Polynomial.coeToPowerSeries.ringHom (R:=ℚ)) _ = _
  rw [map_sum,mul_sum]
  apply sum_congr rfl
  intro i hi
  have hv := congrArg (fun f:QPoly=>(f:PS)) (V_div_factor m hm i)
  simp only [Polynomial.coe_mul,Polynomial.coe_pow] at hv
  change V m=p i.val*(_*_) at hv
  rw [hv]
  have hinv:=MvPowerSeries.mul_inv_cancel (p i.val) (by rw [←PowerSeries.constantCoeff_eq]; exact p_const_ne _)
  simp only [map_mul,Polynomial.coeToPowerSeries.ringHom_apply,Polynomial.coe_C,Polynomial.coe_pow]
  calc
    _ = _ * (p i.val*(p i.val)⁻¹) := by rw [hinv,mul_one]
    _ = _ := by unfold p; ring

end FSPrefix
