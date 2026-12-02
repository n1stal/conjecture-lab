module
public import Poly
@[expose] public section
open Finset
namespace FSPrefix
open scoped PowerSeries

noncomputable def shiftHom : QPoly→+*PS :=
  (Polynomial.coeToPowerSeries.ringHom (R:=ℚ)).comp (Polynomial.compRingHom (Polynomial.X-1))

noncomputable def y : PS := PowerSeries.X
noncomputable def g (a:ℕ) : PS := (G a:PS)
noncomputable def A (i:ℕ) : PS := 1-y^(lengthAt i)
noncomputable def U {L:ℕ} (m:Fin L→ℕ) : PS := ∏ i,(A i.val)^(m i)
noncomputable def T {L:ℕ} (m:Fin L→ℕ) : PS :=
  ∑ i,PowerSeries.C (m i:ℚ)*y^(lengthAt i.val)*(A i.val)⁻¹
noncomputable def H {L:ℕ} (m:Fin L→ℕ) : PS :=
  U m*(g (∑ i,m i)-PowerSeries.C ((∑ i,m i:ℕ):ℚ)*y+(1-y)*T m)

theorem shift_P (a:ℕ) : shiftHom (P a)=g a := by
  change ((P a).comp (Polynomial.X-1):PS)=_
  rw [P_shift]
  rfl

theorem g_mul (i:ℕ) : (1-y)*g (lengthAt i)=A i := by
  have h:=congrArg (fun f:QPoly=>(f:PS)) (G_mul (lengthAt i))
  simp only [Polynomial.coe_mul,Polynomial.coe_sub,Polynomial.coe_X,
    Polynomial.coe_one,Polynomial.coe_pow] at h
  change g (lengthAt i)*(y-1)=y^(lengthAt i)-1 at h
  unfold A
  calc
    _ = -(g (lengthAt i)*(y-1)) := by ring
    _ = _ := by rw [h]; ring

theorem g_const (a:ℕ) (ha:0<a) : PowerSeries.constantCoeff (g a)=1 := by
  unfold g G
  change PowerSeries.constantCoeff (Polynomial.coeToPowerSeries.ringHom _) = _
  rw [map_sum,map_sum]
  simp only [map_pow,Polynomial.coeToPowerSeries.ringHom_apply,Polynomial.coe_X,
    PowerSeries.constantCoeff_X]
  rw [sum_eq_single 0]
  · simp
  · intro j hj hn; simp [hn]
  · intro hn; exact (hn (mem_range.mpr ha)).elim

theorem A_const (i:ℕ) : PowerSeries.constantCoeff (A i)=1 := by
  unfold A y lengthAt
  rw [map_sub,map_one,map_pow,PowerSeries.constantCoeff_X,zero_pow (by positivity),sub_zero]

theorem A_cancel (i:ℕ) : A i*(A i)⁻¹=1 := by
  apply MvPowerSeries.mul_inv_cancel
  rw [←PowerSeries.constantCoeff_eq,A_const]
  norm_num

theorem g_cancel (i:ℕ) : g (lengthAt i)*(g (lengthAt i))⁻¹=1 := by
  apply MvPowerSeries.mul_inv_cancel
  rw [←PowerSeries.constantCoeff_eq,g_const _ (by unfold lengthAt; positivity)]
  norm_num

theorem g_inv (i:ℕ) : (g (lengthAt i))⁻¹=(1-y)*(A i)⁻¹ := by
  have h:=g_cancel i
  calc
    _ = (g (lengthAt i))⁻¹*(A i*(A i)⁻¹) := by rw [A_cancel,mul_one]
    _ = (g (lengthAt i))⁻¹*((1-y)*g (lengthAt i))*(A i)⁻¹ := by rw [g_mul]; ring
    _ = (1-y)*(g (lengthAt i)*(g (lengthAt i))⁻¹)*(A i)⁻¹ := by ring
    _ = _ := by rw [h,mul_one]

theorem A_inv_add (i:ℕ) : (A i)⁻¹=1+y^(lengthAt i)*(A i)⁻¹ := by
  have h:=A_cancel i
  unfold A at h
  rw [sub_mul,one_mul] at h
  unfold A
  calc
    _ = ((1-y^(lengthAt i))⁻¹-y^(lengthAt i)*(1-y^(lengthAt i))⁻¹)+y^(lengthAt i)*(1-y^(lengthAt i))⁻¹ := by ring
    _ = _ := by rw [h]

theorem shift_V {L:ℕ} (m:Fin L→ℕ) :
    shiftHom (Vpoly m)=∏ i,(g (lengthAt i.val))^(m i) := by
  unfold Vpoly
  rw [map_prod]
  simp [map_pow,shift_P]

theorem shift_C (a:ℚ) : shiftHom (Polynomial.C a)=PowerSeries.C a := by
  change ((Polynomial.C a).comp (Polynomial.X-1):PS)=_
  rw [Polynomial.C_comp,Polynomial.coe_C]

theorem shift_W {L:ℕ} (m:Fin L→ℕ) (hm:∀ i,0<m i) :
    shiftHom (Wpoly m)=shiftHom (Vpoly m)*
      ∑ i,PowerSeries.C (m i:ℚ)*(g (lengthAt i.val))⁻¹ := by
  classical
  unfold Wpoly
  rw [map_sum,mul_sum]
  apply sum_congr rfl
  intro i hi
  have hv:=congrArg shiftHom (V_div_factor m hm i)
  simp only [map_mul,map_pow,shift_P] at hv
  rw [hv,map_mul,map_mul,map_pow,shift_P]
  rw [shift_C]
  calc
    _ = (PowerSeries.C (m i:ℚ)*g (lengthAt i.val)^(m i-1)*
      shiftHom (∏ j∈univ.erase i,P (lengthAt j.val)^(m j)))*
      (g (lengthAt i.val)*(g (lengthAt i.val))⁻¹) := by rw [g_cancel,mul_one]
    _ = _ := by ring

theorem scale_V {L:ℕ} (m:Fin L→ℕ) :
    (1-y)^(∑ i,m i)*shiftHom (Vpoly m)=U m := by
  rw [shift_V,←prod_pow_eq_pow_sum,←prod_mul_distrib]
  unfold U
  apply prod_congr rfl
  intro i _
  rw [←mul_pow,g_mul]

theorem shift_F {L:ℕ} (m:Fin L→ℕ) (hm:∀ i,0<m i) (hs:0<∑ i,m i) :
    (1-y)^(∑ i,m i)*shiftHom (Fpoly m)=H m := by
  unfold Fpoly H
  rw [map_add,map_mul,shift_W m hm,←mul_add,←mul_assoc,scale_V]
  congr 1
  rw [Cpoly_eq _ hs,map_sub,shift_P]
  rw [shift_C]
  simp_rw [g_inv]
  have he : (∑ i:Fin L,PowerSeries.C (m i:ℚ)*((1-y)*(A i.val)⁻¹)) =
      (1-y)*(PowerSeries.C ((∑ i,m i:ℕ):ℚ)+T m) := by
    unfold T
    rw [Nat.cast_sum,map_sum,←sum_add_distrib,mul_sum]
    apply sum_congr rfl
    intro i _
    conv_lhs => rw [A_inv_add]
    ring
  rw [he]
  ring

end FSPrefix
