module
public import Shift
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
@[expose] public section
open Finset
namespace FSPrefix
open scoped PowerSeries

theorem jet_refl (b:ℕ) (f:PS) : Jet b f f :=fun _ _=>rfl
theorem jet_symm {b:ℕ}{f g:PS} (h:Jet b f g) : Jet b g f :=fun j hj=>(h j hj).symm
theorem jet_trans {b:ℕ}{f g r:PS} (h:Jet b f g)(h':Jet b g r) : Jet b f r :=
  fun j hj=>(h j hj).trans (h' j hj)

theorem jet_sub {b:ℕ}{f g u v:PS}(h:Jet b f g)(h':Jet b u v) : Jet b (f-u) (g-v) := by
  intro j hj
  rw [map_sub,map_sub,h j hj,h' j hj]

theorem jet_sum {ι:Type} (b:ℕ) (S:Finset ι) (f g:ι→PS)
    (h:∀ i∈S,Jet b (f i) (g i)) : Jet b (∑ i∈S,f i) (∑ i∈S,g i) := by
  intro j hj
  rw [map_sum,map_sum]
  exact sum_congr rfl (fun i hi=>h i hi j hj)

theorem jet_prod {ι:Type} (b:ℕ) (S:Finset ι) (f g:ι→PS)
    (h:∀ i∈S,Jet b (f i) (g i)) : Jet b (∏ i∈S,f i) (∏ i∈S,g i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [Jet]
  | @insert i S hi ih =>
    rw [prod_insert hi,prod_insert hi]
    exact jet_mul (h i (mem_insert_self _ _)) (ih fun j hj=>h j (mem_insert_of_mem hj))

theorem jet_pow {b:ℕ}{f g:PS} (h:Jet b f g) (n:ℕ) : Jet b (f^n) (g^n) := by
  induction n with
  | zero => simp [Jet]
  | succ n ih => rw [pow_succ,pow_succ]; exact jet_mul ih h

theorem jet_high_mul (b a:ℕ) (ha:b≤a) (f:PS) : Jet b (y^a*f) 0 := by
  intro j hj
  unfold y
  rw [PowerSeries.coeff_X_pow_mul',ite_eq_right (by omega),map_zero]

theorem jet_of_sub_high {b a:ℕ}{f g r:PS} (ha:b≤a)
    (h:f-g=y^a*r) : Jet b f g := by
  intro j hj
  apply sub_eq_zero.mp
  rw [←map_sub,h]
  exact (jet_high_mul b a ha r j hj).trans (map_zero _)

theorem A_pow_high (b i m:ℕ) (h:b≤lengthAt i) : Jet b (A i^m) 1 := by
  have hA:Jet b (A i) 1 := by
    apply jet_of_sub_high h (r:= -1)
    unfold A
    ring
  simpa using jet_pow hA m

theorem A_pow_linear (b i m:ℕ) (h:b≤2*lengthAt i) :
    Jet b (A i^m) (1-PowerSeries.C (m:ℚ)*y^(lengthAt i)) := by
  induction m with
  | zero => simp [Jet]
  | succ m ih =>
    rw [pow_succ]
    apply jet_trans (jet_mul ih (jet_refl b (A i)))
    apply jet_of_sub_high h (r:=PowerSeries.C (m:ℚ))
    unfold A
    push_cast
    rw [map_add,map_one,show 2*lengthAt i=lengthAt i+lengthAt i by omega,pow_add]
    ring

theorem T_high (b i m:ℕ) (h:b≤lengthAt i) :
    Jet b (PowerSeries.C (m:ℚ)*y^(lengthAt i)*(A i)⁻¹) 0 := by
  have HE : PowerSeries.C (m:ℚ)*y^(lengthAt i)*(A i)⁻¹ =
      y^(lengthAt i)*(PowerSeries.C (m:ℚ)*(A i)⁻¹) := by ring
  rw [HE]
  exact jet_high_mul _ _ h _

theorem T_linear (b i m:ℕ) (h:b≤2*lengthAt i) :
    Jet b (PowerSeries.C (m:ℚ)*y^(lengthAt i)*(A i)⁻¹)
      (PowerSeries.C (m:ℚ)*y^(lengthAt i)) := by
  apply jet_of_sub_high h (r:=PowerSeries.C (m:ℚ)*(A i)⁻¹)
  conv_lhs => rw [A_inv_add i]
  rw [show 2*lengthAt i=lengthAt i+lengthAt i by omega,pow_add]
  ring

theorem lengthAt_ge2 (i:ℕ) : 2≤lengthAt i := by
  unfold lengthAt
  rw [pow_succ]
  have hp:0<2^i := by positivity
  omega

theorem lengthAt_gap {i j:ℕ} (h:i<j) : lengthAt i+2≤lengthAt j := by
  have hpow: lengthAt i*2≤lengthAt j := by
    unfold lengthAt
    rw [←pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have :=lengthAt_ge2 i
  omega

theorem g_coeff (a j:ℕ) : PowerSeries.coeff j (g a)=if j<a then 1 else 0 := by
  unfold g G
  change PowerSeries.coeff j ((Polynomial.coeToPowerSeries.ringHom (R:=ℚ)) _) = _
  rw [map_sum,map_sum]
  simp only [map_pow,Polynomial.coeToPowerSeries.ringHom_apply,Polynomial.coe_X,
    PowerSeries.coeff_X_pow]
  split_ifs with hj
  · rw [sum_eq_single j]
    · simp
    · intro i hi hne; simp [Ne.symm hne]
    · intro h; exact (h (mem_range.mpr hj)).elim
  · apply sum_eq_zero
    intro i hi
    have hne:j≠i := by have :=mem_range.mp hi; omega
    simp [hne]

end FSPrefix
