module
public import SupportFiber
public import Mathlib.Algebra.BigOperators.Field
@[expose] public section
namespace BinaryMW
open Matroid Finset Module Submodule Classical
noncomputable section
variable {n r:ℕ}

theorem rk_le_card (A:Columns n r) (S:Finset (Fin n)) : rk A S≤S.card := by
  unfold rk
  have he:Set.range (A∘(Subtype.val:↥S→Fin n))=A '' (S:Set (Fin n)):=by aesop
  rw [←he]
  let v:=A∘(Subtype.val:↥S→Fin n)
  have h:finrank F (span F (Set.range v))≤(Set.range v).toFinset.card:=finrank_span_le_card _
  have hc:=Fintype.card_range_le v
  rw [Set.toFinset_card] at h
  exact h.trans (by simpa using hc)

theorem rk_le_r (A:Columns n r) (S:Finset (Fin n)) : rk A S ≤ r := by
  unfold rk
  have h:=Submodule.finrank_le (span F (A '' (S:Set (Fin n))))
  simpa only [finrank_fintype_fun_eq_card,Fintype.card_fin] using h

theorem support_card_le {E:Type*} [DecidableEq E] (S:Finset (E×Bool)) : (support S).card≤S.card := by
  unfold support; exact Finset.card_image_le

theorem rank_doubled_eq (A:Columns n r) (S:Finset (Fin n×Bool)) :
    ((doubled A).eRk (S:Set (Fin n×Bool))).toNat=rk A (support S) := doubled_rank A S

theorem pow_sign_cancel (a b:ℕ)(h:b≤a) :
    ((-1:ℝ)^(a-b))=(-1)^a*(-1)^b := by
  have ha:a=a-b+b:=by omega
  calc
    (-1:ℝ)^(a-b) = (-1)^(a-b)*(((-1:ℝ)^b)*(-1)^b) := by rw [←pow_add,←two_mul,pow_mul];norm_num
    _ = (-1)^a*(-1)^b := by rw [←mul_assoc,←pow_add,←ha]

theorem left_axis_eq (A:Columns n r) (hV:span F (Set.range A)=⊤) (x:ℝ) :
    tutte (doubled A) x 0 =
      ∑ U:Finset (Fin n),(x-1)^(r-rk A U)*(-1)^(U.card-rk A U) := by
  unfold tutte
  rw [doubled_full_rank A hV]
  simp only [rank_doubled_eq,zero_sub]
  rw [←Fintype.sum_fiberwise (support:Finset (Fin n×Bool)→Finset (Fin n))]
  apply Finset.sum_congr rfl
  intro U _
  calc
    _ = (x-1)^(r-rk A U)*(-1)^rk A U*
          ∑ S:{S:Finset (Fin n×Bool)//support S=U},(-1:ℝ)^S.val.card := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro S _
      rw [S.property]
      have hle:rk A U≤S.val.card:= (rk_le_card A U).trans (by simpa only [S.property] using support_card_le S.val)
      rw [pow_sign_cancel _ _ hle]
      ring
    _ = _ := by rw [support_weight_sum]; norm_num
                rw [pow_sign_cancel _ _ (rk_le_card A U)]; ring

theorem left_axis_bound (A:Columns n r) (hV:span F (Set.range A)=⊤) {x:ℝ} (hx:1≤x) :
    |tutte (doubled A) x 0| ≤ liftAxis A x := by
  rw [left_axis_eq A hV]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  unfold liftAxis
  apply Finset.sum_le_sum
  intro U _
  simp [abs_mul,abs_pow,abs_of_nonneg (show 0≤x-1 by linarith)]

theorem right_axis_bound (A:Columns n r) (hV:span F (Set.range A)=⊤) {x:ℝ} (hx:1<x) :
    |tutte (doubled A) 0 x| ≤ rightAxis A x := by
  unfold tutte
  rw [doubled_full_rank A hV]
  simp only [rank_doubled_eq,zero_sub]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  rw [←Fintype.sum_fiberwise (support:Finset (Fin n×Bool)→Finset (Fin n))]
  unfold rightAxis
  apply Finset.sum_le_sum
  intro U _
  have hz:0<x-1:=by linarith
  calc
    _ = (∑ S:{S:Finset (Fin n×Bool)//support S=U},(x-1)^S.val.card)/(x-1)^rk A U := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro S _
      rw [S.property]
      have hle:rk A U≤S.val.card:= (rk_le_card A U).trans (by simpa only [S.property] using support_card_le S.val)
      simp only [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_pos hz]
      rw [pow_sub₀ (x-1) (ne_of_gt hz) hle,div_eq_mul_inv]
    _ ≤ _ := by
      rw [support_weight_sum,show 2*(x-1)+(x-1)^2=x*x-1 by ring]
#print axioms right_axis_bound
end
end BinaryMW
