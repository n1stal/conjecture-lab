module
public import ESSPrescribedCutoff
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

@[expose] public section
namespace ESS1967
open Finset
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 500000

/-- Actual positive primitive integer sets, without a squarefree restriction. -/
def PrimitiveA (A : Set ℕ) : Prop :=
  (∀ a∈A, 0<a) ∧ (∀ a∈A, ∀ b∈A, a∣b → a=b)

/-- The squarefree remainders belonging to a fixed square part.  Remainder
1 is removed here and accounted for by a finite square-reciprocal bound. -/
def squarePartFamily (A : Set ℕ) (k : ℕ) : Set ℕ :=
  {b | 1<b ∧ Squarefree b ∧ k^2*b∈A}

theorem squarePart_family_primitive {A : Set ℕ} {k : ℕ}
    (hA : PrimitiveA A) (hk : 0<k) :
    PrimitiveSquarefree (squarePartFamily A k) := by
  constructor
  · intro b hb
    exact ⟨hb.1,hb.2.1⟩
  · intro a ha b hb hd
    have he := hA.2 _ ha.2.2 _ hb.2.2 (Nat.mul_dvd_mul_left (k^2) hd)
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hk 2) he

private theorem square_inv_step (k : ℕ) (hk : 0<k) :
    (((k+1 : ℕ):ℝ)^2)⁻¹ ≤ (k:ℝ)⁻¹-(((k+1:ℕ):ℝ))⁻¹ := by
  have h0 : (0:ℝ)<k := by exact_mod_cast hk
  have h1 : (0:ℝ)<(k:ℝ)+1 := by positivity
  push_cast
  simp only [inv_eq_one_div]
  have he : (1/(k:ℝ)-1/((k:ℝ)+1)) = 1 / ((k:ℝ)*((k:ℝ)+1)) := by
    field_simp [h0.ne',h1.ne']
    ring
  rw [he]
  apply one_div_le_one_div_of_le (by positivity)
  nlinarith

private theorem square_weights_strong (K : ℕ) (hK : 0<K) :
    (∑ k∈Icc 1 K, ((k:ℝ)^2)⁻¹) ≤ 2-(K:ℝ)⁻¹ := by
  induction K with
  | zero => omega
  | succ k ih =>
    by_cases hk : k=0
    · subst k
      norm_num
    · have hp : 0<k := Nat.pos_of_ne_zero hk
      have he : Icc 1 (k+1) = insert (k+1) (Icc 1 k) := by
        ext x
        simp only [mem_Icc,mem_insert]
        omega
      rw [he,Finset.sum_insert (by simp [mem_Icc])]
      have h₁ := ih hp
      have h₂ := square_inv_step k hp
      linarith

theorem orlicz_square_weights_le_two (K : ℕ) :
    (∑ k∈Icc 1 K, ((k:ℝ)^2)⁻¹) ≤ 2 := by
  by_cases hK : K=0
  · subst K
    simp
  · exact (square_weights_strong K (Nat.pos_of_ne_zero hK)).trans
      (sub_le_self _ (by positivity))

/-- Each finite cutoff is covered by the actual squarefree decompositions.
Overcounting all possible decompositions is legitimate because their
reciprocal weights are nonnegative. -/
theorem square_part_reciprocal_le {x : ℝ} {K : ℕ}
    (hx : 100<x) (hK : x≤(K:ℝ)^2) {A : Set ℕ} (hA : PrimitiveA A) :
    reciprocalBelowReal A x ≤
      2 + ∑ k∈Icc 1 K, ((k:ℝ)^2)⁻¹*reciprocalBelowReal (squarePartFamily A k) x := by
  let S : Finset ℕ := (range ⌈x⌉₊).filter (fun a=>a∈A)
  let B : Finset ℕ := range ⌈x⌉₊
  let J : Finset ℕ := Icc 1 K
  let T : Finset (ℕ×ℕ) := (J ×ˢ B).filter
    (fun p=>p.2=1 ∨ p.2∈squarePartFamily A p.1)
  let f : ℕ×ℕ→ℕ := fun p=>p.1^2*p.2
  have hsub : S⊆T.image f := by
    intro a ha
    have haA : a∈A := (mem_filter.mp ha).2
    have hax : (a:ℝ)<x := Nat.lt_ceil.mp (mem_range.mp (mem_filter.mp ha).1)
    obtain ⟨b,k,hb,hk,he,hB⟩ := Nat.sq_mul_squarefree_of_pos (hA.1 a haA)
    have hk2 : 1≤k^2 := Nat.one_le_pow _ _ hk
    have hba : b≤a := by
      calc
        b=1*b := (one_mul b).symm
        _≤k^2*b := Nat.mul_le_mul_right b hk2
        _=a := he
    have hka : k^2≤a := by
      calc
        k^2=k^2*1 := (mul_one _).symm
        _≤k^2*b := Nat.mul_le_mul_left _ hb
        _=a := he
    have hkK : k≤K := by
      have hh : (k:ℝ)^2≤(K:ℝ)^2 :=
        (show (k:ℝ)^2≤(a:ℝ) by exact_mod_cast hka).trans (hax.le.trans hK)
      exact_mod_cast (sq_le_sq₀ (Nat.cast_nonneg k) (Nat.cast_nonneg K)).mp hh
    apply mem_image.mpr
    refine ⟨(k,b),?_,he⟩
    apply mem_filter.mpr
    refine ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨hk,hkK⟩,
      mem_range.mpr (Nat.lt_ceil.mpr ((show (b:ℝ)≤a by exact_mod_cast hba).trans_lt hax))⟩,?_⟩
    change b=1 ∨ b∈squarePartFamily A k
    by_cases h : b=1
    · exact Or.inl h
    · exact Or.inr ⟨by omega,hB,he.symm ▸ haA⟩
  have hsum : (∑ a∈S,(a:ℝ)⁻¹)≤∑p∈T,(f p:ℝ)⁻¹ :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _=>by positivity)).trans
      (Finset.sum_image_le_of_nonneg (fun _ _=>by positivity))
  have h1B : 1∈B := mem_range.mpr (Nat.lt_ceil.mpr (by
    simpa only [Nat.cast_one] using (show (1:ℝ)<x by linarith)))
  have hper : ∀ k:ℕ,
      (∑ b∈B, if b=1 ∨ b∈squarePartFamily A k then ((k^2*b:ℕ):ℝ)⁻¹ else 0) =
        ((k:ℝ)^2)⁻¹ + ((k:ℝ)^2)⁻¹*reciprocalBelowReal (squarePartFamily A k) x := by
    intro k
    have he (b:ℕ) :
        (if b=1 ∨ b∈squarePartFamily A k then ((k^2*b:ℕ):ℝ)⁻¹ else 0) =
          (if b=1 then ((k:ℝ)^2)⁻¹ else 0) +
          (if b∈squarePartFamily A k then ((k:ℝ)^2)⁻¹*(b:ℝ)⁻¹ else 0) := by
      by_cases hb : b=1
      · subst b
        have hn : 1∉squarePartFamily A k := by simp [squarePartFamily]
        simp [hn]
      · by_cases hs : b∈squarePartFamily A k
        · simp only [hb,hs,false_or,ite_false,ite_true,zero_add,Nat.cast_mul,Nat.cast_pow]
          rw [mul_inv_rev]
          ring
        · simp [hb,hs]
    simp_rw [he]
    rw [Finset.sum_add_distrib]
    have hs₁ : (∑ b∈B,if b=1 then ((k:ℝ)^2)⁻¹ else 0)=((k:ℝ)^2)⁻¹ := by
      rw [Finset.sum_eq_single 1]
      · simp
      · intro b _ h
        simp [h]
      · intro h
        exact (h h1B).elim
    rw [hs₁]
    congr 1
    unfold reciprocalBelowReal reciprocalBelow
    change (∑b∈B,if b∈squarePartFamily A k then ((k:ℝ)^2)⁻¹*(b:ℝ)⁻¹ else 0) =
      ((k:ℝ)^2)⁻¹ * ∑b∈B.filter (fun b=>b∈squarePartFamily A k),(b:ℝ)⁻¹
    rw [Finset.mul_sum,Finset.sum_filter]
  change reciprocalBelowReal A x ≤ _ at hsum ⊢
  have he : (∑p∈T,(f p:ℝ)⁻¹) =
      ∑k∈J, (((k:ℝ)^2)⁻¹ + ((k:ℝ)^2)⁻¹*reciprocalBelowReal (squarePartFamily A k) x) := by
    unfold T
    rw [Finset.sum_filter,Finset.sum_product]
    apply Finset.sum_congr rfl
    intro k _
    exact hper k
  rw [he,Finset.sum_add_distrib] at hsum
  exact hsum.trans (add_le_add (orlicz_square_weights_le_two K) le_rfl)

theorem orlicz_square_part_le {x : ℝ} {K : ℕ}
    (hx : 100<x) (hK : x≤(K:ℝ)^2) {A : Set ℕ} (hA : PrimitiveA A) :
    normalizedBelowReal A x ≤
      2*Real.sqrt (prescribedL x)/Real.log x +
      ∑ k∈Icc 1 K, ((k:ℝ)^2)⁻¹*normalizedBelowReal (squarePartFamily A k) x := by
  have hz : 0≤Real.sqrt (prescribedL x)/Real.log x :=
    div_nonneg (Real.sqrt_nonneg _) (Real.log_pos (by linarith)).le
  have h := mul_le_mul_of_nonneg_left (square_part_reciprocal_le hx hK hA) hz
  unfold normalizedBelowReal
  rw [mul_add,mul_sum] at h
  calc
    _ ≤ _ := h
    _ = _ := by
      congr 1
      · ring
      · apply Finset.sum_congr rfl
        intro k _
        ring

#print axioms squarePart_family_primitive
#print axioms orlicz_square_weights_le_two
#print axioms orlicz_square_part_le

end
end ESS1967
