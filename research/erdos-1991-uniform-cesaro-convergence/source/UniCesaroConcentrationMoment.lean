module
public import UniCesaroConcentrationCount
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

@[expose] public section
noncomputable section
namespace Erdos1991Cesaro.Uniform
open Finset
open scoped BigOperators Classical
set_option maxHeartbeats 400000

theorem lawExpect_monomial {I : Type*} [Fintype I] [DecidableEq I]
    {Ω : I → Type*} [∀ i,Fintype (Ω i)]
    (w X : ∀ i,Ω i→ℝ) {k : ℕ} (f : Fin k→I) :
    lawExpect (productLaw w) (fun ω=>∏ j,X (f j) (ω (f j))) =
      ∏ i, lawExpect (w i) (fun a=>X i a ^ occurrence f i) := by
  classical
  have he (ω : ∀ i,Ω i) :
      (∏ j,X (f j) (ω (f j))) = ∏ i,X i (ω i)^occurrence f i := by
    rw [← Finset.prod_fiberwise' (Finset.univ : Finset (Fin k)) f (fun i=>X i (ω i))]
    apply Finset.prod_congr rfl
    intro i _
    simp [occurrence,Finset.prod_const]
  simp_rw [he]
  exact lawExpect_product w (fun i a=>X i a ^ occurrence f i)

theorem lawExpect_row_sum_power {I : Type*} [Fintype I] [DecidableEq I]
    {Ω : I → Type*} [∀ i,Fintype (Ω i)]
    (w X : ∀ i,Ω i→ℝ) (k : ℕ) :
    lawExpect (productLaw w) (fun ω=>(∑ i,X i (ω i))^k) =
      ∑ f : Fin k→I, ∏ i,lawExpect (w i) (fun a=>X i a ^ occurrence f i) := by
  classical
  calc
    _ = ∑ f : Fin k→I, lawExpect (productLaw w) (fun ω=>∏ j,X (f j) (ω (f j))) := by
      unfold lawExpect
      simp_rw [Fintype.sum_pow,Finset.mul_sum]
      exact Finset.sum_comm
    _ = _ := Finset.sum_congr rfl (fun f _=>lawExpect_monomial w X f)

/-- Full finite independent even-moment inequality. The constant p^(2p)
comes from the surviving words; the power of the number of rows is p. -/
theorem independent_even_moment {I : Type*} [Fintype I] [DecidableEq I]
    [Nonempty I] {Ω : I →Type*} [∀ i,Fintype (Ω i)]
    (w X : ∀ i,Ω i→ℝ)
    (hw : ∀ i a,0 ≤ w i a) (hs : ∀ i,∑ a,w i a = 1)
    (hzero : ∀ i,lawExpect (w i) (X i)=0)
    {B:ℝ} (hB:0≤B) (hX : ∀ i a,0 < w i a → |X i a| ≤ B) (p:ℕ) :
    lawExpect (productLaw w) (fun ω=>|∑ i,X i (ω i)| ^(2*p)) ≤
      ((Fintype.card I:ℕ):ℝ)^p * (p:ℝ)^(2*p) * B^(2*p) := by
  classical
  have he (ω : ∀ i,Ω i) : |∑ i,X i (ω i)| ^(2*p) = (∑ i,X i (ω i))^(2*p) := by
    rw [pow_mul (|∑ i,X i (ω i)|) 2 p,pow_mul (∑ i,X i (ω i)) 2 p,sq_abs]
  simp_rw [he,lawExpect_row_sum_power]
  let G := survivingWords I p
  let F : (Fin (2*p)→I)→ℝ := fun f=>∏ i,lawExpect (w i) (fun a=>X i a ^ occurrence f i)
  change (∑ f,F f) ≤ _
  have hvan : ∀ f ∉ G, F f = 0 := by
    intro f hf
    have h : ¬ ∀ i,occurrence f i≠1 := by
      intro h
      exact hf (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    push_neg at h
    obtain ⟨i,hi⟩:=h
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp only [hi,pow_one,hzero]
  have hsum : (∑ f,F f) = ∑ f∈G,F f := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro f _ hf
    exact hvan f hf
  rw [hsum]
  have hF (f : Fin (2*p)→I) : F f ≤ B^(2*p) := by
    have hi (i : I) : |lawExpect (w i) (fun a=>X i a ^ occurrence f i)| ≤ B^occurrence f i := by
      apply lawExpect_abs_le _ _ (hw i) (hs i)
      intro a ha
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hX i a ha) _
    calc
      _ ≤ |F f| := le_abs_self _
      _ = ∏ i, |lawExpect (w i) (fun a=>X i a^occurrence f i)| := Finset.abs_prod _ _
      _ ≤ ∏ i, B^occurrence f i := Finset.prod_le_prod₀ (fun _ _=>abs_nonneg _) (fun i _=>hi i)
      _ = B^(2*p) := by rw [Finset.prod_pow_eq_pow_sum,occurrence_sum]
  calc
    _ ≤ ∑ f∈G,B^(2*p) := Finset.sum_le_sum (fun f _=>hF f)
    _ = (G.card:ℝ)*B^(2*p) := by simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hB _)
      exact_mod_cast survivingWords_card (I:=I) p

end Erdos1991Cesaro.Uniform
