module
public import FixedChebKernelExpand
@[expose] public section
noncomputable section
namespace Erdos1991Cesaro.FixedCheb
open Finset Set
open scoped BigOperators Classical

private theorem k_zero_off {n k j : ℕ} (i : Fin n) (c t : ℝ)
    (hi : i∉active n k j t) : shellK c (rad k j) (chebAngle i) t = 0 := by
  apply shellK_zero (rad_pos _ _)
  apply le_of_not_gt
  exact fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)

theorem actualH_abs (u : Data) (hu : BoundedData u) {c : ℝ} (hc : 0<c)
    {k n : ℕ} (hN : 2^k≤n) (hn : n<2*2^k) (j : ℕ) (t : ℝ) :
    |actualH u c k j n t| ≤ 102/c := by
  let r:=rad k j
  let T:=active n k j t
  have hr : 0<r := rad_pos _ _
  have hnR : (0:ℝ)<n := by exact_mod_cast (lt_of_lt_of_le (by positivity : 0<2^k) hN)
  let A := (1/(n:ℝ))*(6/(c*r))
  have hA : 0≤A := by dsimp [A]; positivity
  have bound : |actualH u c k j n t| ≤ (T.card:ℝ)*A := by
    apply sum_abs_support
    · intro i hi
      simp only [k_zero_off i c t hi,mul_zero]
    · intro i _
      rw [abs_mul]
      exact mul_le_mul (shellCoef_abs u hu i)
        (shellK_abs (c:=c) (r:=r) hc hr) (abs_nonneg _) (by positivity)
  have hcT : (T.card:ℝ)≤17*(n:ℝ)*r := active_card_scale hN hn t
  calc
    _ ≤ _ := bound
    _ ≤ (17*(n:ℝ)*r)*A := mul_le_mul_of_nonneg_right hcT hA
    _ = _ := by dsimp [A]; field_simp [hc.ne',hr.ne',hnR.ne'] <;> ring

theorem actualH_lip (u : Data) (hu : BoundedData u) {c : ℝ} (hc : 0<c)
    {k n : ℕ} (hN : 2^k≤n) (hn : n<2*2^k) (j : ℕ) (t s : ℝ) :
    |actualH u c k j n t-actualH u c k j n s| ≤
      ((34*lipConst c)/rad k j)*|t-s| := by
  let r:=rad k j
  let T:=active n k j t ∪ active n k j s
  let g:=fun i:Fin n => shellCoef u n i *
    (shellK c r (chebAngle i) t-shellK c r (chebAngle i) s)
  have hr : 0<r := rad_pos _ _
  have hnR : (0:ℝ)<n := by exact_mod_cast (lt_of_lt_of_le (by positivity : 0<2^k) hN)
  have hL : 0≤lipConst c := by dsimp [lipConst]; positivity
  let A:=(1/(n:ℝ))*((lipConst c/r^2)*|t-s|)
  have hA : 0≤A := by dsimp [A]; positivity
  have he : actualH u c k j n t-actualH u c k j n s = ∑ i,g i := by
    unfold actualH
    rw [←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [g,r]; ring
  have bound : |∑ i,g i| ≤ (T.card:ℝ)*A := by
    apply sum_abs_support
    · intro i hi
      have ht : i∉active n k j t := fun hh=>hi (Finset.mem_union.mpr (Or.inl hh))
      have hs : i∉active n k j s := fun hh=>hi (Finset.mem_union.mpr (Or.inr hh))
      simp [g,r,k_zero_off i c t ht,k_zero_off i c s hs]
    · intro i _
      dsimp [g]
      rw [abs_mul]
      exact mul_le_mul (shellCoef_abs u hu i) (shellK_lip hc hr _ t s) (abs_nonneg _) (by positivity)
  have hcs : (T.card:ℝ) ≤ ((active n k j t).card:ℝ)+((active n k j s).card:ℝ) := by
    exact_mod_cast Finset.card_union_le (active n k j t) (active n k j s)
  have hcT : (T.card:ℝ)≤34*(n:ℝ)*r := by
    have H:=add_le_add (active_card_scale (j:=j) hN hn t) (active_card_scale (j:=j) hN hn s)
    dsimp [r]; linarith
  rw [he]
  calc
    _ ≤ _ := bound
    _ ≤ (34*(n:ℝ)*r)*A := mul_le_mul_of_nonneg_right hcT hA
    _ = _ := by
      change (34*(n:ℝ)*r)*A = (34*lipConst c/r)*|t-s|
      dsimp [A]
      field_simp [hr.ne',hnR.ne'] <;> ring

/-- Literal angular decomposition of the fixed Chebyshev interpolation of arbitrary bounded row data.
The parameter t is not restricted to a set depending on the data. -/
theorem actual_annuli (u : Data) (hu : BoundedData u)
    {a b : ℝ} (ha : 0<a) (hab : a<b) (hb : b<Real.pi) :
    ∃ C : ℝ, 0<C ∧ ∀ k : ℕ, ∃ E : ℕ→ℝ→ℝ, ∃ H : ℕ→ℕ→ℝ→ℝ,
      (∀ n, 2^k≤n → n<2*2^k → ∀ t∈Icc a b,
        rowEval u n t = E n t + ∑ j ∈ Finset.Icc 1 k,
           Real.cos ((n:ℝ)*t)*H j n t) ∧
      (∀ n, 2^k≤n → n<2*2^k → ∀ t∈Icc a b, |E n t|≤C) ∧
      (∀ j∈Finset.Icc 1 k, ∀ n, 2^k≤n → n<2*2^k → ∀ t∈Icc a b, |H j n t|≤C) ∧
      (∀ j∈Finset.Icc 1 k, ∀ n, 2^k≤n → n<2*2^k → ∀ t∈Icc a b, ∀ s∈Icc a b,
        |H j n t-H j n s|≤(C/rad k j)*|t-s|) := by
  obtain ⟨c,hc,hch⟩:=interior_chord ha hab hb
  let C:=1+17*Real.pi+102/c+34*lipConst c
  have hL : 0≤lipConst c := by dsimp [lipConst]; positivity
  have hQ : 0≤102/c := by positivity
  have hC1 : 17*Real.pi≤C := by dsimp [C]; linarith
  have hC2 : 102/c≤C := by dsimp [C]; linarith [Real.pi_pos]
  have hC3 : 34*lipConst c≤C := by dsimp [C]; linarith [Real.pi_pos]
  refine ⟨C,(show 0<17*Real.pi by positivity).trans_le hC1,?_⟩
  intro k
  refine ⟨actualNear u k, actualH u c k, ?_, ?_, ?_, ?_⟩
  · intro n _ _ t ht
    exact actual_expansion u hc ha.le hb.le hch k n ht
  · intro n hN hn t ht
    exact (actualNear_abs u hu hN hn ⟨ha.le.trans ht.1,ht.2.trans hb.le⟩).trans hC1
  · intro j _ n hN hn t _
    exact (actualH_abs u hu hc hN hn j t).trans hC2
  · intro j _ n hN hn t _ s _
    exact (actualH_lip u hu hc hN hn j t s).trans
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hC3 (rad_pos _ _).le) (abs_nonneg _))

#print axioms actual_annuli
end Erdos1991Cesaro.FixedCheb
