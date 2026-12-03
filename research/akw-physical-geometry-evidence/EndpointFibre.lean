import Normalization

open scoped BigOperators
namespace AKW
noncomputable section
variable {I J : Type*} [Fintype I] [Fintype J] [LinearOrder J]

def core (x : I ⊕ J → ℝ) : I → ℝ := fun i => x (.inl i)
def mid (x : I ⊕ J → ℝ) : J → ℝ := fun j => x (.inr j)

/-- Decreasing free coordinates between the last head and first tail entries. -/
def fibreCone (C : Set (I → ℝ)) (lo hi : I) : Set (I ⊕ J → ℝ) :=
  {x | core x ∈ C ∧ Antitone (mid x) ∧
    ∀ j, core x lo ≤ mid x j ∧ mid x j ≤ core x hi}

def Endpoint (lo hi : I) (x : I ⊕ J → ℝ) : Prop :=
  ∀ j, mid x j = core x lo ∨ mid x j = core x hi

omit [Fintype I] [Fintype J] in
theorem fibre_scale {C : Set (I → ℝ)} (hC : PosScale C) {lo hi : I} :
    PosScale (fibreCone (J := J) C lo hi) := by
  intro x hx t ht
  rcases hx with ⟨hx, ho, hb⟩
  refine ⟨hC hx ht, ?_, ?_⟩
  · intro i j hij
    exact mul_le_mul_of_nonneg_left (ho hij) ht.le
  · intro j
    exact ⟨mul_le_mul_of_nonneg_left (hb j).1 ht.le, mul_le_mul_of_nonneg_left (hb j).2 ht.le⟩

theorem core_mass_pos {C : Set (I → ℝ)} {lo hi : I}
    (hn : ∀ u ∈ C, ∀ i, 0 ≤ u i)
    {x : I ⊕ J → ℝ} (hx : x ∈ slice (fibreCone C lo hi)) : 0 < mass (core x) := by
  have hc := hx.1.1
  have hsum : 0 ≤ mass (core x) := Finset.sum_nonneg (fun i _ => hn _ hc i)
  by_contra! he
  have hzero : mass (core x) = 0 := le_antisymm he hsum
  have hc0 : ∀ i, core x i = 0 := by
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun i (_ : i ∈ (Finset.univ : Finset I)) =>
      hn _ hc i)).mp hzero
    exact fun i => this i (Finset.mem_univ _)
  have h0 : ∀ i, x i = 0 := by
    intro i; cases i with
    | inl i => exact hc0 i
    | inr j =>
        have hb := hx.1.2.2 j
        rw [hc0 lo, hc0 hi] at hb
        exact le_antisymm hb.2 hb.1
  have hm := hx.2
  simp [mass,h0] at hm

/-- The sufficiency direction of extremality, keeping both trace normalizations explicit. -/
theorem fibre_extreme_of_core_extreme {C : Set (I → ℝ)} {lo hi : I}
    (hC : PosScale C) (hn : ∀ u ∈ C, ∀ i, 0 ≤ u i)
    {x : I ⊕ J → ℝ} (hx : x ∈ slice (fibreCone C lo hi))
    (hc : normed (core x) ∈ (slice C).extremePoints ℝ) (hE : Endpoint lo hi x) :
    x ∈ (slice (fibreCone C lo hi)).extremePoints ℝ := by
  refine ⟨hx, ?_⟩
  intro y hy z hz hs
  rcases hs with ⟨a,b,ha,hb,_,hxyz⟩
  have h (i) : a * y i + b * z i = x i := congrFun hxyz i
  have mx := core_mass_pos hn hx
  have my := core_mass_pos hn hy
  have mz := core_mass_pos hn hz
  have en := extreme_normalized_chord hC hy.1.1 hz.1.1 mx my mz ha hb
    (fun i => h (.inl i)) hc
  have hycore := eq_scale_of_normed_eq mx my en.1
  apply eq_of_const_ratio hy.2 hx.2 (t := mass (core y) / mass (core x))
  intro i; cases i with
  | inl i => exact hycore i
  | inr j =>
    rcases hE j with hj|hj
    · have shared : a * core y lo + b * core z lo = a * mid y j + b * mid z j := by
        exact (h (.inl lo)).trans (hj.symm.trans (h (.inr j)).symm)
      have hyj := eq_of_lower_chord ha hb (hy.1.2.2 j).1 (hz.1.2.2 j).1 shared
      change mid y j = _ * mid x j
      rw [← hyj, hj]; exact hycore lo
    · have shared : a * mid y j + b * mid z j = a * core y hi + b * core z hi := by
        exact (h (.inr j)).trans (hj.trans (h (.inl hi)).symm)
      have hyj := eq_of_lower_chord ha hb (hy.1.2.2 j).2 (hz.1.2.2 j).2 shared
      change mid y j = _ * mid x j
      rw [hyj, hj]; exact hycore hi

end
end AKW
