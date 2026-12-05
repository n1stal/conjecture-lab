module
public import WrongLimitBase
public import WrongLimitFreshChoice
public import Mathlib.Data.Nat.Find

@[expose] public section
noncomputable section
namespace TuranErdos1980
open Set Filter
open scoped Topology Classical

/-- A stage is affordable both in polynomial degree and grid multiplicities.
The squared bound makes the grid-count rounding error tend to zero. -/
def affordableStage (P : ℕ → Polynomial ℝ) (n j : ℕ) : Prop :=
  (j+1)^2 ≤ n+1 ∧ (P j).natDegree < n+1

def blockStage (P : ℕ → Polynomial ℝ) (n : ℕ) : ℕ :=
  Nat.findGreatest (affordableStage P n) n

theorem blockStage_le (P : ℕ → Polynomial ℝ) (n : ℕ) : blockStage P n ≤ n :=
  Nat.findGreatest_le (P := affordableStage P n) n

theorem blockStage_tendsto (P : ℕ → Polynomial ℝ) : Tendsto (blockStage P) atTop atTop := by
  apply tendsto_atTop.2
  intro j
  filter_upwards [eventually_ge_atTop (max j (max ((j+1)^2) ((P j).natDegree)))] with n hn
  have hjn : j ≤ n := (le_max_left _ _).trans hn
  have hs : (j+1)^2 ≤ n := (le_trans (le_max_left _ _) (le_max_right _ _)).trans hn
  have hd : (P j).natDegree ≤ n := (le_trans (le_max_right _ _) (le_max_right _ _)).trans hn
  have hf : affordableStage P n j := ⟨by omega,by omega⟩
  exact Nat.le_findGreatest hjn hf

theorem blockStage_eventually_affordable (P : ℕ → Polynomial ℝ) :
    ∀ᶠ n : ℕ in atTop, affordableStage P n (blockStage P n) := by
  filter_upwards [eventually_ge_atTop (P 0).natDegree] with n hn
  have h0 : affordableStage P n 0 := by
    constructor
    · simp
    · omega
  exact Nat.findGreatest_spec (Nat.zero_le n) h0

/-- Each node slot independently has an infinite allowed set of exact roots near
its prescribed center. We select distinct representatives over every slot
of every row, including the finitely many early sizes. -/
def allowedRootSet (f : C(Interval,ℝ)) (P : ℕ → Polynomial ℝ) (r : ℕ → ℝ)
    (z : Σ n : ℕ, Fin (n+1)) : Set Interval :=
  let j := blockStage P z.1
  let q := grid j (centerIndex j z.1 z.2)
  {x | (q:ℝ) < (x:ℝ) ∧ (x:ℝ) < min 1 ((q:ℝ)+r j) ∧
    (P j).eval (x:ℝ) = f x}

theorem allowedRootSet_infinite (f : C(Interval,ℝ)) (hf : Crossing f)
    (P : ℕ → Polynomial ℝ)
    (hP : ∀ j i, (P j).eval (grid j i:ℝ) = f (grid j i))
    (r : ℕ → ℝ) (hr : ∀ j, 0 < r j) (z : Σ n : ℕ, Fin (n+1)) :
    (allowedRootSet f P r z).Infinite := by
  let j := blockStage P z.1
  let i := centerIndex j z.1 z.2
  exact hf j i (P j) (hP j i) (r j) (hr j)

/-- One actual globally distinct triangular array. For every sufficiently large
row size, its prescribed polynomial has degree strictly less than the size
and agrees exactly with f at every one of its nodes. -/
theorem exists_block_rows (f : C(Interval,ℝ)) (hf : Crossing f)
    (P : ℕ → Polynomial ℝ)
    (hP : ∀ j i, (P j).eval (grid j i:ℝ) = f (grid j i))
    (r : ℕ → ℝ) (hr : ∀ j, 0 < r j) :
    ∃ b : ℕ → ℕ, ∃ X : Rows, Tendsto b atTop atTop ∧
      (∀ n i, -1 < (X n i:ℝ) ∧ (X n i:ℝ) < 1) ∧
      Function.Injective (fun z : Σ n : ℕ, Fin (n+1) => X z.1 z.2) ∧
      (∀ᶠ n : ℕ in atTop, b n ≤ n ∧ (b n+1)^2 ≤ n+1 ∧
        (P (b n)).natDegree < n+1 ∧ ∀ i,
          (P (b n)).eval (X n i:ℝ) = f (X n i) ∧
          dist (X n i) (grid (b n) (centerIndex (b n) n i)) < r (b n)) := by
  let b := blockStage P
  obtain ⟨u,hu,hmem⟩ := exists_injective_allowed
    (⟨0,0⟩ : Σ n : ℕ, Fin (n+1)) (allowedRootSet f P r)
      (allowedRootSet_infinite f hf P hP r hr)
  let X : Rows := fun n i => u ⟨n,i⟩
  have hroot : ∀ n i, (grid (b n) (centerIndex (b n) n i):ℝ) < (X n i:ℝ) ∧
      (X n i:ℝ) < min 1 ((grid (b n) (centerIndex (b n) n i):ℝ)+r (b n)) ∧
      (P (b n)).eval (X n i:ℝ) = f (X n i) := by
    intro n i
    exact hmem ⟨n,i⟩
  have hint : ∀ n i, -1 < (X n i:ℝ) ∧ (X n i:ℝ) < 1 := by
    intro n i
    have hq : -1 ≤ (grid (b n) (centerIndex (b n) n i):ℝ) :=
      (grid (b n) (centerIndex (b n) n i)).property.1
    exact ⟨hq.trans_lt (hroot n i).1,
      (hroot n i).2.1.trans_le (min_le_left _ _)⟩
  refine ⟨b,X,blockStage_tendsto P,hint,?_,?_⟩
  · intro z w he
    apply hu
    exact he
  · filter_upwards [blockStage_eventually_affordable P] with n hn
    refine ⟨blockStage_le P n,hn.1,hn.2,fun i => ?_⟩
    obtain ⟨hlo,hhi,hev⟩ := hroot n i
    refine ⟨hev,?_⟩
    change dist (X n i:ℝ) (grid (b n) (centerIndex (b n) n i):ℝ) < r (b n)
    rw [Real.dist_eq,abs_of_pos (sub_pos.mpr hlo)]
    have hh := hhi.trans_le (min_le_right _ _)
    linarith

end TuranErdos1980
