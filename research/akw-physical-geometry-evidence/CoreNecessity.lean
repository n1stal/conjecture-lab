import FibreNecessity
open scoped BigOperators
namespace AKW
noncomputable section
variable {I J : Type*} [Fintype I] [Fintype J] [LinearOrder J]

/-- Lift a square chord with the very same lower/upper endpoint pattern, not
with the same normalization as the rectangular chord. -/
theorem fibre_extreme_core {C : Set (I → ℝ)} {lo hi : I}
    (hC : PosScale C) (hn : ∀ u ∈ C, ∀ i, 0 ≤ u i) (horder : ∀ u ∈ C, u lo ≤ u hi)
    {x : I ⊕ J → ℝ} (he : x ∈ (slice (fibreCone C lo hi)).extremePoints ℝ) :
    normed (core x) ∈ (slice C).extremePoints ℝ := by
  classical
  have hx := he.1
  have hp := fibre_extreme_endpoints hC hn he
  have mx := core_mass_pos hn hx
  have ms := normed_mem hC hx.1.1 mx
  refine ⟨ms,?_⟩
  intro y hy z hz hs
  rcases hs with ⟨a,b,ha,hb,_,hyz⟩
  let pat := fun (j : J) => mid x j = core x hi
  let fill := fun (w : I → ℝ) (j : J) => if pat j then w hi else w lo
  let ext := fun (w : I → ℝ) => Sum.elim w (fill w)
  have high (i j : J) (hij : i ≤ j) (hj : pat j) : pat i := by
    apply le_antisymm (hx.1.2.2 i).2
    change mid x j = core x hi at hj
    rw [←hj]; exact hx.1.2.1 hij
  have inside (w : I → ℝ) (hw : w ∈ C) : ext w ∈ fibreCone C lo hi := by
    have hle := horder _ hw
    refine ⟨hw,?_,?_⟩
    · intro i j hij
      change (if pat j then w hi else w lo) ≤ (if pat i then w hi else w lo)
      by_cases hj : pat j
      · simp [hj, high i j hij hj]
      · by_cases hi' : pat i <;> simp [hi',hj,hle]
    · intro j; change w lo ≤ fill w j ∧ fill w j ≤ w hi
      by_cases h : pat j <;> simp [fill,h,hle]
  have pm (w : I → ℝ) (hw : w ∈ slice C) : 0 < mass (ext w) := by
    apply sum_elim_mass_pos (by rw [hw.2]; norm_num)
    intro j; by_cases hj : pat j <;> simp [fill,hj,hn _ hw.1]
  have hcore (i) : (a * mass (core x)) * y i + (b * mass (core x)) * z i = core x i := by
    have hh := congrFun hyz i
    change a * y i + b * z i = core x i / mass (core x) at hh
    field_simp [mx.ne'] at hh
    linarith only [hh]
  have full (i) : (a * mass (core x)) * ext y i + (b * mass (core x)) * ext z i = x i := by
    cases i with
    | inl i => exact hcore i
    | inr j =>
      change _ * fill y j + _ * fill z j = mid x j
      by_cases hj : pat j
      · have h := hcore hi
        simpa [fill,hj] using h.trans (show mid x j = core x hi from hj).symm
      · have hjl : mid x j = core x lo := (hp j).resolve_right hj
        simpa only [fill,ite_eq_right hj,hjl] using hcore lo
  have mx' : 0 < mass x := by rw [hx.2]; norm_num
  have rat := eq_scale_of_normed_eq mx' (pm y hy) (extreme_normalized_chord
    (fibre_scale hC) (inside y hy.1) (inside z hz.1) mx' (pm y hy) (pm z hz)
    (mul_pos ha mx) (mul_pos hb mx) full (by rwa [normed_of_mass_one hx.2])).1
  apply eq_of_const_ratio hy.2 ms.2 (t := (mass (ext y)/mass x) * mass (core x))
  intro i
  have hri : y i = mass (ext y) / mass x * core x i := rat (.inl i)
  change y i = _ * (core x i / mass (core x))
  rw [hri]; field_simp [mx.ne']

/-- Exact trace-normalized classification of the endpoint fibre. -/
theorem fibre_extreme_iff {C : Set (I → ℝ)} {lo hi : I}
    (hC : PosScale C) (hn : ∀ u ∈ C, ∀ i, 0 ≤ u i) (horder : ∀ u ∈ C, u lo ≤ u hi)
    {x : I ⊕ J → ℝ} (hx : x ∈ slice (fibreCone C lo hi)) :
    x ∈ (slice (fibreCone C lo hi)).extremePoints ℝ ↔
      normed (core x) ∈ (slice C).extremePoints ℝ ∧ Endpoint lo hi x :=
  ⟨fun h => ⟨fibre_extreme_core hC hn horder h, fibre_extreme_endpoints hC hn h⟩,
   fun ⟨hc,hE⟩ => fibre_extreme_of_core_extreme hC hn hx hc hE⟩

#print axioms fibre_extreme_iff
end
end AKW
