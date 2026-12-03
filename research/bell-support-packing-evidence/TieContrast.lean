module
public import PairTangent

@[expose] public section
namespace GillBell
open scoped BigOperators
noncomputable section
variable {A B OA OB : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

/-- If an actual binary tangent form is nonnegative in every direction and
one of its local diagonal costs vanishes, all cross coefficients incident
to that setting vanish (test a single cross direction). -/
theorem tangent_zero_row (r:A→ℝ) (s:B→ℝ) (C:A→B→ℝ) (x:A)
    (hno:∀ u v,0≤tangentQ r s C 1 u v)
    (hx:(∑ j,C x j)=0) : ∀ y,C x y=0 := by
  intro y
  by_contra hn
  let d := ∑ i,C i y
  let t := (d+1)/(2*C x y)
  have h := hno (singleParam x t) (singleParam y 1)
  have ha : (∑ i,(stateZ 1*r i+∑ j,C i j)*(singleParam x t i)^2) = 0 := by
    norm_num [stateZ,singleParam]
    simp [hx]
  have hb : (∑ j,(stateZ 1*s j+∑ i,C i j)*(singleParam y 1 j)^2) = d := by
    norm_num [stateZ,singleParam]
    simp [d]
  have hc : (∑ i,∑ j,C i j*singleParam x t i*singleParam y 1 j) = C x y*t := by
    have ht (i:A) (j:B) : C i j*singleParam x t i*singleParam y 1 j =
        if i=x then if j=y then C x y*t else 0 else 0 := by
      by_cases hi:i=x <;> by_cases hj:j=y <;> simp [singleParam,hi,hj]
    simp [ht]
  unfold tangentQ at h
  rw [ha,hb,hc] at h
  norm_num [stateX] at h
  have hbad : d-2*(C x y*t) = -1 := by
    dsimp [t]; field_simp [hn]; ring
  linarith

/-- Two distinct full tight strategies with the same tie between two output
labels at one setting cannot have a nonzero mixed payoff contrast at any
opposite setting, if the original inequality has no actual quantum violation. -/
theorem no_advantage_tied_contrast (W:A→B→OA→OB→ℝ) (L:ℝ)
    (a₀ a₁:A→OA) (b₀ b₁:B→OB)
    (h0:payoff W a₀ b₀=L) (h1:payoff W a₁ b₁=L)
    (hno:∀ a₂ a₃ b₂ b₃ ε u v,0<ε → restrictedBornScore W a₂ a₃ b₂ b₃ ε u v≤L)
    (x:A)
    (ht0:(∑ j,W x j (a₀ x) (b₀ j))=(∑ j,W x j (a₁ x) (b₀ j)))
    (ht1:(∑ j,W x j (a₀ x) (b₁ j))=(∑ j,W x j (a₁ x) (b₁ j))) :
    ∀ y,W x y (a₀ x) (b₀ y)-W x y (a₀ x) (b₁ y)-
      W x y (a₁ x) (b₀ y)+W x y (a₁ x) (b₁ y)=0 := by
  let T:=restricted W a₀ a₁ b₀ b₁
  have hq : ∀ u v,0≤tangentQ (rA T) (rB T) (rCross T) 1 u v :=
    no_advantage_pair_tangent W L a₀ a₁ b₀ b₁ h0 h1 hno 1 (by norm_num)
  have hsum : (∑ j,rCross T x j)=0 := by
    have hs0 : (∑ j,T x j 0 0)=(∑ j,T x j 1 0) := by simpa [T,restricted,pick] using ht0
    have hs1 : (∑ j,T x j 0 1)=(∑ j,T x j 1 1) := by simpa [T,restricted,pick] using ht1
    unfold rCross fCross
    simp_rw [div_eq_mul_inv,←Finset.sum_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib]
    linarith
  intro y
  have hy:=tangent_zero_row (rA T) (rB T) (rCross T) x hq hsum y
  unfold rCross fCross at hy
  simp [T,restricted,pick] at hy
  linarith

#print axioms no_advantage_tied_contrast
end
end GillBell
