module
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
@[expose] public section
namespace FractionalForest

abbrev RPoint := ℝ × ℝ

def rOrient (a b c : RPoint) : ℝ :=
  (b.1-a.1)*(c.2-a.2) - (b.2-a.2)*(c.1-a.1)

def OnSegment (a b z : RPoint) : Prop :=
  ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ z.1 = (1-t)*a.1+t*b.1 ∧
    z.2 = (1-t)*a.2+t*b.2

/-- An ordinary plane straight-segment embedding. Distinct edges only meet at
    shared endpoints, and no vertex lies in the interior of a different edge. -/
def StraightLinePlanar {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ p : V → RPoint, Function.Injective p ∧
    (∀ a b c, G.Adj a b → OnSegment (p a) (p b) (p c) → c = a ∨ c = b) ∧
    (∀ a b c d, G.Adj a b → G.Adj c d →
      (a = c ∧ b = d) ∨ (a = d ∧ b = c) ∨
      ∀ z, OnSegment (p a) (p b) z → OnSegment (p c) (p d) z →
        ∃ v, (v = a ∨ v = b) ∧ (v = c ∨ v = d) ∧ z = p v)

theorem orient_self_left (a b : RPoint) : rOrient a b a = 0 := by
  simp [rOrient]

theorem orient_self_right (a b : RPoint) : rOrient a b b = 0 := by
  unfold rOrient
  ring

theorem orient_affine (a b c d z : RPoint) (t : ℝ)
    (hx : z.1 = (1-t)*c.1+t*d.1) (hy : z.2 = (1-t)*c.2+t*d.2) :
    rOrient a b z = (1-t)*rOrient a b c+t*rOrient a b d := by
  unfold rOrient
  rw [hx,hy]
  ring

theorem orient_segment_zero {a b z : RPoint} (h : OnSegment a b z) :
    rOrient a b z = 0 := by
  obtain ⟨t,_,_,hx,hy⟩ := h
  rw [orient_affine a b a b z t hx hy, orient_self_left, orient_self_right]
  ring

theorem convex_same_sign_nonzero {x y t : ℝ} (h : 0 < x*y)
    (ht : 0 ≤ t) (ht' : t ≤ 1) : (1-t)*x+t*y ≠ 0 := by
  rcases (mul_pos_iff.mp h) with ⟨hx,hy⟩ | ⟨hx,hy⟩
  · have hx' : min x y ≤ x := min_le_left _ _
    have hy' : min x y ≤ y := min_le_right _ _
    have hmin : 0 < min x y := lt_min hx hy
    have h1 := mul_le_mul_of_nonneg_left hx' (sub_nonneg.mpr ht')
    have h2 := mul_le_mul_of_nonneg_left hy' ht
    intro hz
    nlinarith
  · have hx' : x ≤ max x y := le_max_left _ _
    have hy' : y ≤ max x y := le_max_right _ _
    have hmax : max x y < 0 := max_lt hx hy
    have h1 := mul_le_mul_of_nonneg_left hx' (sub_nonneg.mpr ht')
    have h2 := mul_le_mul_of_nonneg_left hy' ht
    intro hz
    nlinarith

theorem segments_separated {a b c d z : RPoint}
    (h : 0 < rOrient a b c*rOrient a b d)
    (hab : OnSegment a b z) (hcd : OnSegment c d z) : False := by
  obtain ⟨t,ht,ht',hx,hy⟩ := hcd
  have hz := orient_segment_zero hab
  rw [orient_affine a b c d z t hx hy] at hz
  exact convex_same_sign_nonzero h ht ht' hz

theorem segment_endpoint_left {a b c d z : RPoint}
    (hc : rOrient a b c = 0) (hd : rOrient a b d ≠ 0)
    (hz : rOrient a b z = 0) (hcd : OnSegment c d z) : z = c := by
  obtain ⟨t,_,_,hx,hy⟩ := hcd
  rw [orient_affine a b c d z t hx hy, hc, mul_zero, zero_add] at hz
  have ht : t = 0 := (mul_eq_zero.mp hz).resolve_right hd
  apply Prod.ext <;> simp [hx, hy, ht]

theorem segment_endpoint_right {a b c d z : RPoint}
    (hc : rOrient a b c ≠ 0) (hd : rOrient a b d = 0)
    (hz : rOrient a b z = 0) (hcd : OnSegment c d z) : z = d := by
  obtain ⟨t,_,_,hx,hy⟩ := hcd
  rw [orient_affine a b c d z t hx hy, hd, mul_zero, add_zero] at hz
  have ht0 : 1-t=0 := (mul_eq_zero.mp hz).resolve_right hc
  have ht : t=1 := by linarith
  apply Prod.ext <;> simp [hx, hy, ht]

theorem planar_of_orient {V : Type*} (G : SimpleGraph V) (p : V → RPoint)
    (hinj : Function.Injective p)
    (hvert : ∀ a b c, G.Adj a b → c≠a → c≠b → rOrient (p a) (p b) (p c) ≠ 0)
    (hedge : ∀ a b c d, G.Adj a b → G.Adj c d →
      c≠a → c≠b → d≠a → d≠b →
      0 < rOrient (p a) (p b) (p c)*rOrient (p a) (p b) (p d) ∨
      0 < rOrient (p c) (p d) (p a)*rOrient (p c) (p d) (p b)) :
    StraightLinePlanar G := by
  refine ⟨p,hinj,?_,?_⟩
  · intro a b c hab hc
    by_contra hn
    push Not at hn
    exact hvert a b c hab hn.1 hn.2 (orient_segment_zero hc)
  · intro a b c d hab hcd
    by_cases hc : c=a ∨ c=b
    · by_cases hd : d=a ∨ d=b
      · rcases hc with rfl | rfl <;> rcases hd with rfl | rfl
        · exact False.elim (hcd.ne rfl)
        · exact Or.inl ⟨rfl,rfl⟩
        · exact Or.inr (Or.inl ⟨rfl,rfl⟩)
        · exact False.elim (hcd.ne rfl)
      · right; right
        intro z hz1 hz2
        have h0 : rOrient (p a) (p b) (p c)=0 := by
          rcases hc with rfl | rfl
          · exact orient_self_left _ _
          · exact orient_self_right _ _
        exact ⟨c,hc,Or.inl rfl,segment_endpoint_left h0
          (hvert a b d hab (fun q=>hd (Or.inl q)) (fun q=>hd (Or.inr q)))
          (orient_segment_zero hz1) hz2⟩
    · by_cases hd : d=a ∨ d=b
      · right; right
        intro z hz1 hz2
        have h0 : rOrient (p a) (p b) (p d)=0 := by
          rcases hd with rfl | rfl
          · exact orient_self_left _ _
          · exact orient_self_right _ _
        exact ⟨d,hd,Or.inr rfl,segment_endpoint_right
          (hvert a b c hab (fun q=>hc (Or.inl q)) (fun q=>hc (Or.inr q))) h0
          (orient_segment_zero hz1) hz2⟩
      · right; right
        intro z hz1 hz2
        rcases hedge a b c d hab hcd (fun q=>hc (Or.inl q))
          (fun q=>hc (Or.inr q)) (fun q=>hd (Or.inl q)) (fun q=>hd (Or.inr q)) with h|h
        · exact False.elim (segments_separated h hz1 hz2)
        · exact False.elim (segments_separated h hz2 hz1)

end FractionalForest
