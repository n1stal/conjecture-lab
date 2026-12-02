module
public import SZSplineBase
@[expose] public section
namespace SZ
open Set
open scoped BigOperators Topology

def DensityShape (n : ℕ) : Prop :=
  (∀ x:ℝ, density n ((n:ℝ)-x) = density n x) ∧
  StrictMonoOn (density n) (Icc 0 ((n:ℝ)/2))

theorem density_two_formula (x : ℝ) :
    density 2 x = max 0 (1-abs (x-1)) := by
  have he : density 2 x = max x 0 - 2*max (x-1) 0 + max (x-2) 0 := by
    unfold density binSum tp
    norm_num [Finset.sum_range_succ,Nat.choose_succ_succ]
    ring
  rw [he]
  by_cases h0 : x≤0
  · rw [max_eq_right h0,max_eq_right (by linarith : x-1≤0),max_eq_right (by linarith : x-2≤0),
      abs_of_nonpos (by linarith : x-1≤0),max_eq_left (by linarith)]
    ring
  · by_cases h1 : x≤1
    · rw [max_eq_left (by linarith : 0≤x),max_eq_right (by linarith : x-1≤0),max_eq_right (by linarith : x-2≤0),
        abs_of_nonpos (by linarith : x-1≤0),max_eq_right (by linarith)]
      ring
    · by_cases h2 : x≤2
      · rw [max_eq_left (by linarith : 0≤x),max_eq_left (by linarith : 0≤x-1),max_eq_right (by linarith : x-2≤0),
          abs_of_nonneg (by linarith : 0≤x-1),max_eq_right (by linarith)]
        ring
      · rw [max_eq_left (by linarith : 0≤x),max_eq_left (by linarith : 0≤x-1),max_eq_left (by linarith : 0≤x-2),
          abs_of_nonneg (by linarith : 0≤x-1),max_eq_left (by linarith)]
        ring

theorem density_two_shape : DensityShape 2 := by
  constructor
  · intro x
    rw [density_two_formula,density_two_formula]
    have he : (2:ℝ)-x-1= -(x-1) := by ring
    norm_num
    rw [he,abs_neg]
  · intro x hx y hy hxy
    have hfx (t:ℝ) (ht : t∈Icc 0 ((2:ℝ)/2)) : density 2 t=t := by
      rw [density_two_formula, abs_of_nonpos (by have := ht.2; linarith : t-1≤0),
        max_eq_right (by have := ht.1; linarith)]
      ring
    rw [hfx x (by simpa using hx),hfx y (by simpa using hy)]
    exact hxy

theorem density_shape_pos {n : ℕ} (hn : 2≤n) (h : DensityShape n)
    {x : ℝ} (hx : 0<x) (hxc : x≤(n:ℝ)/2) :
    0<density n x := by
  have hh := h.2 (show (0:ℝ)∈Icc 0 ((n:ℝ)/2) from ⟨le_refl _,by positivity⟩)
    (show x∈Icc 0 ((n:ℝ)/2) from ⟨hx.le,hxc⟩) hx
  rwa [density_zero hn (le_refl _)] at hh

theorem density_diff_pos {n : ℕ} (hn : 2≤n) (h : DensityShape n)
    {x : ℝ} (hx : 0<x) (hxc : x<((n:ℝ)+1)/2) :
    0 < density n x-density n (x-1) := by
  by_cases h1 : x≤(n:ℝ)/2
  · by_cases h0 : x-1≤0
    · rw [density_zero hn h0,sub_zero]
      exact density_shape_pos hn h hx h1
    · have hh := h.2 (show x-1∈Icc 0 ((n:ℝ)/2) from ⟨by linarith,by linarith⟩)
        (show x∈Icc 0 ((n:ℝ)/2) from ⟨hx.le,h1⟩) (by linarith)
      linarith
  · have hnr : (2:ℝ)≤n := by exact_mod_cast hn
    have hx1 : 0≤x-1 := by linarith
    have href : (n:ℝ)-x≤(n:ℝ)/2 := by linarith
    have href0 : 0≤(n:ℝ)-x := by linarith
    have hlt : x-1<(n:ℝ)-x := by linarith
    have hh := h.2 (show x-1∈Icc 0 ((n:ℝ)/2) from ⟨hx1,by linarith⟩)
      (show (n:ℝ)-x∈Icc 0 ((n:ℝ)/2) from ⟨href0,href⟩) hlt
    rw [h.1 x] at hh
    linarith

theorem density_shape_succ {n : ℕ} (hn : 2≤n) (h : DensityShape n) :
    DensityShape (n+1) := by
  have ht : n+1-1=n := by omega
  have hcast : ((n+1:ℕ):ℝ)=(n:ℝ)+1 := by push_cast; ring
  have hanti (x : ℝ) :
      density n (((n:ℝ)+1)-x)-density n (((n:ℝ)+1)-x-1) =
        -(density n x-density n (x-1)) := by
    have ha : (n:ℝ)+1-x=(n:ℝ)-(x-1) := by ring
    have hb : (n:ℝ)+1-x-1=(n:ℝ)-x := by ring
    rw [hb,ha,h.1,h.1]
    ring
  have hdiff (x : ℝ) :
      HasDerivAt (fun y => density (n+1) y-density (n+1) (((n+1:ℕ):ℝ)-y)) 0 x := by
    have h1 := density_deriv (by omega : 3≤n+1) x
    have h2 := density_deriv (by omega : 3≤n+1) (((n+1:ℕ):ℝ)-x)
    have hlin := (hasDerivAt_id x).const_sub (((n+1:ℕ):ℝ))
    have h3 := HasDerivAt.comp x h2 hlin
    have hh := h1.sub h3
    have he : ((((n+1)-1:ℕ):ℝ)*(density (n+1-1) x-density (n+1-1) (x-1))) -
        ((((n+1)-1:ℕ):ℝ)*(density (n+1-1) (((n+1:ℕ):ℝ)-x)-density (n+1-1) (((n+1:ℕ):ℝ)-x-1)))*(0-1)=0 := by
      rw [ht,hcast,hanti]
      ring
    convert hh using 1
    · rfl
    · simp [ht,hcast,hanti]
      ring
  constructor
  · intro x
    have hconst := is_const_of_deriv_eq_zero
      (fun y=>(hdiff y).differentiableAt) (fun y=>(hdiff y).deriv)
      x (((n+1:ℕ):ℝ)/2)
    have hc : ((n+1:ℕ):ℝ)-((n+1:ℕ):ℝ)/2=((n+1:ℕ):ℝ)/2 := by ring
    rw [hc,sub_self] at hconst
    linarith
  · apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (density_cont (n+1)).continuousOn
    intro x hx
    rw [interior_Icc] at hx
    rw [(density_deriv (by omega : 3≤n+1) x).deriv,ht]
    apply mul_pos (by positivity)
    apply density_diff_pos hn h hx.1
    rw [←hcast]
    exact hx.2

theorem density_shape (n : ℕ) (hn : 2≤n) : DensityShape n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases he : n=2
    · simpa [he] using density_two_shape
    · have hh : n-1+1=n := by omega
      have hprev : DensityShape (n-1) := ih (n-1) (by omega) (by omega)
      rw [←hh]
      exact density_shape_succ (by omega) hprev

end SZ
