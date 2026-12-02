module

public import Mathlib.Order.Lattice.Nat
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace DoubleStarBounds
noncomputable section
open Classical

/-- Integer ceiling of n/h for h>0. -/
def ceil (n h : ℕ) : ℕ := (n+h-1)/h

/-- Each rounded Kneser lower-bound candidate in Theorem 6.4. -/
def lowerCandidate (a b h : ℕ) : ℕ :=
  h*(2*ceil (a+b) h-1+ceil a h+ceil b h)

/-- The elementary construction bound of Theorem 6.1. -/
def constructionBound (a b : ℕ) : ℕ :=
  min (3*(a+b)-Nat.gcd a b) (5*max a b)

def LowerValues (a b : ℕ) (n : ℕ) : Prop :=
  ∃ h, 1≤h ∧ h≤a+b-1 ∧ lowerCandidate a b h=n

def UpperValues (a b : ℕ) (n : ℕ) : Prop :=
  ∃ A B, a≤A ∧ b≤B ∧ constructionBound A B=n

theorem lower_nonempty {a b : ℕ} (ha:0<a) (hb:0<b) :
    ∃ n, LowerValues a b n := ⟨lowerCandidate a b 1,1,le_rfl,by omega,rfl⟩

theorem upper_nonempty (a b : ℕ) : ∃ n, UpperValues a b n :=
  ⟨constructionBound a b,a,b,le_rfl,le_rfl,rfl⟩

/-- The minimum in Theorem 6.4, with a harmless default off its positive domain. -/
def Lstar (a b : ℕ) : ℕ :=
  sInf {n : ℕ | LowerValues a b n}

/-- The monotone upper envelope in Theorem 6.8. -/
def U (a b : ℕ) : ℕ := sInf {n : ℕ | UpperValues a b n}

theorem Lstar_attains {a b : ℕ} (ha:0<a) (hb:0<b) : LowerValues a b (Lstar a b) := by
  exact Nat.sInf_mem (s:={n : ℕ | LowerValues a b n}) (lower_nonempty ha hb)

theorem Lstar_le {a b h : ℕ} (_ha:0<a) (_hb:0<b) (hh:1≤h) (hk:h≤a+b-1) :
    Lstar a b≤lowerCandidate a b h := by
  exact Nat.sInf_le (s:={n : ℕ | LowerValues a b n}) ⟨h,hh,hk,rfl⟩

theorem U_attains (a b:ℕ) : UpperValues a b (U a b) := Nat.sInf_mem (s:={n : ℕ | UpperValues a b n}) (upper_nonempty a b)

theorem U_le {a b A B:ℕ} (ha:a≤A) (hb:b≤B) : U a b≤constructionBound A B :=
  Nat.sInf_le (s:={n : ℕ | UpperValues a b n}) ⟨A,B,ha,hb,rfl⟩

theorem ceil_le_iff {n h m:ℕ} (hh:0<h) : ceil n h≤m ↔ n≤h*m := by
  unfold ceil
  rw [Nat.div_le_iff_le_mul_add_pred hh]
  omega

theorem ceil_roundup (n h:ℕ) (hh:0<h) : n≤h*ceil n h :=
  (ceil_le_iff hh).mp le_rfl

theorem ceil_pos {n h:ℕ} (hn:0<n) (hh:0<h) : 0<ceil n h := by
  by_contra! h
  have H := (ceil_le_iff hh).mp h
  simp at H
  omega

theorem ceil_rounddown (n h:ℕ) (hn:0<n) (hh:0<h) : h*(ceil n h-1)<n := by
  by_contra! h
  have H := (ceil_le_iff hh).mpr h
  have hp := ceil_pos hn hh
  omega

theorem ceil_mono {n m h:ℕ} (h₁:n≤m) (hh:0<h) : ceil n h≤ceil m h :=
  (ceil_le_iff hh).mpr (le_trans h₁ (ceil_roundup m h hh))

theorem ceil_exact (h n:ℕ) (hh:0<h) : ceil (h*n) h=n := by
  apply le_antisymm
  · exact (ceil_le_iff hh).mpr le_rfl
  · exact (Nat.mul_le_mul_left_iff hh).mp (ceil_roundup (h*n) h hh)

theorem ceil_sum_cases {a b h:ℕ} (ha:0<a) (hb:0<b) (hh:0<h) :
    ceil (a+b) h=ceil a h+ceil b h ∨ ceil (a+b) h+1=ceil a h+ceil b h := by
  let x := ceil a h
  let y := ceil b h
  let z := ceil (a+b) h
  have hx := ceil_roundup a h hh
  have hy := ceil_roundup b h hh
  have hz := ceil_roundup (a+b) h hh
  have hx' := ceil_rounddown a h ha hh
  have hy' := ceil_rounddown b h hb hh
  have hxpos := ceil_pos ha hh
  have hypos := ceil_pos hb hh
  have hzu : z≤x+y := by
    apply (ceil_le_iff hh).mpr
    rw [Nat.mul_add]
    exact Nat.add_le_add hx hy
  have hzl : x+y≤z+1 := by
    by_contra! hbad
    have heq : x+y-2=(x-1)+(y-1) := by
      change 0<x at hxpos
      change 0<y at hypos
      omega
    have hlt : h*(x+y-2)<a+b := by
      rw [heq,Nat.mul_add]
      exact Nat.add_lt_add hx' hy'
    have hle : h*z≤h*(x+y-2) := Nat.mul_le_mul_left h (by omega)
    exact (not_lt_of_ge (le_trans hz hle)) hlt
  change z=x+y ∨ z+1=x+y
  omega

theorem lowerCandidate_mono {a b A B h:ℕ} (ha:a≤A) (hb:b≤B) (hh:0<h) :
    lowerCandidate a b h≤lowerCandidate A B h := by
  unfold lowerCandidate
  apply Nat.mul_le_mul_left
  have h₁ := ceil_mono ha hh
  have h₂ := ceil_mono hb hh
  have h₃ := ceil_mono (Nat.add_le_add ha hb) hh
  omega

theorem lowerCandidate_one (a b:ℕ) : lowerCandidate a b 1=3*(a+b)-1 := by
  simp [lowerCandidate,ceil]
  omega

theorem U_le_candidate {a b h:ℕ} (ha:0<a) (hb:0<b) (hh:0<h) :
    U a b≤lowerCandidate a b h := by
  let x := ceil a h
  let y := ceil b h
  let z := ceil (a+b) h
  have hzpos : 0<z := ceil_pos (by omega) hh
  have hcases := ceil_sum_cases ha hb hh
  change z=x+y ∨ z+1=x+y at hcases
  rcases hcases with he|he
  · let A := h*x
    let B := h*y
    have hA : a≤A := ceil_roundup a h hh
    have hB : b≤B := ceil_roundup b h hh
    have hdvd : h ∣ Nat.gcd A B :=
      Nat.dvd_gcd ⟨x,rfl⟩ ⟨y,rfl⟩
    have hgpos : 0<Nat.gcd A B := Nat.gcd_pos_of_pos_left B (by omega)
    have hg : h≤Nat.gcd A B := Nat.le_of_dvd hgpos hdvd
    calc
      U a b≤constructionBound A B := U_le hA hB
      _ ≤ 3*(A+B)-Nat.gcd A B := min_le_left _ _
      _ ≤ 3*(A+B)-h := by omega
      _ = lowerCandidate a b h := by
        change 3*(h*x+h*y)-h=h*(2*z-1+x+y)
        have H : 2*z-1+x+y=3*(x+y)-1 := by omega
        rw [H,Nat.mul_sub_left_distrib,Nat.mul_one]
        congr 1
        ring
  · calc
      U a b≤constructionBound a b := U_le le_rfl le_rfl
      _ ≤ 3*(a+b)-Nat.gcd a b := min_le_left _ _
      _ ≤ 3*(a+b) := Nat.sub_le _ _
      _ ≤ lowerCandidate a b h := by
        change 3*(a+b)≤h*(2*z-1+x+y)
        have H : 2*z-1+x+y=3*z := by omega
        rw [H,show h*(3*z)=3*(h*z) by ring]
        exact Nat.mul_le_mul_left _ (ceil_roundup (a+b) h hh)


theorem Lstar_base {a b:ℕ} (ha:0<a) (hb:0<b) : Lstar a b≤3*(a+b)-1 := by
  rw [← lowerCandidate_one]
  exact Lstar_le ha hb le_rfl (by omega)

theorem lowerCandidate_exact {h x y:ℕ} (hh:0<h) (hxy:0<x+y) :
    lowerCandidate (h*x) (h*y) h=3*(h*x+h*y)-h := by
  unfold lowerCandidate
  rw [← Nat.mul_add h x y,ceil_exact h (x+y) hh,ceil_exact h x hh,ceil_exact h y hh]
  have H : 2*(x+y)-1+x+y=3*(x+y)-1 := by omega
  rw [H,Nat.mul_sub_left_distrib,Nat.mul_one]
  congr 1
  ring

theorem Lstar_le_gcd_branch {a b A B:ℕ} (ha:0<a) (hb:0<b) (hA:a≤A) (hB:b≤B) :
    Lstar a b≤3*(A+B)-Nat.gcd A B := by
  let h := Nat.gcd A B
  have hh : 0<h := Nat.gcd_pos_of_pos_left B (by omega)
  have hdivA : h∣A := Nat.gcd_dvd_left A B
  have hdivB : h∣B := Nat.gcd_dvd_right A B
  change Lstar a b≤3*(A+B)-h
  by_cases hk : h≤a+b-1
  · obtain ⟨x,hAx⟩ := hdivA
    obtain ⟨y,hBy⟩ := hdivB
    have hxy : 0<x+y := by
      by_contra! hzero
      have hx : x=0 := by omega
      rw [hx,mul_zero] at hAx
      omega
    calc
      Lstar a b≤lowerCandidate a b h := Lstar_le ha hb (by omega) hk
      _ ≤ lowerCandidate A B h := lowerCandidate_mono hA hB hh
      _ = 3*(A+B)-h := by rw [hAx,hBy,lowerCandidate_exact hh hxy]
  · have hAg : h≤A := Nat.le_of_dvd (by omega) hdivA
    have hBg : h≤B := Nat.le_of_dvd (by omega) hdivB
    exact le_trans (Lstar_base ha hb) (by omega)

theorem Lstar_le_max_branch {a b A B:ℕ} (ha:0<a) (hb:0<b) (hA:a≤A) (hB:b≤B) :
    Lstar a b≤5*max A B := by
  let h := max A B
  have hAh : a≤h := le_trans hA (le_max_left _ _)
  have hBh : b≤h := le_trans hB (le_max_right _ _)
  have hh : 0<h := by omega
  change Lstar a b≤5*h
  by_cases hk : h≤a+b-1
  · have hx : ceil a h=1 := by
      have hl := ceil_pos ha hh
      have hu : ceil a h≤1 := (ceil_le_iff hh).mpr (by simpa using hAh)
      omega
    have hy : ceil b h=1 := by
      have hl := ceil_pos hb hh
      have hu : ceil b h≤1 := (ceil_le_iff hh).mpr (by simpa using hBh)
      omega
    have hz : ceil (a+b) h=2 := by
      have hu : ceil (a+b) h≤2 := (ceil_le_iff hh).mpr (by omega)
      have hl : ¬ceil (a+b) h≤1 := by
        intro H
        have hle := (ceil_le_iff hh).mp H
        omega
      omega
    calc
      Lstar a b≤lowerCandidate a b h := Lstar_le ha hb (by omega) hk
      _ = 5*h := by unfold lowerCandidate; rw [hx,hy,hz]; norm_num; ring
  · exact le_trans (Lstar_base ha hb) (by omega)

theorem Lstar_le_construction {a b A B:ℕ} (ha:0<a) (hb:0<b) (hA:a≤A) (hB:b≤B) :
    Lstar a b≤constructionBound A B :=
  le_min (Lstar_le_gcd_branch ha hb hA hB) (Lstar_le_max_branch ha hb hA hB)

/-- Full answer to Fokam Souop–Bitjoka, arXiv:2611.38607v1, Problem 1. -/
theorem rounded_bounds_equal (a b:ℕ) (ha:0<a) (hb:0<b) :
    Lstar a b=U a b := by
  apply le_antisymm
  · obtain ⟨A,B,hA,hB,hU⟩ := U_attains a b
    rw [← hU]
    exact Lstar_le_construction ha hb hA hB
  · obtain ⟨h,hh,hk,hL⟩ := Lstar_attains ha hb
    rw [← hL]
    exact U_le_candidate ha hb (by omega)

end
end DoubleStarBounds
#print axioms DoubleStarBounds.rounded_bounds_equal
