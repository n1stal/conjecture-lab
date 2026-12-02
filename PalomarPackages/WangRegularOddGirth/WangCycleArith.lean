module
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section
noncomputable section
open Set Finset
namespace WangRegular

theorem cycle_walk_displacement {n:ℕ} [NeZero n] (hn:3≤n) {u v:Fin n}
    (p:(SimpleGraph.cycleGraph n).Walk u v) :
    ∃ z:ℤ, -(p.length:ℤ)≤z ∧ z≤(p.length:ℤ) ∧ z%2=(p.length:ℤ)%2 ∧
      (z:ZMod n)=(ZMod.finEquiv n v)-(ZMod.finEquiv n u) := by
  induction p with
  | nil => exact ⟨0,by simp⟩
  | @cons u w v h p ih =>
    obtain ⟨z,hlo,hhi,hmod,hz⟩:=ih
    obtain ⟨k,rfl⟩ : ∃ k, n=k+3 := ⟨n-3,by omega⟩
    change (SimpleGraph.cycleGraph (k+1+2)).Adj u w at h
    rcases SimpleGraph.cycleGraph_adj.mp h with h'|h'
    · refine ⟨z-1,by simp only [SimpleGraph.Walk.length_cons,Nat.cast_succ]; omega,
        by simp only [SimpleGraph.Walk.length_cons,Nat.cast_succ]; omega,?_ ,?_⟩
      · simp only [SimpleGraph.Walk.length_cons,Nat.cast_succ]; omega
      · have he := congrArg (ZMod.finEquiv (k+3)) h'
        rw [map_sub,map_one] at he
        rw [Int.cast_sub,Int.cast_one,hz]
        linear_combination he
    · refine ⟨z+1,by simp only [SimpleGraph.Walk.length_cons,Nat.cast_succ]; omega,
        by simp only [SimpleGraph.Walk.length_cons,Nat.cast_succ]; omega,?_ ,?_⟩
      · simp only [SimpleGraph.Walk.length_cons,Nat.cast_succ]; omega
      · have he := congrArg (ZMod.finEquiv (k+3)) h'
        rw [map_sub,map_one] at he
        rw [Int.cast_add,Int.cast_one,hz]
        linear_combination -he

theorem cycle_no_short_odd_walk {n:ℕ} (hn:3≤n) {u:Fin n}
    (p:(SimpleGraph.cycleGraph n).Walk u u) (hp:Odd p.length) :
    n≤p.length := by
  let : NeZero n := ⟨by omega⟩
  obtain ⟨z,hlo,hhi,hmod,hz⟩:=cycle_walk_displacement hn p
  rw [sub_self,ZMod.intCast_zmod_eq_zero_iff_dvd] at hz
  obtain ⟨c,hc⟩:=hz
  by_contra! hshort
  have hzc : z≠0 := by
    rcases hp with ⟨k,hk⟩
    omega
  have hc0 : c≠0 := by intro h; simp [h] at hc; exact hzc hc
  have hc' : 1≤c ∨ c≤-1 := by omega
  rcases hc' with h|h <;> nlinarith [show (0:ℤ)<n by omega]

theorem odd_grid_cos_lower (m j:ℕ) (hj:j<2*m+1) :
    -Real.cos (Real.pi / (2*m+1:ℕ)) ≤ Real.cos (2*Real.pi*j/(2*m+1:ℕ)) := by
  have hn : (0:ℝ)<((2*m+1:ℕ):ℝ) := by positivity
  have hpi:=Real.pi_pos
  have hb : Real.pi-Real.pi/(2*m+1:ℕ) ≤ Real.pi :=
    sub_le_self _ (by positivity)
  have he' : (Real.pi-Real.pi/(2*m+1:ℕ))*((2*m+1:ℕ):ℝ)=
          Real.pi*((2*m+1:ℕ):ℝ)-Real.pi := by field_simp
  rw [←Real.cos_pi_sub]
  by_cases h:j≤m
  · apply Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) hb
    have he : (2*Real.pi*j/(2*m+1:ℕ))*((2*m+1:ℕ):ℝ)=2*Real.pi*j := by
      field_simp
    apply le_of_mul_le_mul_right _ hn
    rw [he,he']
    have hh : (2:ℝ)*j≤((2*m+1:ℕ):ℝ)-1 := by
      push_cast
      have hj' : (j:ℝ)≤m := by exact_mod_cast h
      linarith
    have hx:=mul_le_mul_of_nonneg_right hh hpi.le
    nlinarith
  · rw [←Real.cos_two_pi_sub (2*Real.pi*j/(2*m+1:ℕ))]
    have hpos : 0≤2*Real.pi-2*Real.pi*j/(2*m+1:ℕ) := by
      apply sub_nonneg.mpr
      apply (div_le_iff₀ hn).2
      have hh : (j:ℝ)≤((2*m+1:ℕ):ℝ) := by exact_mod_cast hj.le
      have hx:=mul_le_mul_of_nonneg_left hh (show 0≤2*Real.pi by positivity)
      nlinarith
    apply Real.cos_le_cos_of_nonneg_of_le_pi hpos hb
    have hh : ((2*m+1:ℕ):ℝ)+1≤2*(j:ℝ) := by
      push_cast
      have hj' : (m:ℝ)+1≤j := by exact_mod_cast (show m+1≤j by omega)
      linarith
    have he : (2*Real.pi-2*Real.pi*j/(2*m+1:ℕ))*
          ((2*m+1:ℕ):ℝ)=2*Real.pi*((2*m+1:ℕ):ℝ)-2*Real.pi*j := by field_simp
    apply le_of_mul_le_mul_right _ hn
    rw [he,he']
    have hx:=mul_le_mul_of_nonneg_right hh hpi.le
    nlinarith

#print axioms cycle_no_short_odd_walk
#print axioms odd_grid_cos_lower

end WangRegular
