module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

namespace CazenaveRank
open Finset SimpleGraph
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

noncomputable def root (v : V) : ℝ := Real.sqrt (G.degree v : ℝ)
noncomputable def weight (v u : V) : ℝ := 1/(root G v * root G u)
noncomputable def row (v : V) : ℝ := ∑ u ∈ G.neighborFinset v, weight G v u
noncomputable def randic : ℝ := (∑ v, row G v) / 2

set_option linter.unusedSectionVars false
variable {D : ℕ}

lemma root_pos (hpos : ∀ v : V, 0 < G.degree v) (v : V) : 0 < root G v := by
  unfold root
  exact Real.sqrt_pos.2 (by exact_mod_cast hpos v)
lemma root_sq (v : V) : root G v ^ 2 = (G.degree v : ℝ) := by
  unfold root
  exact Real.sq_sqrt (by positivity)
lemma root_ge_one (hpos : ∀ v : V, 0 < G.degree v) (v : V) : 1 ≤ root G v := by
  unfold root
  rw [← Real.sqrt_one]
  exact Real.sqrt_le_sqrt (by exact_mod_cast (hpos v))
lemma root_le (hdeg : ∀ v : V, G.degree v ≤ D) (v : V) : root G v ≤ Real.sqrt (D : ℝ) := by
  unfold root
  exact Real.sqrt_le_sqrt (by exact_mod_cast hdeg v)

/-- Bound every incident edge weight using an upper bound on every degree. -/
lemma weight_lower (hpos : ∀ v : V, 0 < G.degree v) (hdeg : ∀ v : V, G.degree v ≤ D) (v u : V) : 1/(root G v * Real.sqrt (D : ℝ)) ≤ weight G v u := by
  unfold weight
  have h₁ : 0 < root G v * root G u := mul_pos (root_pos G hpos v) (root_pos G hpos u)
  have hl := mul_le_mul_of_nonneg_left (root_le G hdeg u) (root_pos G hpos v).le
  exact one_div_le_one_div_of_le h₁ hl

/-- Without a distinguished neighbor the whole row has a uniform lower bound. -/
lemma row_lower (hpos : ∀ v : V, 0 < G.degree v) (hD : 0 < D) (hdeg : ∀ v : V, G.degree v ≤ D) (v : V) : root G v / Real.sqrt (D : ℝ) ≤ row G v := by
  unfold row
  have h := sum_le_sum (s := G.neighborFinset v)
    (fun u _ => weight_lower G hpos hdeg v u)
  rw [sum_const, nsmul_eq_mul, G.card_neighborFinset_eq_degree] at h
  have hv := root_sq G v
  rw [← hv] at h
  have eq : root G v ^ 2 * (1/(root G v * Real.sqrt (D : ℝ))) =
      root G v / Real.sqrt (D : ℝ) := by
    have hr := root_pos G hpos v
    have hd : 0 < Real.sqrt (D : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hD)
    field_simp
  rw [eq] at h
  exact h

/-- Keep the chosen neighbor's weight and bound all other summands. -/
lemma row_marked (hpos : ∀ v : V, 0 < G.degree v) (hD : 0 < D) (hdeg : ∀ v : V, G.degree v ≤ D) (v u : V) (hu : G.Adj v u) :
    weight G v u + (root G v - 1/root G v)/Real.sqrt (D : ℝ) ≤ row G v := by
  classical
  unfold row
  have hm : u ∈ G.neighborFinset v := (G.mem_neighborFinset v u).2 hu
  have h := sum_le_sum (s := (G.neighborFinset v).erase u)
    (fun w _ => weight_lower G hpos hdeg v w)
  rw [sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hm, G.card_neighborFinset_eq_degree] at h
  rw [Nat.cast_sub (hpos v)] at h
  simp only [Nat.cast_succ, Nat.cast_zero, zero_add] at h
  change ((G.degree v : ℝ) - 1) * (1/(root G v * Real.sqrt (D : ℝ))) ≤ _ at h
  have hv := root_sq G v
  rw [← hv] at h
  have eq : (root G v ^ 2 - 1) * (1/(root G v * Real.sqrt (D : ℝ))) =
      (root G v-1/root G v)/Real.sqrt (D : ℝ) := by
    have hr := root_pos G hpos v
    have hd : 0 < Real.sqrt (D : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hD)
    field_simp
  rw [eq] at h
  rw [← Finset.sum_erase_add _ _ hm]
  linarith

noncomputable def pairCharge (D : ℕ) (v u : V) : ℝ :=
  weight G v u +
    ((root G v - 1/root G v)+(root G u - 1/root G u)) /
      (2*Real.sqrt (D : ℝ))

/-- Sum the contributions over a prescribed permutation of a subset of vertices. -/
theorem cover_charge (hpos : ∀ v : V, 0 < G.degree v) (hD : 0<D)
    (hdeg : ∀ v : V, G.degree v≤D) (P : V → Prop) [DecidablePred P]
    (σ : Equiv.Perm (Subtype P))
    (hσ : ∀ v : Subtype P, G.Adj v.val (σ v).val) :
    (∑ v : Subtype P, pairCharge G D v.val (σ v).val) +
      (∑ v : {v // ¬P v}, root G v.val / Real.sqrt (D:ℝ)) ≤ 2*randic G := by
  classical
  let b : Subtype P → ℝ := fun v => (root G v.val-1/root G v.val)/Real.sqrt (D:ℝ)
  let w : Subtype P → ℝ := fun v => weight G v.val (σ v).val
  have he : ∀ v : Subtype P, pairCharge G D v.val (σ v).val = w v + b v/2 + b (σ v)/2 := by
    intro v
    dsimp [pairCharge,w,b]
    ring
  have hsum : (∑ v : Subtype P, pairCharge G D v.val (σ v).val) =
      (∑ v : Subtype P, (w v + b v)) := by
    simp only [he,Finset.sum_add_distrib]
    rw [Equiv.sum_comp σ (fun v => b v/2)]
    have eq : (∑ v : Subtype P, b v/2) + (∑ v : Subtype P, b v/2) =
        ∑ v : Subtype P, b v := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro v _
      ring
    linarith
  rw [hsum]
  have hh : (∑ v : Subtype P, (w v+b v)) ≤ ∑ v : Subtype P, row G v.val := by
    apply Finset.sum_le_sum
    intro v _
    exact row_marked G hpos hD hdeg v.val (σ v).val (hσ v)
  have ho : (∑ v : {v // ¬P v}, root G v.val/Real.sqrt (D:ℝ)) ≤
      ∑ v : {v // ¬P v}, row G v.val := by
    apply Finset.sum_le_sum
    intro v _
    exact row_lower G hpos hD hdeg v.val
  have h := add_le_add hh ho
  rw [Fintype.sum_subtype_add_sum_subtype] at h
  unfold randic
  linarith
/-- Constant lower bound on a finite sum, with an extra contribution at two distinct indices. -/
theorem sum_two_gain {I : Type*} [Fintype I] [DecidableEq I] (f : I → ℝ)
    (c b : ℝ) (hc : ∀ i, c ≤ f i) (i j : I) (hij : i≠j) (hi : b≤f i) (hj : b≤f j) :
    (Fintype.card I:ℝ)*c+2*(b-c) ≤ ∑ k,f k := by
  let s : Finset I := (univ.erase i).erase j
  have hmi : i ∈ (univ : Finset I) := mem_univ i
  have hmj : j ∈ (univ : Finset I).erase i := mem_erase.mpr ⟨hij.symm, mem_univ j⟩
  have hs : s.card = Fintype.card I - 2 := by
    dsimp [s]
    rw [card_erase_of_mem hmj, card_erase_of_mem hmi,card_univ]
    omega
  have hcard : 2≤Fintype.card I := by
    have ha : {i,j} ⊆ (univ : Finset I) := by simp
    have h := card_le_card ha
    simpa [hij] using h
  have hsum := sum_le_sum (s:=s) (fun k _ => hc k)
  rw [sum_const,nsmul_eq_mul,hs,Nat.cast_sub hcard] at hsum
  have h₁ := sum_erase_add (s:=univ) f hmi
  have h₂ := sum_erase_add (s:=univ.erase i) f hmj
  change (∑ k ∈ s, f k) + f j = _ at h₂
  norm_num at hsum
  linarith

/-- One-index version used when the maximum-degree vertex is outside the cover. -/
theorem sum_one_gain {I : Type*} [Fintype I] [DecidableEq I] (f : I → ℝ)
    (c b : ℝ) (hc : ∀ i,c≤f i) (i : I) (hi:b≤f i) :
    (Fintype.card I:ℝ)*c+(b-c) ≤ ∑ k,f k := by
  have hm : i ∈ (univ : Finset I) := mem_univ i
  let _ : Nonempty I := ⟨i⟩
  have hcard : 1≤Fintype.card I := Fintype.card_pos
  have hs := sum_le_sum (s:=(univ : Finset I).erase i) (fun k _ => hc k)
  rw [sum_const,nsmul_eq_mul,card_erase_of_mem hm,card_univ,Nat.cast_sub hcard] at hs
  have hh := sum_erase_add (s:=univ) f hm
  norm_num at hs
  linarith

/-- Uniform lower bound of selected permutation edges and uncovered vertices. -/
theorem cover_constant (hpos : ∀ v : V, 0 < G.degree v) (hD : 0<D)
    (hdeg : ∀ v : V, G.degree v≤D) (P : V→Prop) [DecidablePred P]
    (σ : Equiv.Perm (Subtype P)) (hσ : ∀ v : Subtype P, G.Adj v.val (σ v).val)
    (c : ℝ) (hc : ∀ v : Subtype P,c≤pairCharge G D v.val (σ v).val) :
    (Fintype.card (Subtype P):ℝ)*c+
      (Fintype.card {v // ¬P v}:ℝ)/Real.sqrt (D:ℝ) ≤ 2*randic G := by
  classical
  have hc' := sum_le_sum (s:=(univ : Finset (Subtype P))) (fun v _ => hc v)
  rw [sum_const,card_univ,nsmul_eq_mul] at hc'
  have hh : ∀ v : {v // ¬P v}, 1/Real.sqrt (D:ℝ) ≤ root G v.val / Real.sqrt (D:ℝ) := by
    intro v
    exact div_le_div_of_nonneg_right (root_ge_one G hpos v.val) (Real.sqrt_nonneg _)
  have hh' := sum_le_sum (s:=(univ : Finset {v // ¬P v})) (fun v _ => hh v)
  rw [sum_const,card_univ,nsmul_eq_mul] at hh'
  have h := cover_charge G hpos hD hdeg P σ hσ
  linarith [show (Fintype.card {v // ¬P v}:ℝ)*(1/Real.sqrt (D:ℝ))=
      (Fintype.card {v // ¬P v}:ℝ)/Real.sqrt (D:ℝ) by ring]
end CazenaveRank
#print axioms CazenaveRank.row_lower
#print axioms CazenaveRank.row_marked

#print axioms CazenaveRank.cover_charge

#print axioms CazenaveRank.sum_two_gain
#print axioms CazenaveRank.sum_one_gain
#print axioms CazenaveRank.cover_constant

