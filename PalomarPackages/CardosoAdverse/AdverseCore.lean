module
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FinCases

@[expose] public section
namespace Cardoso
noncomputable section
set_option linter.unusedSectionVars false
open scoped BigOperators
open Finset
variable {V : Type*} [fV : Fintype V] [dV : DecidableEq V]

def supported (S : Finset V) (x : V→ℝ) : Prop :=
  ∀ u ∉ S, x u = 0

def adjAction (G : SimpleGraph V) [dAdj : DecidableRel G.Adj] (x : V→ℝ) (u : V) : ℝ :=
  ∑ v, if G.Adj u v then x v else 0

def qform (G : SimpleGraph V) [dAdj : DecidableRel G.Adj] (x : V→ℝ) : ℝ :=
  ∑ u, x u * adjAction G x u

/-- Least eigenvalue of the adjacency matrix on the induced graph S.
A nonzero supported eigenvector certifies attainment; the Rayleigh
lower bound certifies no smaller eigenvalue. -/
def leastOn (G : SimpleGraph V) [dAdj : DecidableRel G.Adj] (S : Finset V) (lam : ℝ) : Prop :=
  (∃ x : V→ℝ, supported S x ∧ x ≠ 0 ∧ ∀ u ∈ S, adjAction G x u = lam * x u) ∧
  ∀ x : V→ℝ, supported S x → lam * ∑ u, (x u)^2 ≤ qform G x

def objective (G : SimpleGraph V) [dAdj : DecidableRel G.Adj] (τ : ℝ) (x : V→ℝ) : ℝ :=
  2*(∑ u, x u) - (∑ u, (x u)^2) - qform G x / τ

/-- Attained optimal value of Cardoso's convex QP, zero extending
vectors on S. This works over the real vector space without compactness
claims because the witness and global inequality are explicit. -/
def valueOn (G : SimpleGraph V) [dAdj : DecidableRel G.Adj] (S : Finset V) (τ ν : ℝ) : Prop :=
  (∃ x : V→ℝ, supported S x ∧ (∀ u, 0≤x u) ∧ objective G τ x = ν) ∧
  ∀ x : V→ℝ, supported S x → (∀ u, 0≤x u) → objective G τ x ≤ ν

def nonNeighbors (G : SimpleGraph V) [dAdj : DecidableRel G.Adj] (u : V) : Finset V :=
  Finset.univ.filter fun v => ¬ G.Adj u v

def noIsolated (G : SimpleGraph V) : Prop := ∀ u, ∃ v, G.Adj u v

/-- The source's adverse conditions, including both open-neighborhood
deletion equalities, with positive τ=-λmin and integral optimum ν. -/
def adverseAt (G : SimpleGraph V) [dAdj : DecidableRel G.Adj] (τ ν : ℕ) : Prop :=
  0 < τ ∧ noIsolated G ∧
  leastOn G univ (-(τ:ℝ)) ∧ valueOn G univ τ ν ∧
  ∀ u, leastOn G (nonNeighbors G u) (-(τ:ℝ)) ∧ valueOn G (nonNeighbors G u) τ ν

def stableCard (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ u∈S, ∀ v∈S, ¬ G.Adj u v

def QAt (G : SimpleGraph V) (ν : ℕ) : Prop :=
  (∃ S : Finset V, stableCard G S ∧ S.card = ν) ∧
  ∀ S : Finset V, stableCard G S → S.card ≤ ν

variable {q : ℕ} [nz : NeZero q]
abbrev Cell (q : ℕ) := ZMod q × ZMod q

def line (a : Fin 3) (u : Cell q) : ZMod q :=
  if a.val=0 then u.1 else if a.val=1 then u.2 else u.1+u.2

@[simp] theorem line_zero (u : Cell q) : line 0 u = u.1 := by rfl
@[simp] theorem line_one (u : Cell q) : line 1 u = u.2 := by rfl
@[simp] theorem line_two (u : Cell q) : line 2 u = u.1+u.2 := by rfl

theorem line_pair_inj {a b : Fin 3} (hab : a≠b) {u v : Cell q}
    (ha : line a u = line a v) (hb : line b u = line b v) : u=v := by
  fin_cases a <;> fin_cases b <;> simp_all [Prod.ext_iff]

def latin (q : ℕ) : SimpleGraph (Cell q) where
  Adj u v := u≠v ∧ (u.1=v.1 ∨ u.2=v.2 ∨ u.1+u.2=v.1+v.2)
  symm := ⟨by
    intro u v h
    exact ⟨Ne.symm h.1, h.2.elim (fun h=>Or.inl h.symm)
      (fun h=>h.elim (fun h=>Or.inr (Or.inl h.symm)) (fun h=>Or.inr (Or.inr h.symm)))⟩⟩
  loopless := ⟨fun _ h=>h.1 rfl⟩

instance : DecidableRel (latin q).Adj := fun _u _v => inferInstanceAs (Decidable (_ ∧ _))

theorem adj_iff_line (u v : Cell q) : (latin q).Adj u v ↔ u≠v ∧ ∃ a : Fin 3, line a u=line a v := by
  constructor
  · rintro ⟨h,hrow|hcol|hsym⟩
    · exact ⟨h,0,hrow⟩
    · exact ⟨h,1,hcol⟩
    · exact ⟨h,2,hsym⟩
  · rintro ⟨h,a,ha⟩
    refine ⟨h,?_⟩
    fin_cases a
    · exact Or.inl ha
    · exact Or.inr (Or.inl ha)
    · exact Or.inr (Or.inr ha)

def lineSum (x : Cell q→ℝ) (a : Fin 3) (s : ZMod q) : ℝ :=
  ∑ u, if line a u = s then x u else 0

theorem sum_line_hits (x : Cell q→ℝ) (u v : Cell q) :
    (∑ a : Fin 3, if line a v = line a u then x v else 0) =
      (if u=v then 3*x u else if (latin q).Adj u v then x v else 0) := by
  by_cases huv : u=v
  · subst v
    simp
  · by_cases ha : (latin q).Adj u v
    · obtain ⟨_,a,h⟩ := (adj_iff_line _ _).mp ha
      have hone : ∀ b : Fin 3, b≠a → line b v ≠ line b u := by
        intro b hab h'
        exact huv (line_pair_inj (Ne.symm hab) h h'.symm)
      rw [ite_eq_right huv,ite_eq_left ha,Finset.sum_eq_single a]
      · simp [h]
      · intro b _ hb
        simp [hone b hb]
      · simp
    · have hno : ∀ a : Fin 3, line a v ≠ line a u := by
        intro a h
        exact ha ((adj_iff_line _ _).mpr ⟨huv,a,h.symm⟩)
      simp [huv,ha,hno]

theorem incidence_action (x : Cell q→ℝ) (u : Cell q) :
    ∑ a : Fin 3, lineSum x a (line a u) = 3*x u+adjAction (latin q) x u := by
  unfold lineSum adjAction
  rw [Finset.sum_comm]
  simp only [sum_line_hits]
  calc
    _ = ∑ v, ((if u=v then 3*x u else 0) + (if (latin q).Adj u v then x v else 0)) := by
      apply Finset.sum_congr rfl
      intro v _
      by_cases h : u=v
      · subst v
        simp
      · simp [h]
    _ = _ := by rw [Finset.sum_add_distrib]; simp

theorem incidence_square (x : Cell q→ℝ) :
    (∑ a : Fin 3, ∑ s : ZMod q, (lineSum x a s)^2) =
      3*(∑ u, (x u)^2)+qform (latin q) x := by
  calc
    _ = ∑ a : Fin 3, ∑ s : ZMod q, ∑ u, (if line a u=s then x u else 0) * lineSum x a s := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro s _
      rw [← Finset.sum_mul]
      simp [lineSum,pow_two]
    _ = ∑ a : Fin 3, ∑ u, ∑ s : ZMod q, (if line a u=s then x u else 0) * lineSum x a s := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
    _ = ∑ a : Fin 3, ∑ u, x u * lineSum x a (line a u) := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro u _
      simp [ite_mul]
    _ = ∑ u, x u * ∑ a : Fin 3, lineSum x a (line a u) := by
      rw [Finset.sum_comm]
      simp_rw [Finset.mul_sum]
    _ = _ := by
      simp_rw [incidence_action,mul_add, Finset.sum_add_distrib]
      unfold qform
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u _
      ring
end
end Cardoso
