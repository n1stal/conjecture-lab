module
public import Geometry
public import Monotonic
@[expose] public section
open Finset Set
namespace CPPGeometric

/-- In every dimension at least four, shaving off the top corner of the unit
cube gives a full-dimensional integral antiblocking polytope. Its exact Ehrhart
count at every positive dilation yields a strictly increasing normalized
sequence from t=2 onward, refuting the antiblocking speculation in (9.1). -/
theorem geometric_antiblocking_family (d:ℕ) (hd:4≤d) :
    Antiblocking d (Q d) ∧ (V d).Finite ∧
    Q d=convexHull ℝ (V d) ∧ (interior (Q d)).Nonempty ∧
    (∀ t≥2, Ehr d (t-1)=t^d-(t+d-2).choose d) ∧
    ∀ t≥2, normalized d t < normalized d (t+1) := by
  refine ⟨Q_antiblocking d,V_finite d,Q_hull d hd,Q_full_dim d hd,?_,fun t ht=>normalized_strict d t hd ht⟩
  intro t ht
  rw [ehr_formula d (t-1) (by omega) (by omega),
    show t-1+1=t by omega,show t-1+d-1=t+d-2 by omega]

/-- The separate multiple-dilation inequality stated at the end of Section
9.4 is reversed on the same family for every t,k≥2. -/
theorem geometric_antiblocking_multiples (d t k:ℕ) (hd:4≤d) (ht:2≤t) (hk:2≤k) :
    normalized d t < normalized d (k*t) := by
  have hlt:t<k*t := by nlinarith
  have haux : ∀ n, t+1≤n→ normalized d t < normalized d n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact normalized_strict d t hd ht
    | succ n hn ih =>
      exact ih.trans (normalized_strict d n hd (by omega))
  exact haux _ (by omega)

theorem geometric_antiblocking_explicit :
    normalized 4 2 = 15/16 ∧ normalized 4 3 = 76/81 ∧ normalized 4 4 = 241/256 := by
  norm_num [normalized_formula,show (6:ℕ).choose 4=15 by decide]

#print axioms geometric_antiblocking_family
#print axioms geometric_antiblocking_multiples
#print axioms geometric_antiblocking_explicit
end CPPGeometric
