module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Image
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

namespace CDLZigzag
open Finset
noncomputable section

abbrev Point := EuclideanSpace ℝ (Fin 2)
/-- Generic finite indexed configuration definitions, using each unordered
pair exactly once via its smaller index. -/
def indexPairs (n:ℕ):Finset (Fin n×Fin n):=
  ((univ:Finset (Fin n)) ×ˢ (univ:Finset (Fin n))).filter (fun ij=>ij.1 < ij.2)
def configFrequency {n:ℕ}(X:Fin n→Point)(d:ℝ):ℕ:=
  ((indexPairs n).filter (fun ij=>dist (X ij.1) (X ij.2)=d)).card
def configDistances {n:ℕ}(X:Fin n→Point):Finset ℝ:=
  (indexPairs n).image (fun ij=>dist (X ij.1) (X ij.2))
def ExactProfile {n:ℕ}(X:Fin n→Point):Prop:=
  Set.BijOn (configFrequency X) (configDistances X:Set ℝ) {k:ℕ|0<k∧k<n}
def ConfigLine {n:ℕ}(X:Fin n→Point):Prop:=
  ∃ a b c:ℝ,(a≠0∨b≠0)∧∀i,a*X i 0+b*X i 1=c
def ConfigCirclePlusPoint {n:ℕ}(X:Fin n→Point):Prop:=
  ∃ c p:Point,∃ r:ℝ,∀ i,dist (X i) c=r∨X i=p

/-- Equal step progression on a line, independent of the labeling. -/
def EquispacedLine {n:ℕ}(X:Fin n→Point):Prop:=
  ∃ a v:Point,v≠0 ∧ Set.range X=Set.range (fun j:Fin n=>a+(j.val:ℝ) • v)

def angularPoint (c:Point) (r θ:ℝ):Point:=
  c+r • WithLp.toLp 2 (fun i:Fin 2=>if i=0 then Real.cos θ else Real.sin θ)

/-- Equal angular step progression on a circle, independent of labeling. -/
def EquispacedCircle {n:ℕ}(X:Fin n→Point):Prop:=
  ∃ c:Point,∃ r θ α:ℝ,0<r ∧ α≠0 ∧
    Set.range X=Set.range (fun j:Fin n=>angularPoint c r (θ+(j.val:ℝ)*α))

/-- Equal angular step on a circle together with the center. Permitting
any arc length and radius strengthens the excluded source family. -/
def EquispacedArcCenter {n:ℕ}(X:Fin n→Point):Prop:=
  ∃ c:Point,∃ r θ α:ℝ,0<r ∧ α≠0 ∧
    Set.range X=insert c (Set.range (fun j:Fin (n-1)=>angularPoint c r (θ+(j.val:ℝ)*α)))

theorem source_problem_5_2_false:
    ¬∃ N:ℕ,∀ n≥N,∀ X:Fin n→Point,Function.Injective X →
      (configDistances X).card=n-1 →
      (configDistances X).image (configFrequency X)=Finset.Icc 1 (n-1) →
      EquispacedLine X ∨ EquispacedCircle X ∨ EquispacedArcCenter X := by
  sorry

theorem all_n_counterexample (n:ℕ)(hn:6≤n):
    ∃ X:Fin n→Point,Function.Injective X ∧
      (configDistances X).card=n-1 ∧
      (configDistances X).image (configFrequency X)=Finset.Icc 1 (n-1) ∧
      ¬ConfigLine X ∧ ¬ConfigCirclePlusPoint X := by
  sorry

end
end CDLZigzag
