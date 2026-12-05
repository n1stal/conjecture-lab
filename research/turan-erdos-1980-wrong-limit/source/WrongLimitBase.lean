module
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.Polynomial
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr

@[expose] public section
noncomputable section
namespace TuranErdos1980
open Polynomial Finset Set Filter MeasureTheory
open scoped BigOperators Topology Classical Polynomial ENNReal

/-- The actual real interval of interpolation. -/
abbrev Interval := Set.Icc (-1:ℝ) 1

/-- Row n has exactly n+1 nodes, enumerating all positive row sizes. -/
abbrev Rows := (n : ℕ) → Fin (n+1) → Interval

/-- The midpoint of one of j+1 equal subintervals. -/
def grid (j : ℕ) (i : Fin (j+1)) : Interval :=
  ⟨-1 + (2*(i.val:ℝ)+1)/((j+1:ℕ):ℝ), by
    have hj : (0:ℝ) < ((j+1:ℕ):ℝ) := by positivity
    have hi' : (i.val:ℝ)+1 ≤ ((j+1:ℕ):ℝ) := by
      exact_mod_cast (show i.val+1≤j+1 by omega)
    constructor
    · linarith [div_pos (show (0:ℝ)<2*(i.val:ℝ)+1 by positivity) hj]
    · have h : (2*(i.val:ℝ)+1)/((j+1:ℕ):ℝ) < 2 := by
        apply (div_lt_iff₀ hj).2
        linarith
      linarith⟩

@[simp] theorem grid_val (j:ℕ) (i:Fin (j+1)) :
    (grid j i:ℝ) = -1+(2*(i.val:ℝ)+1)/((j+1:ℕ):ℝ) := rfl

theorem grid_interior (j:ℕ) (i:Fin (j+1)) :
    -1<(grid j i:ℝ) ∧ (grid j i:ℝ)<1 := by
  rw [grid_val]
  have hj : (0:ℝ)<((j+1:ℕ):ℝ) := by positivity
  have hi : (i.val:ℝ)+1≤((j+1:ℕ):ℝ) := by
    exact_mod_cast (show i.val+1≤j+1 by omega)
  constructor
  · linarith [div_pos (show (0:ℝ)<2*(i.val:ℝ)+1 by positivity) hj]
  · have h : (2*(i.val:ℝ)+1)/((j+1:ℕ):ℝ)<2 := by
      apply (div_lt_iff₀ hj).2
      linarith
    linarith

theorem grid_injective (j:ℕ) : Function.Injective (grid j) := by
  intro i k h
  have he : (grid j i:ℝ)=(grid j k:ℝ) := congrArg Subtype.val h
  rw [grid_val,grid_val] at he
  have hj : ((j+1:ℕ):ℝ)≠0 := by positivity
  field_simp [hj] at he
  apply Fin.ext
  exact_mod_cast (show (i.val:ℝ)=(k.val:ℝ) by linarith)

theorem grid_real_injective (j:ℕ) : Function.Injective (fun i:Fin (j+1) => (grid j i:ℝ)) :=
  fun _ _ h => grid_injective j (Subtype.ext h)

/-- Every row index is assigned to a midpoint, in cyclic order. -/
def centerIndex (j n:ℕ) (i:Fin (n+1)) : Fin (j+1) :=
  ⟨i.val%(j+1),Nat.mod_lt _ (by omega)⟩

@[simp] theorem centerIndex_val (j n:ℕ) (i:Fin (n+1)) :
    (centerIndex j n i).val=i.val%(j+1) := rfl

/-- Positive and negative local oscillations ensure infinitely many
actual intersections of f and any polynomial with the same midpoint value. -/
def Crossing (f:C(Interval,ℝ)) : Prop :=
  ∀ j (i:Fin (j+1)) (P:Polynomial ℝ),
    P.eval (grid j i:ℝ)=f (grid j i) →
    ∀ r:ℝ,0<r→Set.Infinite {x:Interval |
      (grid j i:ℝ)<(x:ℝ) ∧ (x:ℝ)<min 1 ((grid j i:ℝ)+r) ∧
      P.eval (x:ℝ)=f x}

/-- Uniform vanishing of the maximal distance to a row node. -/
def rows_mesh (X:Rows) : Prop :=
  ∀ ε:ℝ,0<ε→∀ᶠ n:ℕ in atTop,∀ x:Interval,
    ∃ i:Fin (n+1),dist (X n i) x<ε

/-- Exact normalized empirical CDF convergence to uniform probability.
The target CDF is continuous, hence this is the usual weak equidistribution. -/
def rows_uniform (X:Rows) : Prop :=
  ∀ a∈Set.Icc (-1:ℝ) 1,
    Tendsto (fun n:ℕ =>
      ((Finset.univ.filter (fun i:Fin (n+1)=>(X n i:ℝ)≤a)).card:ℝ) /
        ((n+1:ℕ):ℝ)) atTop (𝓝 ((a+1)/2))

/-- Native polynomial Lagrange interpolation: no surrogate functional. -/
def interpolate (X:Rows) (f:C(Interval,ℝ)) (n:ℕ) : Polynomial ℝ :=
  Lagrange.interpolate Finset.univ (fun i:Fin (n+1)=>(X n i:ℝ)) (fun i=>f (X n i))

theorem node_real_injective {X:Rows}
    (hX : ∀ n,Function.Injective (X n)) (n:ℕ) :
    Function.Injective (fun i:Fin (n+1)=>(X n i:ℝ)) :=
  fun _ _ h => hX n (Subtype.ext h)

theorem row_injective_of_global {X:Rows}
    (hX:Function.Injective (fun z : Σ n:ℕ,Fin (n+1) => X z.1 z.2)) :
    ∀ n, Function.Injective (X n) := by
  intro n i k h
  have he : (⟨n,i⟩ : Σ n:ℕ,Fin (n+1))=⟨n,k⟩ := hX h
  exact Fin.ext (congrArg (fun z : Σ n:ℕ,Fin (n+1) => z.2.val) he)

theorem interpolate_at_node {X:Rows} {f:C(Interval,ℝ)}
    (hX:∀ n, Function.Injective (X n)) (n:ℕ) (i:Fin (n+1)) :
    (interpolate X f n).eval (X n i:ℝ)=f (X n i) := by
  unfold interpolate
  exact Lagrange.eval_interpolate_at_node _ (node_real_injective hX n).injOn (Finset.mem_univ i)

theorem interpolate_eq_of_degree {X:Rows} {f:C(Interval,ℝ)} {n:ℕ}
    (hX:Function.Injective (X n)) (P:Polynomial ℝ) (hdeg:P.natDegree<n+1)
    (he:∀ i:Fin (n+1),P.eval (X n i:ℝ)=f (X n i)) :
    interpolate X f n=P := by
  have hi : Function.Injective (fun i:Fin (n+1)=>(X n i:ℝ)) :=
    fun _ _ h=>hX (Subtype.ext h)
  have hd : P.degree < ((Finset.univ : Finset (Fin (n+1))).card:WithBot ℕ) := by
    simp only [Finset.card_univ,Fintype.card_fin]
    exact lt_of_le_of_lt (Polynomial.degree_le_natDegree) (by exact_mod_cast hdeg)
  unfold interpolate
  exact (Lagrange.eq_interpolate_of_eval_eq _ hi.injOn hd (fun i _=>he i)).symm

theorem interpolate_degree_lt {X:Rows} {f:C(Interval,ℝ)}
    (hX:∀ n,Function.Injective (X n)) (n:ℕ) :
    (interpolate X f n).degree < ((n+1:ℕ):WithBot ℕ) := by
  unfold interpolate
  simpa only [Finset.card_univ,Fintype.card_fin] using
    (Lagrange.degree_interpolate_lt (s:=Finset.univ) (v:=fun i:Fin (n+1)=>(X n i:ℝ))
      (fun i=>f (X n i)) (node_real_injective hX n).injOn)

theorem interpolate_continuous (X:Rows) (f:C(Interval,ℝ)) (n:ℕ) :
    Continuous (fun x:Interval=>(interpolate X f n).eval (x:ℝ)) :=
  (interpolate X f n).continuous.comp continuous_subtype_val

end TuranErdos1980
