module
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Topology.ContinuousMap.Weierstrass
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace Erdos1991Cesaro
open Polynomial Finset Set Filter
open scoped BigOperators Topology Classical Polynomial

/-- The actual closed interpolation interval, not a surrogate domain. -/
abbrev Domain := Set.Icc (-1:ℝ) 1

/-- An actual row of n pairwise distinct nodes in the closed interval. -/
abbrev Row (n : ℕ) := Fin n ↪ Domain

def node {n : ℕ} (R : Row n) (i : Fin n) : ℝ := R i

theorem node_inj {n : ℕ} (R : Row n) : Function.Injective (node R) := by
  intro i j h
  exact R.injective (Subtype.ext h)

theorem node_mem {n : ℕ} (R : Row n) (i : Fin n) : node R i∈Set.Icc (-1:ℝ) 1 :=
  (R i).property

/-- Literal fundamental Lagrange polynomial. -/
def cardPoly {n : ℕ} (R : Row n) (i : Fin n) : ℝ[X] :=
  Lagrange.basis Finset.univ (node R) i

/-- Actual evaluation of the degree at most n−1 Lagrange interpolant. -/
def interpEval {n : ℕ} (R : Row n) (f : Domain→ℝ) (x : Domain) : ℝ :=
  ∑ i, f (R i)*(cardPoly R i).eval (x:ℝ)

def leb {n : ℕ} (R : Row n) (x : Domain) : ℝ :=
  ∑ i, |(cardPoly R i).eval (x:ℝ)|

def polyFn (p : ℝ[X]) : C(Domain,ℝ) := p.toContinuousMapOn Domain

def RationalAngle (x : Domain) : Prop :=
  ∃ a b : ℕ, 0<a ∧ a<b ∧ (x:ℝ)=Real.cos ((a:ℝ)*Real.pi/(b:ℝ))

theorem polyFn_apply (p : ℝ[X]) (x : Domain) : polyFn p x=p.eval (x:ℝ) := rfl

theorem interpEval_polynomial {n : ℕ} (R : Row n) (f : Domain→ℝ) (x : Domain) :
    interpEval R f x=(Lagrange.interpolate Finset.univ (node R) (fun i=>f (R i))).eval (x:ℝ) := by
  rw [Lagrange.interpolate_apply,Polynomial.eval_finsetSum]
  simp [interpEval,cardPoly,Polynomial.eval_mul]

theorem interpEval_exact {n : ℕ} (R : Row n) (p : ℝ[X]) (hp : p.natDegree<n)
    (x : Domain) : interpEval R (polyFn p) x=polyFn p x := by
  rw [interpEval_polynomial]
  have hp' : p.degree < (↑((Finset.univ : Finset (Fin n)).card):WithBot ℕ) := by
    simp only [Finset.card_univ,Fintype.card_fin]
    exact lt_of_le_of_lt (Polynomial.degree_le_natDegree) (by exact_mod_cast hp)
  have he := Lagrange.eq_interpolate (s:=Finset.univ) (v:=node R)
    (f:=p) (node_inj R).injOn hp'
  change (Lagrange.interpolate Finset.univ (node R) (fun i=>p.eval (node R i))).eval (x:ℝ)=p.eval (x:ℝ)
  rw [←he]

theorem leb_nonneg {n : ℕ} (R : Row n) (x : Domain) : 0≤leb R x :=
  Finset.sum_nonneg fun _ _=>abs_nonneg _

theorem leb_at_node {n : ℕ} (R : Row n) (i : Fin n) : leb R (R i)=1 := by
  unfold leb cardPoly
  rw [Finset.sum_eq_single i]
  · rw [show (R i:ℝ)=node R i by rfl,Lagrange.eval_basis_self (node_inj R).injOn (mem_univ i)]
    norm_num
  · intro j _ hj
    rw [show (R i:ℝ)=node R i by rfl,Lagrange.eval_basis_of_ne hj (mem_univ i),abs_zero]
  · simp

theorem interpEval_continuous {n : ℕ} (R : Row n) (f : Domain→ℝ) :
    Continuous (interpEval R f) := by
  unfold interpEval
  apply continuous_finsetSum
  intro i _
  exact continuous_const.mul ((cardPoly R i).continuous.comp continuous_subtype_val)

theorem leb_continuous {n : ℕ} (R : Row n) : Continuous (leb R) := by
  unfold leb
  apply continuous_finsetSum
  intro i _
  exact ((cardPoly R i).continuous.comp continuous_subtype_val).abs

theorem interpEval_add {n : ℕ} (R : Row n) (f g : Domain→ℝ) (x : Domain) :
    interpEval R (fun y=>f y+g y) x=interpEval R f x+interpEval R g x := by
  unfold interpEval
  simp_rw [add_mul,Finset.sum_add_distrib]

theorem interpEval_sub {n : ℕ} (R : Row n) (f g : Domain→ℝ) (x : Domain) :
    interpEval R (fun y=>f y-g y) x=interpEval R f x-interpEval R g x := by
  unfold interpEval
  simp_rw [sub_mul,Finset.sum_sub_distrib]

theorem interpEval_abs_le {n : ℕ} (R : Row n) (f : Domain→ℝ) (x : Domain)
    {M : ℝ} (hf : ∀y,|f y|≤M) :
    |interpEval R f x|≤M*leb R x := by
  unfold interpEval leb
  calc
    _≤∑ i, |f (R i)*(cardPoly R i).eval (x:ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _≤∑ i,M*|(cardPoly R i).eval (x:ℝ)| := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hf _) (abs_nonneg _)
    _=_ := (Finset.mul_sum _ _ _).symm

theorem interpEval_norm_le {n : ℕ} (R : Row n) (f : C(Domain,ℝ)) (x : Domain) :
    |interpEval R f x|≤‖f‖*leb R x := by
  apply interpEval_abs_le
  intro y
  simpa only [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm f y

theorem interpEval_diff_le {n : ℕ} (R : Row n) (f g : C(Domain,ℝ)) (x : Domain) :
    |interpEval R f x-interpEval R g x|≤‖f-g‖*leb R x := by
  rw [←interpEval_sub]
  exact interpEval_norm_le R (f-g) x

theorem interpEval_poly_error {n : ℕ} (R : Row n) (f : C(Domain,ℝ))
    (p : ℝ[X]) (hp : p.natDegree<n) (x : Domain) :
    |interpEval R f x-f x|≤(1+leb R x)*‖f-polyFn p‖ := by
  have he : interpEval R f x-f x =
      (interpEval R f x-interpEval R (polyFn p) x)+(polyFn p x-f x) := by
    rw [interpEval_exact R p hp]
    ring
  rw [he]
  have h1 := interpEval_diff_le R f (polyFn p) x
  have h2 : |polyFn p x-f x|≤‖f-polyFn p‖ := by
    rw [abs_sub_comm]
    simpa only [Real.norm_eq_abs,ContinuousMap.sub_apply] using
      ContinuousMap.norm_coe_le_norm (f-polyFn p) x
  calc
    _≤|interpEval R f x-interpEval R (polyFn p) x|+|polyFn p x-f x| := abs_add_le _ _
    _≤_+‖f-polyFn p‖ := add_le_add h1 h2
    _=_ := by ring

theorem exists_poly_near (f : C(Domain,ℝ)) (ε : ℝ) (hε : 0<ε) :
    ∃p:ℝ[X],‖f-polyFn p‖<ε := by
  obtain ⟨p,hp⟩:=exists_polynomial_near_continuousMap (-1) 1 f ε hε
  exact ⟨p,by simpa only [polyFn,norm_sub_rev] using hp⟩

/-- Norm control of actual polynomial functions. -/
theorem polyFn_add (p q : ℝ[X]) : polyFn (p+q)=polyFn p+polyFn q := by
  ext x
  simp [polyFn_apply,Polynomial.eval_add]

theorem polyFn_zero : polyFn (0:ℝ[X])=0 := by
  ext x
  simp [polyFn_apply]

theorem polyFn_sub (p q : ℝ[X]) : polyFn (p-q)=polyFn p-polyFn q := by
  ext x
  simp [polyFn_apply,Polynomial.eval_sub]

end Erdos1991Cesaro
