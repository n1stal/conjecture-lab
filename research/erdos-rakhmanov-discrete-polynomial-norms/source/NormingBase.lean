module
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.Data.Nat.Find
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr

@[expose] public section
noncomputable section
namespace ErdosDiscreteNorm
open Polynomial Finset Set
open scoped BigOperators Matrix

/-- Both the real interval (cosine modes) and analytic unit circle. All
finite linear algebra is over ℂ; real coefficients are recovered at
the end by taking a phase-rotated real part. -/
inductive ModeKind where
  | interval
  | circle
  deriving DecidableEq

/-- The ordinary Fourier character, indexed by signed integers. -/
def wave (k : ℤ) (t : ℝ) : ℂ :=
  Complex.exp ((((k:ℝ)*t:ℝ):ℂ) * Complex.I)

def mode (g : ModeKind) (k : ℕ) (t : ℝ) : ℂ :=
  match g with
  | .interval => (Real.cos ((k:ℝ)*t):ℂ)
  | .circle => wave (k:ℤ) t

/-- Actual polynomial argument; real cos t or a unit complex number. -/
def point (g : ModeKind) (t : ℝ) : ℂ :=
  mode g 1 t

/-- Auxiliary uniform angular grid, not a restriction on the given nodes. -/
def gridAngle (M : ℕ) (a : Fin M) : ℝ :=
  2*Real.pi*(a.val:ℝ)/(M:ℝ)

/-- Coordinates consist of original arbitrary nodes and an auxiliary grid.
The coordinate union is disjoint even if geometric sites coincide. -/
abbrev Ambient (N M : ℕ) := Fin N ⊕ Fin M

def angles {N M : ℕ} (nodes : Fin N → ℝ) : Ambient N M → ℝ :=
  Sum.elim nodes (gridAngle M)

def modeVec {N M : ℕ} (g : ModeKind) (nodes : Fin N → ℝ)
    (k : ℕ) : Ambient N M → ℂ :=
  fun y => mode g k (angles (M:=M) nodes y)

def sampleVec {N : ℕ} (g : ModeKind) (nodes : Fin N → ℝ)
    (P : Polynomial ℂ) : Fin N → ℂ :=
  fun i => P.eval (point g (nodes i))

def ambientVec {N M : ℕ} (g : ModeKind) (nodes : Fin N → ℝ)
    (P : Polynomial ℂ) : Ambient N M → ℂ :=
  fun y => P.eval (point g (angles (M:=M) nodes y))

/-- Actual norming inequality for all polynomials of a native submodule. -/
def NormingBound {N : ℕ} (g : ModeKind) (nodes : Fin N → ℝ)
    (X : Submodule ℂ (Polynomial ℂ)) (K : ℝ) : Prop :=
  ∀ P : X, ∀ t : ℝ, ‖(P : Polynomial ℂ).eval (point g t)‖ ≤
    K * ‖sampleVec g nodes P‖

/-- The Fourier coefficient kernel restricted to uniform grid coordinates.
The real cosine zero mode has the standard exceptional normalization. -/
def coefKernel (g : ModeKind) (M k : ℕ) (a : Fin M) : ℂ :=
  match g with
  | .interval =>
    (if k=0 then (1:ℂ) else 2)/(M:ℂ) *
      mode .interval k (gridAngle M a)
  | .circle => (M:ℂ)⁻¹ * wave (-(k:ℤ)) (gridAngle M a)

def coefficient (g : ModeKind) (M k : ℕ) (f : Fin M → ℂ) : ℂ :=
  ∑ a, coefKernel g M k a * f a

/-- Dyadic scales beginning at r+1, automatically strictly positive. -/
def scale (r s : ℕ) : ℕ := (r+1)*2^s

theorem scale_pos (r s : ℕ) : 0 < scale r s := by
  unfold scale
  positivity

theorem scale_succ (r s : ℕ) : scale r (s+1) = 2*scale r s := by
  simp only [scale,pow_succ]
  ring

theorem scale_start (r : ℕ) : scale r 0 = r+1 := by simp [scale]

theorem exists_scale_stop (D r : ℕ) : ∃ j : ℕ, D ≤ 3*scale r j := by
  refine ⟨D,?_⟩
  have hp : D ≤ 2^D := (Nat.lt_two_pow_self (n := D)).le
  have hs : 2^D ≤ scale r D := by
    unfold scale
    simp [show 1 ≤ r+1 by omega]
  omega

/-- Number of bands before the first scale whose 3-fold size meets D. -/
def bandCount (D r : ℕ) : ℕ := Nat.find (exists_scale_stop D r)

theorem bandCount_stop (D r : ℕ) :
    D ≤ 3*scale r (bandCount D r) := by
  unfold bandCount
  exact Nat.find_spec (exists_scale_stop D r)

theorem bandCount_before {D r s : ℕ} (hs : s < bandCount D r) :
    3*scale r s < D := by
  unfold bandCount at hs
  exact Nat.lt_of_not_ge (Nat.find_min (exists_scale_stop D r) hs)

/-- Pair-index representation of one translated Fejér packet. With
a,b<L, the offset lies strictly between L and 3L. -/
def offset (L a b : ℕ) : ℕ := 2*L+a-b

def termWeight (L : ℕ) : ℂ := ((L:ℂ)^2)⁻¹

theorem offset_bounds {L a b : ℕ} (ha : a<L) (hb : b<L) :
    L < offset L a b ∧ offset L a b < 3*L := by
  unfold offset
  omega

/-- Positive packet amplitude: Fejér kernel divided by its scale.
The double-index expansion is proved in NormingFourier. -/
def fejerAmp (L : ℕ) (t : ℝ) : ℝ :=
  ‖∑ a ∈ Finset.range L, wave (a:ℤ) t‖^2/(L:ℝ)^2

def packet (L : ℕ) (t : ℝ) : ℂ :=
  wave ((2*L:ℕ):ℤ) t * (fejerAmp L t:ℂ)

/-- The complete weighted sum is repeated pair-index frequencies, not an
assumption that the offsets for different scales are distinct. -/
def weightedSum (D r : ℕ) (f : ℕ → ℂ) : ℂ :=
  ∑ s ∈ Finset.range (bandCount D r),
    ∑ a ∈ Finset.range (scale r s),
      ∑ b ∈ Finset.range (scale r s),
        termWeight (scale r s) * f (offset (scale r s) a b)

def lowKernel (g : ModeKind) (D r : ℕ) (t : ℝ) : ℂ :=
  weightedSum D r (fun j => mode g (D-j) t)

def highKernel (g : ModeKind) (D r : ℕ) (t : ℝ) : ℂ :=
  weightedSum D r (fun j => mode g (D+j) t)

def edgeKernel (g : ModeKind) (D r : ℕ) (t : ℝ) : ℂ :=
  lowKernel g D r t - highKernel g D r t

end ErdosDiscreteNorm
