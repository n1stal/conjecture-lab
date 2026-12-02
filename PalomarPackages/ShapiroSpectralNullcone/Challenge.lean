module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Field.GeomSum
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Finset.Sym
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Tactic.Ring

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.GroupTheory.Perm.Basic

@[expose] public section

namespace ThieryHSOP
abbrev Edge (V : Type*) := {e : Sym2 V // ¬ e.IsDiag}

theorem edgeRelabel_valid {V W : Type*} (f : V ≃ W) (e : Edge V) :
    ¬ (e.val.map f).IsDiag :=
  fun h=>e.property ((Sym2.isDiag_map f.injective).mp h)

def edgeRelabelFun {V W : Type*} (f : V ≃ W) (e : Edge V) : Edge W :=
  ⟨e.val.map f, edgeRelabel_valid f e⟩

theorem edgeRelabel_left {V W : Type*} (f : V ≃ W) (e : Edge V) :
    edgeRelabelFun f.symm (edgeRelabelFun f e) = e := by
  apply Subtype.ext
  simp only [edgeRelabelFun,Sym2.map_map,Equiv.symm_comp_self]
  simp

theorem edgeRelabel_right {V W : Type*} (f : V ≃ W) (e : Edge W) :
    edgeRelabelFun f (edgeRelabelFun f.symm e) = e := by
  apply Subtype.ext
  simp only [edgeRelabelFun,Sym2.map_map,Equiv.self_comp_symm]
  simp

def edgeRelabel {V W : Type*} (f : V ≃ W) : Edge V ≃ Edge W where
  toFun := edgeRelabelFun f
  invFun := edgeRelabelFun f.symm
  left_inv := edgeRelabel_left f
  right_inv := edgeRelabel_right f

theorem mem_edgeRelabel {V W : Type*} (f : V ≃ W) (v : V) (e : Edge V) :
    f v ∈ (edgeRelabel f e).val ↔ v ∈ e.val := by
  change f v ∈ e.val.map f ↔ _
  rw [Sym2.mem_map]
  constructor
  · rintro ⟨a,ha,he⟩
    exact f.injective he ▸ ha
  · intro h
    exact ⟨v,h,rfl⟩

end ThieryHSOP

namespace ThieryField
open ThieryHSOP
open scoped BigOperators
section
variable {F : Type*} [hF : Field F]
noncomputable def edgePower {V : Type*} [hV : Fintype V] [hD : DecidableEq V]
    (x : Edge V → F) (j : ℕ) : F := ∑ e, x e ^ j

noncomputable def star {V : Type*} [hV : Fintype V] [hD : DecidableEq V]
    (x : Edge V → F) (v : V) : F :=
  ∑ e, if v ∈ e.val then x e else 0

noncomputable def starPower {V : Type*} [hV : Fintype V] [hD : DecidableEq V]
    (x : Edge V → F) (j : ℕ) : F := ∑ v, star x v ^ j

end
end ThieryField

namespace ThieryField
open ThieryHSOP
variable (K : Type*) [hK : Field K]
open scoped BigOperators
open MvPolynomial

abbrev GraphPoly (n : ℕ) := MvPolynomial (Edge (Fin n)) K

noncomputable def edgePoly (n j : ℕ) : GraphPoly K n := ∑ e, X e ^ j

noncomputable def starLinear (n : ℕ) (v : Fin n) : GraphPoly K n :=
  ∑ e : Edge (Fin n), if v∈e.val then X e else 0

noncomputable def starPoly (n j : ℕ) : GraphPoly K n := ∑ v, starLinear K n v ^ j

def proposedParameters (n : ℕ) : Set (GraphPoly K n) :=
  {p | (∃ j:ℕ, 0<j ∧ j≤(n-1).choose 2 ∧ p=edgePoly K n j) ∨
       (∃ j:ℕ, 0<j ∧ j≤n ∧ p=starPoly K n j)}

noncomputable def parameterAlgebra (n : ℕ) : Subalgebra K (GraphPoly K n) :=
  Algebra.adjoin K (proposedParameters K n)

def IsGraphInvariant (n : ℕ) (p : GraphPoly K n) : Prop :=
  ∀ σ : Equiv.Perm (Fin n), MvPolynomial.rename (edgeRelabel σ) p=p

def IsThieryParameterSystem (n : ℕ) : Prop :=
  ∃ S:Finset (GraphPoly K n), ∀ p:GraphPoly K n,
    IsGraphInvariant K n p ↔ p∈Submodule.span (parameterAlgebra K n) (S:Set (GraphPoly K n))

end ThieryField


namespace ShapiroNullcone
open Equiv Matrix Polynomial ThieryHSOP
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {V K J:Type*} [hV:Fintype V] [hD:DecidableEq V] [hK:Field K] [hJ:Fintype J] [hDJ:DecidableEq J]

def edgePair (a b:V)(h:a≠b):Edge V:=⟨s(a,b),by simpa [Sym2.mk_isDiag_iff] using h⟩

def edgeSwap (e:Edge V):Equiv.Perm V:=
  Sym2.lift ⟨fun a b:V=>Equiv.swap a b,Equiv.swap_comm⟩ e.val

def weightedMatrix (x:Edge V→K)(ρ:Equiv.Perm V→*Matrix J J K):Matrix J J K:=
  ∑ e,x e • ρ (edgeSwap e)

end
end ShapiroNullcone

namespace ShapiroNullcone
open Equiv Matrix Polynomial ThieryHSOP
open ThieryField
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable (K:Type*) [hK:Field K]

abbrev SpectralRep (n d:ℕ):=Equiv.Perm (Fin n)→*Matrix (Fin d) (Fin d) K

def spectralMatrix (n d:ℕ) (ρ:SpectralRep K n d):Matrix (Fin d) (Fin d) (GraphPoly K n):=
  ∑ e:Edge (Fin n),(MvPolynomial.X e:GraphPoly K n) • (ρ (edgeSwap e)).map (MvPolynomial.C : K→+*GraphPoly K n)

def spectralCoeff (n d:ℕ) (ρ:SpectralRep K n d) (j:ℕ):GraphPoly K n:=
  (spectralMatrix K n d ρ).charpoly.coeff j

def spectralFamily (n:ℕ):Set (GraphPoly K n):=
  {p|p=edgePoly K n 1 ∨ ∃ (d:ℕ) (ρ:SpectralRep K n d) (j:ℕ),j<d∧p=spectralCoeff K n d ρ j}

def spectralAlgebra (n:ℕ):Subalgebra K (GraphPoly K n):=Algebra.adjoin K (spectralFamily K n)

def IsSpectralParameterSystem (n:ℕ):Prop:=
  ∃ S:Finset (GraphPoly K n),∀p:GraphPoly K n,
    IsGraphInvariant K n p↔p∈Submodule.span (spectralAlgebra K n) (S:Set (GraphPoly K n))

end
end ShapiroNullcone

namespace ShapiroNullcone
open Equiv Matrix Polynomial ThieryHSOP ThieryField
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-- Simultaneous square-zero weighted transposition matrices for every
finite-dimensional representation. The third power sum remains nonzero. -/
theorem universal_triangle_nullcone {F:Type*} [hF:Field F][hC:CharZero F][hA:IsAlgClosed F]
    (n:ℕ) (hn:3≤n):
    ∃x:Edge (Fin n)→F,ThieryField.edgePower x 1=0∧ThieryField.edgePower x 3=3∧
      ∀d (ρ:SpectralRep F n d),(weightedMatrix x ρ)^2=0:=by sorry

theorem universal_spectral_parameters_fail (K:Type*) [hK:Field K][hC:CharZero K]
    (n:ℕ) (hn:3≤n):¬IsSpectralParameterSystem K n:=by sorry
end
end ShapiroNullcone

namespace ShapiroNullcone
open Equiv Matrix Polynomial ThieryHSOP ThieryField
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {K:Type*}[hK:Field K][hC:CharZero K]

/-- No subfamily of the spectral invariant algebra can be a parameter
system either: enlarging coefficients to the entire invariant spectral
algebra would preserve finite generation. -/
theorem spectral_subfamily_parameters_fail (n:ℕ) (hn:3≤n)
    (A:Subalgebra K (GraphPoly K n)) (hA:A≤spectralAlgebra K n):
    ¬∃S:Finset (GraphPoly K n),∀p:GraphPoly K n,
      IsGraphInvariant K n p↔p∈Submodule.span A (S:Set (GraphPoly K n)):=by sorry
end
end ShapiroNullcone
