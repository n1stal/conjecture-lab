module
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.List.GetD
public import Mathlib.Tactic.NormNum
public import Mathlib.Data.List.OfFn
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.Data.Nat.Totient
@[expose] public section
namespace Oscillation
open scoped BigOperators
abbrev Perm := List ℕ

/-- Normalized deletion: remove the chosen entry and decrement every larger rank. -/
def delete (p : Perm) (i : ℕ) : Perm :=
  (p.eraseIdx i).map (fun x => if p[i]! < x then x-1 else x)

def children (p : Perm) : List Perm :=
  (List.range p.length).map (delete p)

def downAux : ℕ → Perm → Finset Perm :=
  Nat.rec (motive:=fun _n:ℕ=>Perm→Finset Perm) (fun p=>{p}) (fun _n rec p=>insert p ((children p).toFinset.biUnion rec))

def downset (p : Perm) : Finset Perm := downAux p.length p

def base (p : Perm) : ℤ := if p.length=1 then 1 else 0

/-- Primitive recursion on a fuel bound for the normalized pattern length. -/
noncomputable def muAux : ℕ → Perm → ℤ :=
  Nat.rec (motive:=fun _n:ℕ=>Perm→ℤ) base (fun _n rec p => base p - ∑ q∈(downset p).erase p, rec q)

/-- Principal Möbius function at the singleton, with value zero on the empty permutation. -/
noncomputable def mu (p : Perm) : ℤ := muAux p.length p

def key (n p i : ℕ) : ℕ :=
  if i % 2 = p ∧ i + 1 < n then i+1
  else if 0 < i ∧ (i-1)%2=p then i-1 else i

def piece (n p : ℕ) : Perm :=
  List.ofFn (fun i : Fin n => key n ((p+1)%2) (key n p i.val))

def W (n:ℕ) : Perm := piece n 0

noncomputable def M (n:ℕ) : ℕ := (mu (W n)).natAbs

/-- Denominators exactly as printed in Conjecture 21. -/
noncomputable def Eprint (n:ℕ) : ℝ := (M n:ℝ)/(n:ℝ)^2

noncomputable def Oprint (n:ℕ) : ℝ := (M n:ℝ)/((n:ℝ)^2+n)

def InBand (x a b:ℝ) : Prop := a≤x ∧ x≤b

def Conjecture21 : Prop :=
  ∃ a b c d e f g : ℝ,
    0<a ∧ a<b ∧ b<c ∧ c<d ∧ d<e ∧ e<f ∧ f<g ∧ g<1 ∧
    ∀ n:ℕ, 1≤n →
      InBand (Eprint (12*n+10)) a b ∧ InBand (Oprint (12*n+11)) a b ∧
      InBand (Eprint (12*n+2)) c d ∧ InBand (Oprint (12*n+3)) c d ∧
      InBand (Eprint (12*n+6)) c d ∧ InBand (Oprint (12*n+7)) c d ∧
      InBand (Eprint (12*n+4)) e f ∧ InBand (Oprint (12*n+5)) e f ∧
      InBand (Eprint (12*n+8)) g 1 ∧ InBand (Oprint (12*n+9)) g 1 ∧
      InBand (Eprint (12*n)) g 1 ∧ InBand (Oprint (12*n+1)) g 1

noncomputable def evenMu (r:ℕ) : ℤ := if 3≤r then -mu (piece (2*r-2) 0) else 0
noncomputable def oddMu (r:ℕ) : ℤ := if 2≤r then mu (piece (2*r-1) 0) else 0

/-- Jordan's second totient, in its standard Möbius-divisor-sum form. -/
def jordan2 (r:ℕ) : ℤ :=
  ∑ x∈r.divisorsAntidiagonal, ArithmeticFunction.moebius x.1 * (x.2:ℤ)^2

def residueCorrection (r c:ℕ) : ℤ :=
  ∑ x∈r.divisorsAntidiagonal, ArithmeticFunction.moebius x.1 * (if x.2%3=c then 1 else 0)

/-- The half-length normalization consistent with the numerical bands reported in the paper. -/
noncomputable def Ehalf (n:ℕ) : ℝ := (M n:ℝ)/((n/2:ℕ):ℝ)^2
noncomputable def Ohalf (n:ℕ) : ℝ := (M n:ℝ)/(((n/2:ℕ):ℝ)^2+(n/2:ℕ))

def Conjecture21Corrected : Prop :=
  ∃ a b c d e f g : ℝ,
    0<a ∧ a<b ∧ b<c ∧ c<d ∧ d<e ∧ e<f ∧ f<g ∧ g<1 ∧
    ∀ n:ℕ, 1≤n →
      InBand (Ehalf (12*n+10)) a b ∧ InBand (Ohalf (12*n+11)) a b ∧
      InBand (Ehalf (12*n+2)) c d ∧ InBand (Ohalf (12*n+3)) c d ∧
      InBand (Ehalf (12*n+6)) c d ∧ InBand (Ohalf (12*n+7)) c d ∧
      InBand (Ehalf (12*n+4)) e f ∧ InBand (Ohalf (12*n+5)) e f ∧
      InBand (Ehalf (12*n+8)) g 1 ∧ InBand (Ohalf (12*n+9)) g 1 ∧
      InBand (Ehalf (12*n)) g 1 ∧ InBand (Ohalf (12*n+1)) g 1


theorem principal_mobius_closed_form :
    (∀ r : ℕ, 3≤r → mu (W (2*r-2)) =
      -(jordan2 r-2*(r.totient:ℤ)+residueCorrection r 1)) ∧
    (∀ r : ℕ, 2≤r → mu (W (2*r-1)) =
      jordan2 r-(r.totient:ℤ)-residueCorrection r 2) ∧
    (∀ n : ℕ, mu (piece n 1)=mu (W n)) := by sorry
theorem brignall_marchant_conjecture_21 : ¬Conjecture21 := by sorry
theorem normalization_corrected_conjecture_21 : ¬Conjecture21Corrected := by sorry
end Oscillation
