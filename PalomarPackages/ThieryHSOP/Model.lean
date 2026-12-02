module

public import Mathlib.Data.Sym.Sym2
public import Mathlib.Data.Finset.Sym
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Prod

@[expose] public section

namespace ThieryHSOP
open scoped BigOperators

abbrev Edge (V : Type*) := {e : Sym2 V // ¬ e.IsDiag}

noncomputable def edgePower {V : Type*} [Fintype V] [DecidableEq V]
    (x : Edge V → ℂ) (j : ℕ) : ℂ := ∑ e, x e ^ j

noncomputable def star {V : Type*} [Fintype V] [DecidableEq V]
    (x : Edge V → ℂ) (v : V) : ℂ :=
  ∑ e, if v ∈ e.val then x e else 0

noncomputable def starPower {V : Type*} [Fintype V] [DecidableEq V]
    (x : Edge V → ℂ) (j : ℕ) : ℂ := ∑ v, star x v ^ j

abbrev Vert (k : ℕ) := ZMod (12*k+1)

abbrev Slot (k : ℕ) := Vert k × Fin k × Fin 2 × Fin 3

def source (s : Slot k) : Vert k := s.1 + (3*s.2.2.1.val : ℕ)

def target (s : Slot k) : Vert k := s.1 + (6*s.2.1.val+4+s.2.2.2.val : ℕ)

def gap (s : Slot k) : ℕ := 6*s.2.1.val+4+s.2.2.2.val-3*s.2.2.1.val

end ThieryHSOP
