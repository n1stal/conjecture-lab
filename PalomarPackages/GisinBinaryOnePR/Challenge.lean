module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Option
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

@[expose] public section
noncomputable section
open scoped BigOperators Matrix

namespace GisinRegistry

/-- Complete negative pure-state classification for binary projective
measurements and one PR box: every maximally entangled Schmidt rank d≥3,
and every pure state with a chosen unequal positive pair 1,q (0<q<1)
and arbitrary finitely many additional real Schmidt amplitudes, has a
finite actual binary PVM behavior not obtainable with shared randomness
and at most one PR box. All actual wire, PVM and Born definitions below
are raw and independent of the proof. -/
theorem palomar_main_result :
    let RawWire := Bool × Bool × Bool
    let output : RawWire → Bool → Bool := fun a u =>
      if u then a.2.2 else a.2.1
    let count : RawWire → RawWire → Bool → Bool → ℕ := fun a b u v =>
      (if output a false=u ∧ output b (false ^^ (a.1&&b.1))=v then 1 else 0)+
      (if output a true=u ∧ output b (true ^^ (a.1&&b.1))=v then 1 else 0)
    let OnePR := fun (X Y : Type) (P : X→Y→Bool→Bool→ℝ) =>
      ∃ K:ℕ, ∃ w:Fin K→ℝ, ∃ a:Fin K→X→RawWire, ∃ b:Fin K→Y→RawWire,
        (∀ k,0≤w k) ∧ (∑ k,w k)=1 ∧
        ∀ x y u v, P x y u v=∑ k,w k*((count (a k x) (b k y) u v:ℝ)/2)
    let PVM := fun (I : Type) [Fintype I] [DecidableEq I]
        (A : Bool→Matrix I I ℂ) =>
      (∀ a, (A a)ᴴ=A a ∧ A a*A a=A a) ∧ A true+A false=1
    let Born := fun (I : Type) [Fintype I] [DecidableEq I]
        (amp : I→ℝ) (A B : Matrix I I ℂ) =>
      let ket : I→I→ℂ := fun i j=>if i=j then (amp i:ℂ) else 0
      (∑ i:I,∑ j:I,∑ k:I,∑ l:I,
        star (ket i j)*A i k*B j l*ket k l).re / (∑ i:I,(amp i)^2)
    (∀ d:ℕ, 3≤d →
      ∃ (N:ℕ) (A B:Fin N→Bool→Matrix (Fin d) (Fin d) ℂ),
        0<N ∧ (∀ x,PVM (Fin d) (A x)) ∧ (∀ y,PVM (Fin d) (B y)) ∧
        ¬ OnePR (Fin N) (Fin N) (fun x y a b=>
          Born (Fin d) (fun _=>1) (A x a) (B y b))) ∧
    (∀ (n:ℕ) (q:ℝ) (r:Fin n→ℝ), 0<q → q<1 →
      let I := Sum (Fin 2) (Fin n)
      let amp : I→ℝ := Sum.elim (fun i:Fin 2=>if i=0 then 1 else q) r
      ∃ (N m:ℕ)
        (A:Fin (N+1)×Fin (2*m)→Bool→Matrix I I ℂ)
        (B:Option (Fin N×Fin (2*m))→Bool→Matrix I I ℂ),
        0<N ∧ 0<m ∧ (∀ x,PVM I (A x)) ∧ (∀ y,PVM I (B y)) ∧
        ¬ OnePR (Fin (N+1)×Fin (2*m)) (Option (Fin N×Fin (2*m)))
          (fun x y a b=>Born I amp (A x a) (B y b))) :=
  by sorry

end GisinRegistry
end
