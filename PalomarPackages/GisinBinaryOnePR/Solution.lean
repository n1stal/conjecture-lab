module

public import GisinProof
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

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.style.haveILetI false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace GisinExpandedBridge

abbrev RawWire := Bool×Bool×Bool
def output (a:RawWire) (u:Bool) : Bool := if u then a.2.2 else a.2.1
def count (a b:RawWire) (u v:Bool) : ℕ :=
  (if output a false=u ∧ output b (false ^^ (a.1&&b.1))=v then 1 else 0)+
  (if output a true=u ∧ output b (true ^^ (a.1&&b.1))=v then 1 else 0)
def OnePR (X Y:Type) (P:X→Y→Bool→Bool→ℝ) : Prop :=
  ∃ K:ℕ, ∃ w:Fin K→ℝ, ∃ a:Fin K→X→RawWire, ∃ b:Fin K→Y→RawWire,
    (∀ k,0≤w k) ∧ (∑ k,w k)=1 ∧
    ∀ x y u v, P x y u v=∑ k,w k*((count (a k x) (b k y) u v:ℝ)/2)
def PVM (I:Type) [Fintype I] [DecidableEq I] (A:Bool→Matrix I I ℂ) : Prop :=
  (∀ a,(A a)ᴴ=A a ∧ A a*A a=A a) ∧ A true+A false=1
def Born (I:Type) [Fintype I] [DecidableEq I]
    (amp:I→ℝ) (A B:Matrix I I ℂ) : ℝ :=
  let ket : I→I→ℂ := fun i j=>if i=j then (amp i:ℂ) else 0
  (∑ i:I,∑ j:I,∑ k:I,∑ l:I,
    star (ket i j)*A i k*B j l*ket k l).re/(∑ i:I,(amp i)^2)

def canonicalWire (w:RawWire) : AllPartialPR.RawWire := ⟨w.1,w.2.1,w.2.2⟩

theorem count_bridge (a b:RawWire) (u v:Bool) :
    count a b u v=AllPartialPR.rawCount (canonicalWire a) (canonicalWire b) u v := rfl

theorem onePR_reindex {X Y X' Y':Type} {P:X→Y→Bool→Bool→ℝ}
    (f:X'→X) (g:Y'→Y) (h:OnePR X Y P) :
    AllPartialPR.OnePR (fun x y a b=>P (f x) (g y) a b) := by
  obtain ⟨K,w,a,b,hw,hs,hp⟩:=h
  refine ⟨K,w,fun k x=>canonicalWire (a k (f x)),
    fun k y=>canonicalWire (b k (g y)),hw,hs,?_⟩
  intro x y u v
  simpa only [count_bridge] using hp (f x) (g y) u v

theorem born_bridge (I:Type) [Fintype I] [DecidableEq I]
    (amp:I→ℝ) (A B:Matrix I I ℂ) :
    Born I amp A B=BinaryOnePR.diagBorn amp A B := rfl

/-- Finite actual maximally-entangled measurement settings are obtained by
a bijective reindexing of all the checked nonzero integer rays. -/
theorem max_actual (d:ℕ) (hd:3≤d) :
    ∃ (N:ℕ) (A B:Fin N→Bool→Matrix (Fin d) (Fin d) ℂ),
      0<N ∧ (∀ x,PVM (Fin d) (A x)) ∧ (∀ y,PVM (Fin d) (B y)) ∧
      ¬OnePR (Fin N) (Fin N) (fun x y a b=>Born (Fin d) (fun _=>1) (A x a) (B y b)) := by
  classical
  let X := BinaryOnePR.DirD d
  let i0 : Fin d := ⟨0,by omega⟩
  have hnonzero : ∃ i : Fin d, (fun _ : Fin d => (6 : Fin 11)) i ≠ 5 := by
    refine ⟨i0,?_⟩
    change (6 : Fin 11) ≠ 5
    decide
  letI : Nonempty X := ⟨⟨fun _=>6,hnonzero⟩⟩
  let N := Fintype.card X
  let E : X ≃ Fin N := Fintype.equivFin X
  let A : Fin N→Bool→Matrix (Fin d) (Fin d) ℂ :=
    fun x a=>BinaryOnePR.rayP (E.symm x) a
  have hA : ∀ x,PVM (Fin d) (A x) := by
    intro x
    exact ⟨fun a => ⟨BinaryOnePR.rayP_hermitian (E.symm x) a,
      BinaryOnePR.rayP_idempotent (E.symm x) a⟩,
      BinaryOnePR.rayP_complete (E.symm x)⟩
  refine ⟨N,A,A,Fintype.card_pos,hA,hA,?_⟩
  intro h
  apply BinaryOnePR.max_entangled_no_one_PR d hd
  have hs := onePR_reindex E E h
  have he : (fun x y a b=>Born (Fin d) (fun _=>1) (A (E x) a) (A (E y) b)) =
      BinaryOnePR.maxTarget d := by
    funext x y a b
    simp only [A,Equiv.symm_apply_apply,born_bridge,BinaryOnePR.maxTarget]
  rw [he] at hs
  exact hs

/-- Finite true, unconditioned Born tables on the unequal two-amplitude
block and arbitrary remaining Schmidt coefficients. -/
theorem unequal_actual (n:ℕ)(q:ℝ)(r:Fin n→ℝ)(hq:0<q)(h1:q<1) :
    let I := Sum (Fin 2) (Fin n)
    let amp : I→ℝ := Sum.elim (fun i:Fin 2=>if i=0 then 1 else q) r
    ∃ (N m:ℕ)
      (A:Fin (N+1)×Fin (2*m)→Bool→Matrix I I ℂ)
      (B:Option (Fin N×Fin (2*m))→Bool→Matrix I I ℂ),
      0<N ∧ 0<m ∧ (∀ x,PVM I (A x)) ∧ (∀ y,PVM I (B y)) ∧
      ¬OnePR (Fin (N+1)×Fin (2*m)) (Option (Fin N×Fin (2*m)))
        (fun x y a b=>Born I amp (A x a) (B y b)) := by
  change ∃ (N m:ℕ)
    (A:AllPartialPR.AInput N (2*m)→Bool→Matrix (BinaryOnePR.BlockI n) (BinaryOnePR.BlockI n) ℂ)
    (B:AllPartialPR.BInput N (2*m)→Bool→Matrix (BinaryOnePR.BlockI n) (BinaryOnePR.BlockI n) ℂ),
    0<N ∧ 0<m ∧ (∀ x,PVM (BinaryOnePR.BlockI n) (A x)) ∧
    (∀ y,PVM (BinaryOnePR.BlockI n) (B y)) ∧
    ¬OnePR _ _ (fun x y a b=>Born (BinaryOnePR.BlockI n) (BinaryOnePR.blockAmp q r) (A x a) (B y b))
  obtain ⟨N,m,hN,hm,hno⟩:=BinaryOnePR.unequal_schmidt_no_one_PR q r hq h1
  let A : AllPartialPR.AInput N (2*m)→Bool→Matrix (BinaryOnePR.BlockI n) (BinaryOnePR.BlockI n) ℂ :=
    fun x a=>BinaryOnePR.blockProj n (AllPartialPR.aDir q N m x) (BinaryOnePR.detA N (2*m) x) a
  let B : AllPartialPR.BInput N (2*m)→Bool→Matrix (BinaryOnePR.BlockI n) (BinaryOnePR.BlockI n) ℂ :=
    fun y b=>BinaryOnePR.blockProj n (AllPartialPR.bDir q N m y) (BinaryOnePR.detB N (2*m) y) b
  have hA : ∀ x,PVM (BinaryOnePR.BlockI n) (A x) := by
    intro x
    exact ⟨fun a => ⟨BinaryOnePR.block_proj_herm n _ _ a,BinaryOnePR.block_proj_idem n _ _ a⟩,
      BinaryOnePR.block_proj_complete n _ _⟩
  have hB : ∀ y,PVM (BinaryOnePR.BlockI n) (B y) := by
    intro y
    exact ⟨fun b => ⟨BinaryOnePR.block_proj_herm n _ _ b,BinaryOnePR.block_proj_idem n _ _ b⟩,
      BinaryOnePR.block_proj_complete n _ _⟩
  refine ⟨N,m,A,B,hN,hm,hA,hB,?_⟩
  intro h
  have hs := onePR_reindex (fun x:AllPartialPR.AInput N (2*m)=>x)
    (fun y:AllPartialPR.BInput N (2*m)=>y) h
  apply hno
  change AllPartialPR.OnePR (fun x y a b=>
    Born _ (BinaryOnePR.blockAmp q r) (A x a) (B y b)) at hs
  have he :
      (fun (x : AllPartialPR.AInput N (2*m)) (y : AllPartialPR.BInput N (2*m)) (a b : Bool) =>
        Born (BinaryOnePR.BlockI n) (BinaryOnePR.blockAmp q r) (A x a) (B y b)) =
          BinaryOnePR.unequalTarget q r N m := by
    funext x y a b
    rw [born_bridge]
    simp only [A,B,BinaryOnePR.unequalTarget]
  rw [he] at hs
  exact hs

end GisinExpandedBridge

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
  by
    exact ⟨GisinExpandedBridge.max_actual, GisinExpandedBridge.unequal_actual⟩

#print axioms palomar_main_result

end GisinRegistry
end
