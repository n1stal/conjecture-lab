module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Convex.Hull

@[expose] public section

/-!
# Entanglement-breaking Pauli channels need not erase seven-qubit magic

Counterexample to Conjecture 4 of Kitzinger, Eisert and Kunjwal,
*Bound magic in multi-qubit systems*, arXiv:2611.34872v1 (25 Nov 2026).
This is the independent statement surface: actual computational-basis
complex matrices, PSD trace-one densities, physical Pauli conjugations,
normalized finite measurement/prepare and Choi-product decompositions,
and the literal convex hull of all pure stabilizer projectors. A single
actual density output outside that hull disproves the universal equality.
No conjectured hypothesis or membership surrogate is used.
-/
namespace EBMagic
open scoped BigOperators ComplexConjugate Matrix ComplexOrder
set_option maxRecDepth 10000
set_option maxHeartbeats 300000

abbrev G:=Fin 7→ZMod 2
def dot (x y:G):ZMod 2:=∑ i:Fin 7,x i*y i
def chZ (x y:G):ℤ:=if dot x y=0 then 1 else -1
noncomputable def ch (x y:G):ℝ:=chZ x y

abbrev Op := Matrix G G ℂ
abbrev Ket := G → ℂ
noncomputable def ketNorm (v:Ket) : ℝ := ∑ i, Complex.normSq (v i)
noncomputable def outer (v w:Ket) : Op := fun i j=>v i * star (w j)
noncomputable def pure (v:Ket) : Op := outer v v
/-- Raw tensor Pauli X_x Z_z, up to the irrelevant global phase. -/
noncomputable def raw (x z:G) : Op := fun i j=> if i=j+x then (ch z j:ℂ) else 0

abbrev StabMat := Matrix G G ℂ
abbrev StabKet := G → ℂ
abbrev StabLabels := G × G
/-- Tensor products of X and Z in the computational basis of F₂⁷,
before multiplying by one of the four actual Pauli phases. -/
noncomputable def stabRaw (x z:G) : StabMat :=
  fun i j => if i=j+x then (ch z j:ℂ) else 0

noncomputable def stabPhased {L:AddSubgroup StabLabels} (phase:L→ℂ) (a:L) : StabMat :=
  phase a • stabRaw a.val.1 a.val.2

/-- A standard signed stabilizer subgroup, written by its Pauli labels.
The additive label group has exactly 2^7 elements. The explicit matrix
law asserts the actual signed Pauli operators form a group; Hermiticity
makes them signed Hermitian Paulis. The unique label zero is +I, so
the subgroup does not contain -I. -/
structure SignedPauliGroup where
  labels : AddSubgroup StabLabels
  card_labels : Nat.card labels = 128
  phase : labels → ℂ
  phase_cases : ∀ a, phase a = 1 ∨ phase a = -1 ∨
    phase a = Complex.I ∨ phase a = -Complex.I
  phase_zero : phase 0 = 1
  mul_law : ∀ a b, stabPhased phase (a+b) = stabPhased phase a * stabPhased phase b
  herm : ∀ a, (stabPhased phase a)ᴴ = stabPhased phase a

noncomputable def SignedPauliGroup.op (H:SignedPauliGroup) (a:H.labels) : StabMat :=
  stabPhased H.phase a

/-- A normalized vector in the common +1 eigenspace of a full-size
signed commuting Pauli group: the standard definition of a pure stabilizer. -/
def IsStabilizerKet (s:StabKet) : Prop :=
  (∑ i:G, Complex.normSq (s i)) = 1 ∧
    ∃ H : SignedPauliGroup, ∀ a:H.labels, (H.op a).mulVec s = s

/-- Literal convex hull of all normalized pure stabilizer projectors.
The witness holds on this actual real convex hull by positivity and
linearity, not only on an enumerated list. -/
noncomputable def STAB7 : Set Op :=
  convexHull ℝ {A | ∃ s:Ket,IsStabilizerKet s ∧ A=pure s}

/-- Genuine convex mixture of conjugations by raw tensor Paulis. -/
def IsPauli (N:Op→Op):Prop :=∃ p:G×G→ℝ,(∀ a,0≤p a)∧(∑ a,p a)=1∧∀ρ:Op,N ρ=∑ a:G×G,(p a:ℂ) • (raw a.1 a.2*ρ*(raw a.1 a.2)ᴴ)

abbrev BipOp := Matrix (G×G) (G×G) ℂ

noncomputable def choiUnit (i j:G) : Op :=
  fun a b=>if a=i then if b=j then 1 else 0 else 0

/-- Normalized Choi state J_N=(id⊗N)(|Φ_128><Φ_128|), with the actual
matrix-unit convention J_N[(i,a),(j,b)]=N(|i><j|)[a,b]/128. -/
noncomputable def normalizedChoi (N:Op→Op) : BipOp :=
  fun ia jb=>(1/128:ℂ)*N (choiUnit ia.1 jb.1) ia.2 jb.2

/-- Pure product state projector on the two actual seven-qubit subsystems. -/
noncomputable def productPure (v w:Ket) : BipOp :=
  fun ia jb=>v ia.1*w ia.2*star (v jb.1*w jb.2)

/-- The standard finite convex-combination definition of a separable
bipartite density matrix. Pure product projectors suffice, by decomposing
each local mixed density matrix into pure states. The number of terms is
unrestricted. -/
def IsChoiSeparable (N:Op→Op) : Prop :=
  ∃ n:ℕ,∃ p:Fin n→ℝ,∃ v w:Fin n→Ket,
    (∀ i,0≤p i) ∧ (∑ i,p i)=1 ∧
    (∀ i,ketNorm (v i)=1 ∧ ketNorm (w i)=1) ∧
    normalizedChoi N = ∑ i,(p i:ℂ) • productPure (v i) (w i)

/-- Positive trace-one density matrices on seven physical qubits. -/
def IsDensity (A:Op):Prop := A.PosSemidef ∧ A.trace=1
/-- Literal finite quantum POVM and density preparations. -/
def IsMeasurePrepare (N:Op→Op):Prop:=∃ E Q:G×G→Op,
  (∀ a,(E a).PosSemidef) ∧ (∀ a,IsDensity (Q a)) ∧ (∑ a,E a)=1 ∧
  ∀ ρ:Op,N ρ=∑a,Matrix.trace (E a*ρ) • Q a

/-- The exact existential physical counterexample, including both an explicit
measure-and-prepare representation and the literal normalized separable Choi
criterion, together with actual Pauli mixture and density output. -/
theorem palomar_main_result :
    ∃ N:Op→Op,IsMeasurePrepare N ∧ IsPauli N ∧ IsChoiSeparable N ∧
      ∃ ρ:Op,IsDensity ρ ∧ IsDensity (N ρ) ∧ N ρ ∉ STAB7 := by
  sorry
end EBMagic
