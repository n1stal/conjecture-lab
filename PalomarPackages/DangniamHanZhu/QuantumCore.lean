module
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section
namespace QuantumCover
noncomputable section
open Finset
open LinearMap
set_option linter.unusedSectionVars false

universe u

abbrev K := ZMod 2
instance primeTwoFact : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
theorem canonicalIdSurj : RingHomSurjective (RingHom.id K) := inferInstance
theorem canonicalIdComp : RingHomCompTriple (RingHom.id K) (RingHom.id K) (RingHom.id K) := inferInstance
theorem canonicalSMulComm : SMulCommClass K K K := inferInstance
attribute [local instance 10000] canonicalIdSurj canonicalIdComp canonicalSMulComm
abbrev Vec (V : Type u) := V → K
abbrev Site (d : ℕ) := Fin 3 × Fin d
abbrev Setting (V : Type u) := V → Fin 3

theorem axisZeroLtThree : 0 < 3 := by decide
def axisZero : Fin 3 := ⟨0,axisZeroLtThree⟩
theorem axisOneLtThree : 1 < 3 := by decide
def axisOne : Fin 3 := ⟨1,axisOneLtThree⟩
@[simp] theorem axisOne_eq : axisOne=(1:Fin 3) := rfl
@[simp] theorem axisZero_eq : axisZero=(0:Fin 3) := rfl

variable {V : Type u} [fV : Fintype V] [dV : DecidableEq V]

def dotForm : LinearMap.BilinForm K (Vec V) := Matrix.toBilin' 1

@[simp] theorem dot_apply (x y : Vec V) : dotForm x y = ∑ v,x v*y v := by
  rw [dotForm, Matrix.toBilin'_apply']
  simp [dotProduct]

theorem dot_symm (x y : Vec V) : dotForm x y=dotForm y x := by
  simp [mul_comm]

theorem dot_nondegenerate : (dotForm (V:=V)).Nondegenerate := by
  constructor
  · intro x h
    ext v
    have hv := h (Pi.single v 1)
    simpa [Pi.single_apply,mul_ite] using hv
  · intro x h
    ext v
    have hv := h (Pi.single v 1)
    simpa [Pi.single_apply,ite_mul] using hv

def restrictLin (S : Finset V) : Vec V →ₗ[K] Vec S where
  toFun x v := x v.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def extendLin (S : Finset V) : Vec S →ₗ[K] Vec V :=
  LinearMap.pi (fun v=>if h:v∈S then LinearMap.proj ⟨v,h⟩ else 0)

def supportSpace (S : Finset V) : Submodule K (Vec V) :=
  LinearMap.range (extendLin S)

theorem mem_supportSpace (S : Finset V) (x : Vec V) :
    x∈supportSpace S ↔ ∀ v∉S,x v=0 := by
  constructor
  · rintro ⟨y,rfl⟩ v hv
    simp [extendLin,hv]
  · intro h
    refine ⟨restrictLin S x,?_⟩
    ext v
    by_cases hv:v∈S
    · simp [extendLin,restrictLin,hv]
    · simp [extendLin,hv,h v hv]

theorem extend_injective (S:Finset V) : Function.Injective (extendLin S) := by
  intro x y h
  ext v
  have hh:=congrFun h v.val
  simpa [extendLin,v.property] using hh

theorem support_finrank (S:Finset V) : Module.finrank K (supportSpace S) = S.card := by
  unfold supportSpace
  rw [LinearMap.finrank_range_of_inj (extend_injective S)]
  simp

def maskLin (S:Finset V) : Vec V →ₗ[K] Vec V := (extendLin S).comp (restrictLin S)

theorem mask_apply (S:Finset V) (x:Vec V) (v:V) :
    maskLin S x v = if v∈S then x v else 0 := by
  by_cases hv:v∈S <;> simp [maskLin,extendLin,restrictLin,hv]

theorem zmod2_add_self (a:K) : a+a=0 := by
  have h : ∀ a:K,a+a=0 := by decide
  exact h a

abbrev DotIso (V : Type*) [Fintype V] [DecidableEq V] :=
  {e : Vec V ≃ₗ[K] Vec V // ∀ x y, dotForm (e x) (e y)=dotForm x y}

def block (d:ℕ) (i:Fin 3) : Finset (Site d) :=
  univ.filter (fun v=>v.1=i)

@[simp] theorem mem_block (d:ℕ) (i:Fin 3) (v:Site d) :
    v∈block d i ↔ v.1=i := by simp [block]

theorem block_card (d:ℕ) (i:Fin 3) : (block d i).card=d := by
  have hb : block d i = ({i}:Finset (Fin 3)) ×ˢ (univ:Finset (Fin d))  := by
    ext v
    rcases v with ⟨j,v⟩
    simp [eq_comm]
  simp [hb]

def blockSpace (d:ℕ) (i:Fin 3) : Submodule K (Vec (Site d)) :=
  supportSpace (block d i)

theorem block_finrank (d:ℕ) (i:Fin 3) : Module.finrank K (blockSpace d i)=d := by
  rw [blockSpace,support_finrank,block_card]

def blockMask (d:ℕ) (i:Fin 3) : Vec (Site d) →ₗ[K] Vec (Site d) :=
  maskLin (block d i)

theorem blockMask_apply (d:ℕ) (i:Fin 3) (x:Vec (Site d)) (v:Site d) :
    blockMask d i x v = if v.1=i then x v else 0 := by
  rw [blockMask,mask_apply]
  simp

variable {d:ℕ}

def testMap (O:DotIso (Site d)) (m:Setting (Site d)) :
    Vec (Site d) →ₗ[K] Vec (Site d) where
  toFun x v := O.val (x + blockMask d (m v) x) v
  map_add' x y := by
    ext v
    simp only [map_add, Pi.add_apply]
    abel
  map_smul' a x := by
    ext v
    simp only [map_smul, ←smul_add, Pi.smul_apply,RingHom.id_apply]

def test (O:DotIso (Site d)) (m:Setting (Site d)) : Submodule K (Vec (Site d)) :=
  LinearMap.ker (testMap O m)

theorem mem_test (O:DotIso (Site d)) (m:Setting (Site d)) (x:Vec (Site d)) :
    x∈test O m ↔ ∀ v,O.val (x+blockMask d (m v) x) v=0 := by
  rw [test, LinearMap.mem_ker]
  exact ⟨fun h v=>congrFun h v,fun h=>funext h⟩

theorem blockMask_eq_self {i:Fin 3} {x:Vec (Site d)} (hx:x∈blockSpace d i) :
    blockMask d i x=x := by
  ext v
  by_cases hv:v.1=i
  · simp [blockMask_apply,hv]
  · have hh: x v=0:=(mem_supportSpace _ _).mp hx v (by simpa using hv)
    simp [blockMask_apply,hv,hh]

theorem blockMask_eq_zero {i j:Fin 3} (hij:i≠j) {x:Vec (Site d)} (hx:x∈blockSpace d i) :
    blockMask d j x=0 := by
  ext v
  by_cases hv:v.1=j
  · have hh:x v=0:=(mem_supportSpace _ _).mp hx v (by simpa [hv] using hij.symm)
    simp [blockMask_apply,hv,hh]
  · simp [blockMask_apply,hv]

theorem homogeneous_eq (O:DotIso (Site d)) (i:Fin 3) :
    test O (fun _=>i)=blockSpace d i := by
  ext x
  constructor
  · intro hx
    have hz : O.val (x+blockMask d i x)=0 := funext ((mem_test _ _ _).mp hx)
    have h : x+blockMask d i x=0 := O.val.injective (by simpa using hz)
    apply (mem_supportSpace _ _).mpr
    intro v hv
    have hv':v.1≠i := by simpa using hv
    have hh := congrFun h v
    simpa [blockMask_apply,hv'] using hh
  · intro hx
    apply (mem_test _ _ _).mpr
    intro v
    rw [blockMask_eq_self hx]
    have h : x+x=0 := by ext w; exact zmod2_add_self _
    simp [h]

def changed (m : Setting (Site d)) (i : Fin 3) : Finset (Site d) :=
  univ.filter (fun v=>m v≠i)

@[simp] theorem mem_changed (m:Setting (Site d)) (i:Fin 3) (v:Site d) :
    v∈changed m i ↔ m v≠i := by simp [changed]

theorem test_of_block_zeros (O:DotIso (Site d)) (m:Setting (Site d)) (i:Fin 3)
    (x:Vec (Site d)) (hx:x∈blockSpace d i) (hz:∀ v∈changed m i,O.val x v=0) :
    x∈test O m := by
  apply (mem_test _ _ _).mpr
  intro v
  by_cases h:m v=i
  · rw [h,blockMask_eq_self hx]
    have hh:x+x=0:=by ext w;exact zmod2_add_self _
    simp [hh]
  · rw [blockMask_eq_zero (Ne.symm h) hx,add_zero]
    exact hz v (by simpa)

end
end QuantumCover
