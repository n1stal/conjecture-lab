module
public import PhysicalLattice
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
@[expose] public section
open Finset Set Matrix
namespace EhrhartCluster
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
def reduceTor (y:ι→ℝ):UnitAddTorus ι:=fun i=>(y i:UnitAddCircle)
def transformedBody (A:Matrix ι ι ℤ)(C:Set (ι→ℝ)):Set (ι→ℝ):=(A.map Int.cast).mulVec '' C
def latticePoints (S:Set (ι→ℝ)):= {z:ι→ℤ // (fun i=>(z i:ℝ))∈S}
def gridPoints (A:Matrix ι ι ℤ)(C:Set (ι→ℝ)):= {x:annihilator (rowLattice A) // x.val∈reduceTor '' C}
/-- If the normalized body fits strictly in one period, counting physical
integer vectors is exactly counting its arithmetic torus classes, not an
approximation, even at the boundary. -/
noncomputable def pointsGridEquiv (A:Matrix ι ι ℤ)(hn:A.det≠0)(C:Set (ι→ℝ))
    (a:ι→ℝ)(box:∀y∈C,∀i,y i∈Ico (a i) (a i+1)):
    latticePoints (transformedBody A C) ≃ gridPoints A C:=by
  classical
  let B:=A.map (Int.cast:ℤ→ℝ)
  have binj:Function.Injective B.mulVec:=by
    apply Matrix.mulVec_injective_of_det_ne_zero
    have e:B.det=(A.det:ℝ):=by
      change ((Int.castRingHom ℝ).mapMatrix A).det=_
      exact (RingHom.map_det _ _).symm
    rw [e];exact_mod_cast hn
  let X:={y:ι→ℝ // y∈C∧reduceTor y∈annihilator (rowLattice A)}
  have yint(y:X):∃z:ι→ℤ,B *ᵥ y.val=fun i=>(z i:ℝ):=(inverse_lattice_mem A y.val).mp y.property.2
  let f:X→latticePoints (transformedBody A C):=fun y=>⟨(yint y).choose,
    ⟨y.val,y.property.1,(yint y).choose_spec⟩⟩
  have bf:Function.Bijective f:=by
    constructor
    · intro x y he
      apply Subtype.ext
      apply binj
      rw [(yint x).choose_spec,(yint y).choose_spec]
      exact congrArg (fun z:ι→ℤ=>fun i=>(z i:ℝ)) (congrArg Subtype.val he)
    · intro z
      obtain ⟨y,hy,he⟩:=z.property
      let x:X:=⟨y,hy,(inverse_lattice_mem A y).mpr ⟨z.val,he⟩⟩
      refine ⟨x,Subtype.ext (funext fun i=>?_)⟩
      have hh:((yint x).choose i:ℝ)=(z.val i:ℝ):=(congrFun (yint x).choose_spec i).symm.trans (congrFun he i)
      exact_mod_cast hh
  let g:X→gridPoints A C:=fun y=>⟨⟨reduceTor y.val,y.property.2⟩,⟨y.val,y.property.1,rfl⟩⟩
  have bg:Function.Bijective g:=by
    constructor
    · intro x y h
      apply Subtype.ext
      funext i
      exact AddCircle.injOn_coe_Ico 1 (a i) (box x.val x.property.1 i)
        (box y.val y.property.1 i) (congrArg (fun t:gridPoints A C=>t.val.val i) h)
    · intro z
      obtain ⟨y,hy,he⟩:=z.property
      refine ⟨⟨y,hy,he ▸ z.val.property⟩,?_⟩
      exact Subtype.ext (Subtype.ext he)
  exact (Equiv.ofBijective f bf).symm.trans (Equiv.ofBijective g bg)
theorem lattice_count_eq_grid (A:Matrix ι ι ℤ)(hn:A.det≠0)(C:Set (ι→ℝ))
    (a:ι→ℝ)(box:∀y∈C,∀i,y i∈Ico (a i) (a i+1)):
    Nat.card (latticePoints (transformedBody A C))=Nat.card (gridPoints A C):=
  Nat.card_congr (pointsGridEquiv A hn C a box)
#print axioms lattice_count_eq_grid
end EhrhartCluster
