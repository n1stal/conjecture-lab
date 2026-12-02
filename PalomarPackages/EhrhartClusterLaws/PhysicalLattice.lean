module
public import LatticeHaarLimit
public import MaxSimplexCube
@[expose] public section
open Finset Set Matrix MeasureTheory Filter
open scoped Topology
namespace EhrhartCluster
variable {ι:Type*} [Fintype ι]
def rowLattice (A:Matrix ι ι ℤ):Submodule ℤ (ι→ℤ):=Submodule.span ℤ (range fun i=>A i)
theorem mem_ann_rows (A:Matrix ι ι ℤ)(x:UnitAddTorus ι):
    x∈annihilator (rowLattice A) ↔ ∀i,dotCircle (A i) x=0:=by
  constructor
  · intro h i
    exact h (A i) (Submodule.subset_span ⟨i,rfl⟩)
  · intro h w hw
    induction hw using Submodule.span_induction with
    | mem a ha=>obtain ⟨i,rfl⟩:=ha;exact h i
    | zero=>simp [dotCircle]
    | add a b _ _ ha hb=>simpa only [dotCircle,Pi.add_apply,add_smul,sum_add_distrib] using
        (show dotCircle a x+dotCircle b x=0 by rw [ha,hb,add_zero])
    | smul a v _ hv=>
      change (∑i,(a*(v i)) • x i)=0
      simp_rw [mul_smul]
      rw [←Finset.smul_sum,show (∑i,v i • x i)=0 from hv,smul_zero]
/-- The arithmetic subgroup really is the physical inverse-matrix lattice
modulo the ambient integer lattice. -/
theorem inverse_lattice_mem (A:Matrix ι ι ℤ)(y:ι→ℝ):
    (fun i=>(y i:UnitAddCircle))∈annihilator (rowLattice A) ↔
      ∃z:ι→ℤ,((A.map Int.cast)*ᵥy)=fun i=>(z i:ℝ):=by
  rw [mem_ann_rows]
  have F(i:ι):dotCircle (A i) (fun j=>(y j:UnitAddCircle))=
      ((((A.map Int.cast)*ᵥy) i:ℝ):UnitAddCircle):=by
    let f:ℝ→+UnitAddCircle:=QuotientAddGroup.mk' (AddSubgroup.zmultiples (1:ℝ))
    change (∑j,A i j • f (y j))=f (∑j,(A i j:ℝ)*y j)
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _=>by rw [←map_zsmul,zsmul_eq_mul]
  simp_rw [F,AddCircle.coe_eq_zero_iff,zsmul_eq_mul,mul_one]
  constructor
  · rintro h
    choose z hz using h
    exact ⟨z,funext fun i=>(hz i).symm⟩
  · rintro ⟨z,h⟩ i
    exact ⟨z i,(congrFun h i).symm⟩
/-- Each standard coordinate character multiplied by the determinant is in
the row lattice, via the adjugate. -/
theorem det_row_mem [DecidableEq ι] (A:Matrix ι ι ℤ)(i:ι):
    A.det • Pi.single i (1:ℤ)∈rowLattice A:=by
  have E:(∑j,A.adjugate i j • A j)=A.det • Pi.single i (1:ℤ):=by
    ext k
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    have h:=congrFun (congrFun (adjugate_mul A) i) k
    simpa [Matrix.mul_apply,Matrix.one_apply,Pi.single_apply,eq_comm] using h
  rw [←E]
  exact (rowLattice A).sum_mem fun j _=>(rowLattice A).smul_mem _ (Submodule.subset_span ⟨j,rfl⟩)
/-- The normalized grid has finitely many classes for every full-rank
integer simplex, an actual torsion bound, not an extra finiteness hypothesis. -/
theorem ann_row_finite [DecidableEq ι](A:Matrix ι ι ℤ)(hn:A.det≠0):
    Finite (annihilator (rowLattice A)):=by
  classical
  let T:={x:UnitAddCircle | A.det.natAbs • x=0}
  have ft:T.Finite:=AddCircle.finite_torsion 1 (Int.natAbs_pos.mpr hn)
  let _:Finite (↥T):=ft.to_subtype
  have tors (x:annihilator (rowLattice A))(i:ι):x.val i∈T:=by
    have h:=x.property (A.det • Pi.single i 1) (det_row_mem A i)
    change A.det.natAbs • x.val i=0
    rw [natAbs_nsmul_eq_zero]
    simpa [dotCircle,Pi.single_apply,Pi.smul_apply,Finset.sum_ite_eq',eq_comm] using h
  exact Finite.of_injective (fun x:annihilator (rowLattice A)=>fun i:ι=>(⟨x.val i,tors x i⟩:T))
    (fun x y eq=>Subtype.ext (funext fun i=>congrArg Subtype.val (congrFun eq i)))
#print axioms inverse_lattice_mem
#print axioms ann_row_finite
end EhrhartCluster
