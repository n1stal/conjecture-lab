module
public import FullDimSimplex
@[expose] public section
set_option linter.unusedSimpArgs false
open Set Matrix Module Finset MeasureTheory Filter Topology
namespace EhrhartCluster
variable {d:ℕ}
def normCube (d:ℕ):Set (Fin d→ℝ):=Set.Icc (fun _=>-1) (fun _=>1)
theorem normCube_compact (d:ℕ):IsCompact (normCube d):=isCompact_Icc
theorem normCube_convex (d:ℕ):Convex ℝ (normCube d):=convex_Icc _ _
def NormalFrame (S:Finset (ZVec d))(A:Matrix (Fin d) (Fin d) ℤ)(U:Set (Fin d→ℝ)):Prop:=
  A.det≠0 ∧ U.Finite ∧ U⊆normCube d ∧ refVertices d⊆U ∧
  (∀x∈U,reduceTor x∈annihilator (rowLattice A)) ∧ transformedBody A (convexHull ℝ U)=vertexHull S
theorem normalize_vertices (S:Finset (ZVec d))(hz:0∈S)(h:0<volume.real (vertexHull S)):
    ∃A U,NormalFrame S A U:=by
  classical
  obtain ⟨t,tm⟩:=positive_hull_has_columns S h
  obtain ⟨v,dn,mc⟩:=maximal_simplex_cube S t tm
  let A:=columns (fun i=>(v i).val)
  let e:=realMatrixEquiv A dn
  let W:=fun z:ZVec d=>e.symm (castPoint z)
  let U:=W '' (S:Set (ZVec d))
  refine ⟨A,U,dn,S.finite_toSet.image _,?_,?_,?_,?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    obtain ⟨cm,bd⟩:=mc z hz
    have d0:(A.det:ℝ)≠0:=by exact_mod_cast dn
    have eq:W z=(A.det:ℝ)⁻¹ • castPoint (cramer A z):=by
      apply e.injective
      rw [show e (W z)=castPoint z from e.apply_symm_apply _,map_smul]
      have C:e (castPoint (cramer A z))=(A.det:ℝ) • castPoint z:=by
        rw [show e (castPoint (cramer A z))=(A.map Int.cast)*ᵥcastPoint (cramer A z) from rfl,←cast_mulVec,cm]
        funext i;change ((A.det*z i:ℤ):ℝ)=_;simp [castPoint]
      rw [C,inv_smul_smul₀ d0]
    rw [eq]
    constructor <;> intro i
    · have h: -(1:ℝ)≤((cramer A z i:ℤ):ℝ)/(A.det:ℝ):=(abs_le.mp (bd i)).1
      simpa only [div_eq_mul_inv,mul_comm,Pi.smul_apply,smul_eq_mul,castPoint] using h
    · have h: ((cramer A z i:ℤ):ℝ)/(A.det:ℝ)≤1:=(abs_le.mp (bd i)).2
      simpa only [div_eq_mul_inv,mul_comm,Pi.smul_apply,smul_eq_mul,castPoint] using h
  · intro x hx
    rcases hx with h0|⟨i,rfl⟩
    · exact ⟨0,hz,by rw [show W 0=0 by change e.symm (castPoint 0)=0;rw [show castPoint (0:ZVec d)=0 by funext j;change ((0:ℤ):ℝ)=0;norm_num,map_zero]];exact h0.symm⟩
    · refine ⟨(v i).val,(v i).property,e.symm_apply_eq.mpr ?_⟩
      change castPoint _=(A.map Int.cast)*ᵥPi.single i (1:ℝ)
      simp [Matrix.mulVec_single,A,columns,castPoint];rfl
  · rintro _ ⟨z,hz,rfl⟩
    exact (inverse_lattice_mem A (W z)).mpr ⟨z,e.apply_symm_apply _⟩
  · change (A.map Int.cast).toLin' '' convexHull ℝ U=_
    rw [LinearMap.image_convexHull]
    change convexHull ℝ (e '' (W '' (S:Set (ZVec d))))=vertexHull S
    rw [Set.image_image,show (fun x=>e (W x))=castPoint from funext (fun z=>e.apply_symm_apply _)]
    rfl
#print axioms normalize_vertices
end EhrhartCluster
