module
public import QubitPhysicalBoundary
public import LocalContact
public import D5.S3.Resource.SeparableConeClosed
public import Mathlib.Analysis.Convex.Cone.InnerDual

@[expose] public section
open Matrix Finset Filter PPTBoundary
open scoped Topology ComplexOrder BigOperators Kronecker ComplexConjugate Matrix.Norms.Elementwise RealInnerProductSpace
namespace QubitCollar
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 600000
variable {A B K:Type*}[Fintype A][Fintype B][Fintype K][DecidableEq A][DecidableEq B][DecidableEq K]

/-- Equivalence with the public finite PSD-product cone used in the attributed
Omega Institute formal development (Apache-2.0, revision 421806efbc64). -/
theorem finite_cone_iff {m n:ℕ} (X:Matrix (Fin m×Fin n) (Fin m×Fin n) ℂ):
    Separable X↔D5.S3.Resource.CompositeCones.separableCone X:=by
  refine ⟨?_,mixedProducts_imp_separable⟩
  rintro ⟨N,w,x,y,hw,rfl⟩
  refine ⟨N,fun i=>w i • vecMulVec (x i) (star (x i)),fun i=>vecMulVec (y i) (star (y i)),?_,?_⟩
  · intro i;exact ⟨(Matrix.posSemidef_vecMulVec_self_star (x i)).smul (hw i),Matrix.posSemidef_vecMulVec_self_star (y i)⟩
  · simp only [local_ray,Matrix.smul_kronecker]

theorem sep_zero :Separable (0:Matrix (A×B) (A×B) ℂ):=by
  refine ⟨0,fun i=>Fin.elim0 i,fun i=>Fin.elim0 i,fun i=>Fin.elim0 i,?_ ,?_⟩
  · intro i;exact Fin.elim0 i
  · simp

theorem separable_closed: IsClosed {X:Matrix (A×B) (A×B) ℂ|Separable X}:=by
  let f:Fin (Fintype.card A)≃A:=(Fintype.equivFin A).symm
  let g:Fin (Fintype.card B)≃B:=(Fintype.equivFin B).symm
  let P:Matrix (A×B) (A×B) ℂ→Matrix ((Fin (Fintype.card A))×Fin (Fintype.card B)) ((Fin (Fintype.card A))×Fin (Fintype.card B)) ℂ:=localPull f g
  have cp:Continuous P:=by
    apply continuous_matrix
    intro i j
    exact (continuous_apply (Prod.map (⇑f) (⇑g) j)).comp (continuous_apply (Prod.map (⇑f) (⇑g) i))
  have hc:=D5.S3.Resource.SeparableConeClosed.isClosed_separableCone (m:=Fintype.card A) (n:=Fintype.card B)
  convert hc.preimage cp using 1
  ext X;exact (localReindex_sep_iff f g X).symm.trans (finite_cone_iff _)

-- Entry Hilbert coordinates are adapted from the attributed Omega Institute
-- SeparableConeResidualWitness.lean. The usual matrix topology is unchanged.
def entryLin :Matrix K K ℂ≃ₗ[ℝ]((K×K)→ℂ) where
  toFun X ij:=X ij.1 ij.2
  invFun x i j:=x (i,j)
  left_inv _:=rfl
  right_inv _:=rfl
  map_add' _ _:=rfl
  map_smul' _ _:=rfl

def entry :Matrix K K ℂ≃L[ℝ]EuclideanSpace ℂ (K×K):=
  entryLin.toContinuousLinearEquiv.trans
    (((EuclideanSpace.equiv _ _).toLinearEquiv.restrictScalars ℝ).toContinuousLinearEquiv).symm
@[simp] theorem entry_apply (X:Matrix K K ℂ) (i j:K): entry X (i,j)=X i j:=rfl

abbrev faceHilb (F:Submodule ℝ (Matrix (A×B) (A×B) ℂ)) :=
  F.map (entry (K:=A×B)).toLinearEquiv.toLinearMap
def sepFace (F:Submodule ℝ (Matrix (A×B) (A×B) ℂ)):ProperCone ℝ (faceHilb F) where
  carrier:={x|Separable ((entry (K:=A×B)).symm x.val)}
  zero_mem':=by simp;exact sep_zero
  add_mem':=by
    intro x y hx hy
    change Separable ((entry (K:=A×B)).symm (x.val+y.val))
    simpa only [map_add] using two_sep_add hx hy
  smul_mem':=by
    intro r x hx
    change Separable ((entry (K:=A×B)).symm ((r:ℝ) •x.val))
    rw [map_smul];exact sep_smul (r:ℝ) r.property hx
  isClosed':=by
    exact separable_closed.preimage ((entry (K:=A×B)).symm.continuous.comp continuous_subtype_val)

def entryTest (W:Matrix K K ℂ):Matrix K K ℂ→ₗ[ℝ]ℝ where
  toFun Y:=inner ℝ (entry Y) (entry W)
  map_add' X Y:=by simp [inner_add_left]
  map_smul' c X:=by simp [real_inner_smul_left]
theorem entryTest_self (W:Matrix K K ℂ):entryTest W W=‖entry W‖^2:=by
  exact real_inner_self_eq_norm_sq (entry W)
theorem entryTest_cont :Continuous (fun z:Matrix K K ℂ×Matrix K K ℂ=>entryTest z.1 z.2):=by
  change Continuous (fun z:Matrix K K ℂ×Matrix K K ℂ => inner ℝ (entry z.2) (entry z.1))
  exact continuous_inner.comp (((entry (K:=K)).continuous.comp continuous_snd).prodMk ((entry (K:=K)).continuous.comp continuous_fst))

/-- Separation inside the actual moving face, not the ambient entanglement
cone alone; the separator has unit Hilbert–Schmidt norm in the original matrix
coordinates. No assumption about the dimension or orientation of the face. -/
theorem normalized_face_separator (F:Submodule ℝ (Matrix (A×B) (A×B) ℂ))
    {X:Matrix (A×B) (A×B) ℂ} (hx:X∈F) (he:¬Separable X):
    ∃W:Matrix (A×B) (A×B) ℂ,W∈F∧‖entry W‖=1∧
      (∀Y∈F,Separable Y→0≤entryTest W Y) ∧entryTest W X<0:=by
  let Z:faceHilb F:=⟨entry X,Submodule.mem_map.mpr ⟨X,hx,rfl⟩⟩
  have hZ:Z∉sepFace F:=by intro h;apply he;simpa [sepFace,Z] using h
  obtain ⟨w,hw,hneg⟩:=ProperCone.hyperplane_separation' (E:=↥(faceHilb F)) (x₀:=Z) (sepFace F) hZ
  have hn:0<‖w‖:=by
    by_contra! h
    have hz:w=0:=norm_eq_zero.mp (le_antisymm h (norm_nonneg _))
    simp [hz] at hneg
  let W0:Matrix (A×B) (A×B) ℂ:=entry.symm w.val
  have wF:W0∈F:=by
    obtain ⟨Y,hY,h⟩:=Submodule.mem_map.mp w.property
    have eq:W0=Y:=by dsimp [W0];rw [←h];exact entry.symm_apply_apply Y
    exact eq ▸ hY
  let d:ℝ:=‖w‖⁻¹
  have hd:0<d:=inv_pos.mpr hn
  let W:=d •W0
  have Wn:‖entry W‖=1:=by
    have hW:entry W=d •w.val:=by simp [W,W0]
    rw [hW,norm_smul,Real.norm_eq_abs,abs_of_pos hd]
    change ‖w‖⁻¹*‖w‖=1
    exact inv_mul_cancel₀ hn.ne'
  refine ⟨W,F.smul_mem d wF,Wn,?_,?_⟩
  · intro Y hY hs
    let e:faceHilb F:=⟨entry Y,Submodule.mem_map.mpr ⟨Y,hY,rfl⟩⟩
    have p:=hw e (by simpa [sepFace,e] using hs)
    have eq:entryTest W Y=d*inner ℝ e w:=by
      change inner ℝ (entry Y) (entry (d •W0))=_
      rw [map_smul,real_inner_smul_right]
      rw [show entry W0=w.val by simp [W0]]
      rfl
    rw [eq];exact mul_nonneg hd.le p
  · have eq:entryTest W X=d*inner ℝ Z w:=by
      change inner ℝ (entry X) (entry (d • W0))=_
      rw [map_smul,real_inner_smul_right,show entry W0=w.val by simp [W0]]
      rfl
    rw [eq];exact mul_neg_of_pos_of_neg hd hneg
#print axioms separable_closed
#print axioms normalized_face_separator
end
end QubitCollar
