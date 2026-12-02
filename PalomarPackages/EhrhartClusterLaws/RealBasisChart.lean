module
public import LayerJacobian
@[expose] public section
open Set Matrix Module Finset MeasureTheory
namespace EhrhartCluster
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
noncomputable def basisMatrix (b:Basis ι ℤ (ι→ℤ)):Matrix ι ι ℤ:=fun i j=>b i j
theorem basis_det_one (b:Basis ι ℤ (ι→ℤ)):(basisMatrix b).det.natAbs=1:=by
  let e:=Pi.basisFun ℤ ι
  have E:basisMatrix b=(e.toMatrix b).transpose:=by
    ext i j;simp [e,basisMatrix,Basis.toMatrix_apply,Pi.basisFun_repr]
  rw [E,Matrix.det_transpose]
  have F:=congrArg Matrix.det (e.toMatrix_mul_toMatrix_flip b)
  rw [Matrix.det_mul,Matrix.det_one] at F
  have G:=congrArg Int.natAbs F
  rw [Int.natAbs_mul,Int.natAbs_one] at G
  exact Nat.eq_one_of_mul_eq_one_right G
theorem basisMatrix_nonsing (b:Basis ι ℤ (ι→ℤ)):(basisMatrix b).det≠0:=by
    have H:=basis_det_one b
    intro e;simp [e] at H
noncomputable def realBasisChart (b:Basis ι ℤ (ι→ℤ)):(ι→ℝ)≃ₗ[ℝ](ι→ℝ):=
  realMatrixEquiv (basisMatrix b) (basisMatrix_nonsing b)
theorem real_basis_volume (b:Basis ι ℤ (ι→ℤ))(S:Set (ι→ℝ)):
    volume.real (realBasisChart b '' S)=volume.real S:=by
  have v:=physical_real_volume (basisMatrix b) (basisMatrix_nonsing b) S
  rw [torus_card_det _ (basisMatrix_nonsing b),basis_det_one,Nat.cast_one,one_mul] at v
  exact v
theorem real_basis_reduce (b:Basis ι ℤ (ι→ℤ))(x:ι→ℝ):
    reduceTor (realBasisChart b x)=torBasisEquiv b (reduceTor x):=by
  ext1 i
  let f:ℝ→+UnitAddCircle:=QuotientAddGroup.mk' (AddSubgroup.zmultiples (1:ℝ))
  change f (∑j,(b i j:ℝ)*x j)=∑j,b i j • f (x j)
  rw [map_sum]
  exact sum_congr rfl fun j _=>by rw [←map_zsmul,zsmul_eq_mul]
variable {M:Submodule ℤ (ι→ℤ)}{r:ℕ}
theorem base_phys_integral (s:Basis.SmithNormalForm M ι r)(x:ι→ℝ)(h:reduceTor x∈annihilator M)(j:Fin r):
    ∃w:ℤ,(w:ℝ)=((s.a j).natAbs:ℝ)*realBasisChart s.bM x (s.f j):=by
  apply (tor_layer_real_iff _ _).mp
  have H:=((ann_basis_criterion s _).mp h) j
  rw [←real_basis_reduce] at H
  exact H
#print axioms base_phys_integral
#print axioms real_basis_volume
end EhrhartCluster
