module
public import PhysicalLattice
@[expose] public section
open Finset Set Module
namespace EhrhartCluster
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
/-- Each torus point is the coordinates of a ℤ-linear circle-valued functional. -/
def pairLinear (x:UnitAddTorus ι):(ι→ℤ)→ₗ[ℤ]UnitAddCircle where
  toFun w:=dotCircle w x
  map_add' a b:=by simp [dotCircle,add_smul,sum_add_distrib]
  map_smul' a b:=by change (∑i,(a*(b i)) • x i)=a • ∑i,b i • x i;simp_rw [mul_smul];rw [Finset.smul_sum]
noncomputable def basisSynthesis (b:Basis ι ℤ (ι→ℤ))(x:UnitAddTorus ι):(ι→ℤ)→ₗ[ℤ]UnitAddCircle:=b.constr ℤ x
theorem pair_coords (L:(ι→ℤ)→ₗ[ℤ]UnitAddCircle)(w:ι→ℤ):
    pairLinear (fun i=>L (Pi.basisFun ℤ ι i)) w=L w:=by
  change (∑i,w i • L (Pi.basisFun ℤ ι i))=L w
  have E:(∑i,w i • Pi.basisFun ℤ ι i)=w:=by simpa using (Pi.basisFun ℤ ι).sum_repr w
  simpa only [map_sum,map_smul] using congrArg L E
/-- The contragredient change of physical torus coordinates induced by a
unimodular change of the integer frequency basis. -/
noncomputable def torBasisEquiv (b:Basis ι ℤ (ι→ℤ)):UnitAddTorus ι≃+UnitAddTorus ι where
  toFun x:=fun i=>pairLinear x (b i)
  invFun y:=fun i=>basisSynthesis b y (Pi.basisFun ℤ ι i)
  left_inv x:=by
    have H:basisSynthesis b (fun i=>pairLinear x (b i))=pairLinear x:=by
      apply b.ext
      intro i
      simp [basisSynthesis]
    ext1 i
    change basisSynthesis b (fun j=>pairLinear x (b j)) (Pi.basisFun ℤ ι i)=_
    rw [H]
    simp [pairLinear,dotCircle,Pi.single_apply,Finset.sum_ite_eq']
  right_inv y:=by
    ext1 i
    change pairLinear (fun j=>basisSynthesis b y (Pi.basisFun ℤ ι j)) (b i)=y i
    rw [pair_coords]
    simp [basisSynthesis]
  map_add' x y:=by ext1 i;simp [pairLinear,dotCircle,smul_add,sum_add_distrib]
theorem torBasisContinuous (b:Basis ι ℤ (ι→ℤ)):Continuous (torBasisEquiv b):=by
  change Continuous (fun x:UnitAddTorus ι=>fun i=>∑j,b i j • x j)
  fun_prop
theorem torBasisInverseContinuous (b:Basis ι ℤ (ι→ℤ)):Continuous (torBasisEquiv b).symm:=by
  apply continuous_pi
  intro i
  change Continuous (fun y:UnitAddTorus ι=>basisSynthesis b y (Pi.basisFun ℤ ι i))
  have E(y:UnitAddTorus ι):
      basisSynthesis b y (Pi.basisFun ℤ ι i)=∑j,(b.repr (Pi.basisFun ℤ ι i) j) • y j:=by
    have h:=congrArg (basisSynthesis b y) (b.sum_repr (Pi.basisFun ℤ ι i))
    simpa only [map_sum,map_smul,basisSynthesis,Basis.constr_basis] using h.symm
  simp_rw [E];fun_prop
/-- The exact structure of the physical subgroup after the one fixed adapted
basis change: finitely many torsion layers times unrestricted torus coordinates. -/
theorem ann_basis_criterion {N:Submodule ℤ (ι→ℤ)}{r:ℕ}(s:Basis.SmithNormalForm N ι r)
    (x:UnitAddTorus ι):
    x∈annihilator N ↔ ∀j,s.a j • (torBasisEquiv s.bM x) (s.f j)=0:=by
  have id(j:Fin r):pairLinear x ((s.bN j:N):ι→ℤ)=s.a j • (torBasisEquiv s.bM x) (s.f j):=by
    rw [s.snf,map_smul];rfl
  constructor
  · intro hx j
    rw [←id]
    exact hx _ (s.bN j).property
  · intro h w hw
    let L:= (pairLinear x).comp N.subtype
    have H:L=0:=by
      apply s.bN.ext
      intro j
      change pairLinear x ((s.bN j:N):ι→ℤ)=0
      rw [id,h]
    have e:=LinearMap.congr_fun H (⟨w,hw⟩:N)
    exact e
omit [Fintype ι] [DecidableEq ι] in
theorem smith_coeff_ne_zero {N:Submodule ℤ (ι→ℤ)}{r:ℕ}(s:Basis.SmithNormalForm N ι r)
    (j:Fin r): s.a j≠0:=by
  intro h
  have E:=s.snf j
  rw [h,zero_smul] at E
  exact s.bN.ne_zero j (Subtype.ext E)
#print axioms ann_basis_criterion
end EhrhartCluster
