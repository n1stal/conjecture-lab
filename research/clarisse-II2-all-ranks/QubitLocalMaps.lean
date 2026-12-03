module
public import QubitReservoir

@[expose] public section
open Matrix Finset Complex PPTBoundary
open scoped ComplexConjugate ComplexOrder BigOperators
namespace QubitCollar
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {A B C J:Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype J]
   [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq J]
def bobPull (f:C→B) (X:Matrix (A×B) (A×B) ℂ):Matrix (A×C) (A×C) ℂ:=X.submatrix (fun x=>(x.1,f x.2)) (fun x=>(x.1,f x.2))
theorem bobPull_pt (f:C→B) (X:Matrix (A×B) (A×B) ℂ):
    HildebrandPhysical.pt (bobPull f X)=bobPull f (HildebrandPhysical.pt X):=rfl
theorem bobPull_psd (f:C→B) {X:Matrix (A×B) (A×B) ℂ} (hx:X.PosSemidef):
    (bobPull f X).PosSemidef:=hx.submatrix _
theorem bobPull_sep (f:C→B) {X:Matrix (A×B) (A×B) ℂ} (hx:Separable X):Separable (bobPull f X):=by
  obtain ⟨N,w,x,y,hw,h⟩:=hx
  refine ⟨N,w,x,fun i j=>y i (f j),hw,?_⟩
  ext i j
  simp only [bobPull,submatrix_apply,h,Matrix.sum_apply,Matrix.smul_apply,prodRay,prodKet,
    vecMulVec,Matrix.of_apply,Pi.star_apply]
def localPull (f:J→A) (g:C→B) (X:Matrix (A×B) (A×B) ℂ):Matrix (J×C) (J×C) ℂ:=
  X.submatrix (Prod.map f g) (Prod.map f g)
theorem localPull_sep (f:J→A) (g:C→B) {X:Matrix (A×B) (A×B) ℂ} (hx:Separable X):Separable (localPull f g X):=by
  obtain ⟨N,w,x,y,hw,h⟩:=hx
  refine ⟨N,w,fun i j=>x i (f j),fun i j=>y i (g j),hw,?_⟩
  ext i j
  simp only [localPull,submatrix_apply,h,Matrix.sum_apply,Matrix.smul_apply,prodRay,prodKet,
    vecMulVec,Matrix.of_apply,Pi.star_apply,Prod.map]
theorem localReindex_sep_iff (f:J≃A) (g:C≃B) (X:Matrix (A×B) (A×B) ℂ):
    Separable (localPull f g X) ↔ Separable X:=by
  constructor
  · intro h
    have p:=localPull_sep f.symm g.symm h
    convert p using 1
    ext i j;simp [localPull,Prod.map]
  · exact localPull_sep f g

theorem eFrob_reindex {X:Matrix A A ℂ} (e:J≃A):
   eFrob (X.submatrix e e)=eFrob X:=by
   unfold eFrob;simp only [submatrix_apply]
   conv_rhs => rw [←e.sum_comp (fun i=>∑j,‖X i j‖^2)]
   apply sum_congr rfl;intro i _;exact e.sum_comp (fun j=>‖X (e i) j‖^2)
theorem arbitrary_unit_ball {X:Matrix (A×B) (A×B) ℂ} (hx:X.IsHermitian) (hf:eFrob (X-1)≤1):Separable X:=by
   let f:= (Fintype.equivFin A).symm
   let g:= (Fintype.equivFin B).symm
   let e:=Equiv.prodCongr f g
   apply (localReindex_sep_iff f g X).1
   apply separable_hermitian_unit_ball (hx.submatrix e)
   have h1:(1:Matrix (A×B) (A×B) ℂ).submatrix e e=1:=Matrix.submatrix_one_equiv e
   change eFrob (X.submatrix e e-1)≤1
   rw [←h1];change eFrob ((X-1).submatrix e e)≤1;rw [eFrob_reindex]
   exact hf

def bobExtend (S:Finset B) (X:Matrix (A×(↑S:Set B)) (A×(↑S:Set B)) ℂ):Matrix (A×B) (A×B) ℂ:=
   fun i j=>if hi:i.2∈S then if hj:j.2∈S then X (i.1,⟨i.2,hi⟩) (j.1,⟨j.2,hj⟩) else 0 else 0
theorem bobExtend_sep (S:Finset B) (X:Matrix (A×(↑S:Set B)) (A×(↑S:Set B)) ℂ) (h:Separable X):Separable (bobExtend S X):=by
  obtain ⟨N,w,x,y,hw,hx⟩:=h
  refine ⟨N,w,x,fun i b=>if h:b∈S then y i ⟨b,h⟩ else 0,hw,?_⟩
  ext ⟨i,p⟩ ⟨j,q⟩
  by_cases hp:p∈S <;> by_cases hq:q∈S <;>
    simp [bobExtend,hp,hq,hx,prodRay,prodKet,vecMulVec]
#print axioms arbitrary_unit_ball
#print axioms bobExtend_sep
end
end QubitCollar
