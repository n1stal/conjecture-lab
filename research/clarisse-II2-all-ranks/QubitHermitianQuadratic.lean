module
public import QubitEllipsoid

@[expose] public section
open Matrix Complex Finset PPTBoundary
open scoped BigOperators ComplexConjugate ComplexOrder
namespace QubitCollar
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
variable {J:Type*}[Fintype J][DecidableEq J]
theorem expand_quad (P Q V:Matrix J Unit ℂ) (K:Matrix J J ℂ) (y:ℝ):
   1-(y •V)ᴴ*(y •V)-(P-y •Q)ᴴ*K*(P-y •Q)
    =(1-Pᴴ*K*P) + y •(Pᴴ*K*Q+Qᴴ*K*P) - y^2 •(Vᴴ*V+Qᴴ*K*Q):=by
   simp only [conjTranspose_smul,star_trivial,conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,
     Matrix.mul_smul,smul_smul,smul_add,pow_two,smul_sub]
   abel
def qcA (V Q:Matrix J Unit ℂ) (K:Matrix J J ℂ):ℝ:=((Vᴴ*V+Qᴴ*K*Q) () ()).re
def qcB (P Q:Matrix J Unit ℂ) (K:Matrix J J ℂ):ℝ:=-((Pᴴ*K*Q+Qᴴ*K*P) () ()).re
def qcC (P:Matrix J Unit ℂ) (K:Matrix J J ℂ):ℝ:=((Pᴴ*K*P) () ()).re-1
theorem defect_radial_exact (a v:Matrix J Unit ℂ) (T D:Matrix J J ℂ) (t y:ℝ):
  -((defect a (y •v) T D t) () ()).re =
    qcA v (Tᴴ*v) (Kmat a T D t)⁻¹*y^2+qcB (T*a) (Tᴴ*v) (Kmat a T D t)⁻¹*y+qcC (T*a) (Kmat a T D t)⁻¹ :=by
  have h:Hmat a (y •v) T=T*a-y •(Tᴴ*v):=by simp [Hmat,Matrix.mul_smul]
  unfold defect
  rw [h,expand_quad]
  simp [qcA,qcB,qcC,Matrix.smul_apply,Complex.real_smul,←Complex.ofReal_pow];ring
theorem quadratic_le_for_PPT (a v:Matrix J Unit ℂ) (T D:Matrix J J ℂ) (t y:ℝ)
    (ht:t≠0) (ha:aᴴ*a=1) (hK:(Kmat a T D t).PosDef)[Invertible (Kmat a T D t)]
    (hP: (qm (aMat a T D t) (bMat a (y •v) T t)).PosSemidef ∧
      (HildebrandPhysical.pt (qm (aMat a T D t) (bMat a (y •v) T t))).PosSemidef):
   qcA v (Tᴴ*v) (Kmat a T D t)⁻¹*y^2+qcB (T*a) (Tᴴ*v) (Kmat a T D t)⁻¹*y+qcC (T*a) (Kmat a T D t)⁻¹≤0:=by
  rw [←defect_radial_exact];apply neg_nonpos.mpr
  have h:=((physical_ellipsoid_PPT_iff a (y •v) T D t ha hK).mp hP).2.diag_nonneg (i:=())
  have hr:=Complex.nonneg_iff.mp h
  have x:(t^2)*((defect a (y •v) T D t) () ()).re ≥0:=by simpa [Matrix.smul_apply,Complex.mul_re,←Complex.ofReal_pow] using hr.1
  exact nonneg_of_mul_nonneg_right x (sq_pos_of_ne_zero ht)
#print axioms quadratic_le_for_PPT
end
end QubitCollar
