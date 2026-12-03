module
public import QubitEllipsoid

@[expose] public section
open Matrix Complex Finset PPTBoundary
open scoped ComplexConjugate ComplexOrder BigOperators
namespace QubitCollar
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
variable {J:Type*} [Fintype J] [DecidableEq J]
def vstack {a b n:Type*} (X:Matrix a n ℂ) (Y:Matrix b n ℂ):Matrix (a⊕b) n ℂ:=Sum.elim X Y
theorem block_vstack {a b c d n:Type*}[Fintype c] [Fintype d]
   (A:Matrix a c ℂ) (B:Matrix a d ℂ) (C:Matrix b c ℂ) (D:Matrix b d ℂ)
   (X:Matrix c n ℂ) (Y:Matrix d n ℂ):
   fromBlocks A B C D * vstack X Y=vstack (A*X+B*Y) (C*X+D*Y):=by
  ext (i|i) j <;> rw [Matrix.mul_apply,Fintype.sum_sum_type] <;> rfl
@[simp] theorem vstack_zero {a b n:Type*}:vstack (0:Matrix a n ℂ) (0:Matrix b n ℂ)=0:=by ext (i|i) j<;>rfl
theorem neg_vstack {a b n:Type*} (A:Matrix a n ℂ) (B:Matrix b n ℂ):
    -vstack A B=vstack (-A) (-B):=by ext (i|i) j<;>rfl

def pairCol (X Y:Matrix J Unit ℂ) : Matrix (Fin 2×J) Unit ℂ:=(vstack X Y).submatrix (qEquiv J) id
theorem qm_kernel (A B:Matrix J J ℂ) (v w:Matrix J Unit ℂ) (h:(A-B*Bᴴ)*v=0) (hw:-(Bᴴ*v)=w):
    qm A B * pairCol v w=0:=by
  rw [qm,pairCol,submatrix_mul_equiv, block_vstack,←hw,Matrix.one_mul]
  have h1:A*v+B*(-(Bᴴ*v))=0:=by
    rw [Matrix.sub_mul,Matrix.mul_assoc] at h
    simpa [sub_eq_add_neg] using h
  rw [h1,add_neg_cancel,vstack_zero];rfl

def kBase (J:Type*) : Matrix (Unit⊕J) Unit ℂ:=vstack 1 0
def kQ (A:Matrix J Unit ℂ) (t:ℝ):Matrix (Fin 2×(Unit⊕J)) Unit ℂ:=
  pairCol (kBase J) (vstack 0 ((t:ℂ) • A))
def kR (A S C:Matrix J Unit ℂ) (T:Matrix J J ℂ) (t:ℝ):Matrix (Fin 2×(Unit⊕J)) Unit ℂ:=
  pairCol (vstack 1 ((t:ℂ) • C)) (vstack ((t:ℂ)^2 • (Aᴴ*C)) ((t:ℂ) • (S-T*C)))
theorem physical_first_kernel (A S:Matrix J Unit ℂ) (T D:Matrix J J ℂ) (t:ℝ)
    (hA:Aᴴ*A=1):
    qm (aMat A T D t) (bMat A S T t) * kQ A t=0:=by
  apply qm_kernel
  · rw [schur_plus _ _ _ _ _ hA,kBase,block_vstack];simp
  · simp [bMat,kBase,fromBlocks_conjTranspose,block_vstack,neg_vstack]
theorem physical_second_kernel (A S C:Matrix J Unit ℂ) (T D:Matrix J J ℂ) (t:ℝ)
    (hC:Kmat A T D t*C=Hmat A S T) (hSat:1-Sᴴ*S=(Hmat A S T)ᴴ*C) :
    HildebrandPhysical.pt (qm (aMat A T D t) (bMat A S T t)) * kR A S C T t=0:=by
  rw [pt_qm];apply qm_kernel
  · rw [conjTranspose_conjTranspose,schur_minus]
    change fromBlocks ((t:ℂ)^2 • (1-Sᴴ*S)) (-((t:ℂ) • (Aᴴ*Tᴴ-Sᴴ*T)))
      (-((t:ℂ) • Hmat A S T)) (Kmat A T D t) * vstack 1 ((t:ℂ) • C)=0
    rw [block_vstack]
    have hp:(Hmat A S T)ᴴ=Aᴴ*Tᴴ-Sᴴ*T:=by simp [Hmat]
    rw [←hp,hSat]
    simp [smul_mul_assoc,mul_smul_comm,smul_smul,pow_two,hC,←Complex.ofReal_mul]
  · rw [conjTranspose_conjTranspose]
    simp [bMat,block_vstack,neg_vstack,smul_mul_assoc,mul_smul_comm,smul_smul,smul_sub,pow_two,←Complex.ofReal_mul,sub_eq_add_neg,add_comm]
#print axioms physical_first_kernel
#print axioms physical_second_kernel
end
end QubitCollar
