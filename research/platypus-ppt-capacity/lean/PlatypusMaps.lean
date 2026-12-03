module
public import PlatypusCore
public import Mathlib.Data.Matrix.Basis
@[expose] public section
open Matrix Finset Complex
open scoped BigOperators Kronecker ComplexConjugate ComplexOrder MatrixOrder
namespace PlatypusPPT
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unnecessarySimpa false
set_option maxHeartbeats 2200000

variable {I J K R A B C D : Type}
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [Fintype K] [DecidableEq K] [Fintype R] [DecidableEq R]
variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
variable [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]

abbrev QMap (I J:Type):Type:=Op I →ₗ[ℂ] Op J

def matrixUnit (i j:I):Op I:=Matrix.single i j 1
@[simp] theorem matrixUnit_apply (i j a b:I):matrixUnit i j a b=if a=i ∧ b=j then 1 else 0:=by
  simp [matrixUnit,Matrix.single,eq_comm]

theorem expand_units (X:Op I): X=∑i:I,∑j:I,X i j • matrixUnit i j:=by
  simpa [matrixUnit,Matrix.smul_single] using Matrix.matrix_eq_sum_single X

def block (X:Op (R×I))(r s:R):Op I:=fun i j=>X (r,i) (s,j)
def amp (L:QMap I J):QMap (R×I) (R×J) where
  toFun X:=fun p q=>L (block X p.1 q.1) p.2 q.2
  map_add' X Y:=by
    ext ⟨r,a⟩ ⟨s,b⟩
    change L (block X r s+block Y r s) a b=(L (block X r s)+L (block Y r s)) a b
    rw[map_add]
  map_smul' t X:=by
    ext ⟨r,a⟩ ⟨s,b⟩
    change L (t • block X r s) a b=(t • L (block X r s)) a b
    rw[map_smul]

@[simp] theorem amp_apply (L:QMap I J)(X:Op (R×I))(r s:R)(a b:J):
    amp L X (r,a) (s,b)=L (block X r s) a b:=rfl

def choi (L:QMap I J):Op (I×J):=fun p q=>L (matrixUnit p.1 q.1) p.2 q.2
@[simp] theorem choi_apply (L:QMap I J)(i j:I)(a b:J):choi L (i,a) (j,b)=L (matrixUnit i j) a b:=rfl

def CP (L:QMap I J):Prop:=(choi L).PosSemidef
def TP (L:QMap I J):Prop:=∀X:Op I,(L X).trace=X.trace

theorem amp_entry_sum (L:QMap I J)(X:Op (R×I))(r s:R)(a b:J):
    amp L X (r,a) (s,b)=∑i:I,∑j:I,X (r,i) (s,j)*choi L (i,a) (j,b):=by
  rw[amp_apply,expand_units (block X r s)]
  simp[block,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]

def basisEmbed {U V :Type}[DecidableEq V](f:U→V):Matrix V U ℂ:=fun v u=>if v=f u then 1 else 0

theorem basisEmbed_contraction {U V:Type}[Fintype U][DecidableEq U][Fintype V][DecidableEq V]
    (f g:U→V)(Z:Op V): (basisEmbed f)ᴴ*Z*basisEmbed g=Z.submatrix f g:=by
  ext i j
  have h (w:V):((basisEmbed f)ᴴ*Z) i w=Z (f i) w:=by
    simp[Matrix.mul_apply,basisEmbed,Matrix.conjTranspose_apply,ite_mul,apply_ite conj,Complex.star_def]
  simp[Matrix.mul_apply,h,basisEmbed,mul_ite,Matrix.submatrix_apply]

def contractionEmbed (i:I): (R×J)→((R×I)×(I×J)):=fun p=>((p.1,i),(i,p.2))
def allEmbed : Matrix ((R×I)×(I×J)) (R×J) ℂ:=∑i:I,basisEmbed (contractionEmbed i)

theorem amp_choi_contraction (L:QMap I J)(X:Op (R×I)):
    amp L X=(allEmbed : Matrix ((R×I)×(I×J)) (R×J) ℂ)ᴴ*(X ⊗ₖ choi L)*allEmbed:=by
  unfold allEmbed
  rw [Matrix.conjTranspose_sum,Matrix.sum_mul,Matrix.sum_mul]
  simp_rw[Matrix.mul_sum,basisEmbed_contraction]
  ext ⟨r,a⟩ ⟨s,b⟩
  rw[amp_entry_sum]
  simp[Matrix.sum_apply,Matrix.submatrix_apply,contractionEmbed,Matrix.kronecker_apply]

theorem CP.amp_psd {L:QMap I J}(hL:CP L){X:Op (R×I)}(hX:X.PosSemidef):(amp L X).PosSemidef:=by
  rw [amp_choi_contraction]
  exact (hX.kronecker hL).conjTranspose_mul_mul_same _

theorem CP.apply_psd {L:QMap I J}(hL:CP L){X:Op I}(hX:X.PosSemidef):(L X).PosSemidef:=by
  let Y:Op (PUnit×I):=X.submatrix Prod.snd Prod.snd
  have hY:Y.PosSemidef:=hX.submatrix Prod.snd
  have hp:=hL.amp_psd hY
  have he:(amp L Y).submatrix (fun a:J=>(PUnit.unit,a)) (fun b:J=>(PUnit.unit,b))=L X:=by
    ext i j;rfl
  exact he ▸ hp.submatrix _

theorem CP_iff_amplification (L:QMap I J):CP L ↔
  ∀ (T:Type)[Fintype T][DecidableEq T](X:Op (T×I)),X.PosSemidef→(amp L X).PosSemidef:=by
  constructor
  · intro h T _ _ X hx; exact h.amp_psd hx
  · intro h
    let v:I×I→ℂ:=fun p=>if p.1=p.2 then 1 else 0
    have hp:=h I (ketProj v) (ketProj_psd v)
    have e:amp L (ketProj v)=choi L:=by
      ext ⟨i,a⟩ ⟨j,b⟩
      have be:block (ketProj v) i j=matrixUnit i j:=by
        ext x y
        by_cases hi:i=x <;> by_cases hj:j=y <;> simp_all [block,ketProj,Matrix.vecMulVec_apply,v,matrixUnit_apply,Complex.star_def,eq_comm]
      rw [amp_apply,be,choi_apply]
    unfold CP
    exact e ▸ hp

theorem choi_add(L M:QMap I J):choi (L+M)=choi L+choi M:=rfl
theorem choi_smul(t:ℂ)(L:QMap I J):choi (t • L)=t • choi L:=rfl
theorem CP.add {L M:QMap I J}(hL:CP L)(hM:CP M):CP (L+M):=by
  unfold CP at *;rw[choi_add];exact hL.add hM

def measurePrepare (A:Op I)(B:Op J):QMap I J where
  toFun X:=(A*X).trace • B
  map_add' X Y:=by rw[Matrix.mul_add,Matrix.trace_add,add_smul]
  map_smul' t X:=by simp[Matrix.mul_smul,smul_smul,mul_comm]

theorem trace_mul_unit(A:Op I)(i j:I):(A*matrixUnit i j).trace=A j i:=by
  simp [matrixUnit,Matrix.trace_mul_single]

theorem choi_measurePrepare(A:Op I)(B:Op J):choi (measurePrepare A B)=Aᵀ ⊗ₖ B:=by
  ext ⟨i,a⟩ ⟨j,b⟩
  change (A*matrixUnit i j).trace*B a b=A j i*B a b
  rw[trace_mul_unit]

theorem measurePrepare_CP {A:Op I}{B:Op J}(hA:A.PosSemidef)(hB:B.PosSemidef):CP (measurePrepare A B):=by
  unfold CP;rw[choi_measurePrepare];exact hA.transpose.kronecker hB

def ptMap : QMap (A×B) (A×B) where
  toFun:=pt
  map_add':=pt_add
  map_smul':=pt_smul
@[simp] theorem ptMap_apply (X:Op (A×B)):ptMap X=pt X:=rfl

def ptConj (L:QMap (A×B) (C×D)):QMap (A×B) (C×D):=ptMap.comp (L.comp ptMap)
@[simp] theorem ptConj_apply (L:QMap (A×B) (C×D))(X:Op (A×B)):ptConj L X=pt (L (pt X)):=rfl

def PPTMap (L:QMap (A×B) (C×D)):Prop:=CP L ∧ TP L ∧ CP (ptConj L)

theorem TP.amp {L:QMap I J}(hL:TP L):TP (amp (R:=R) L):=by
  intro X
  simp only[Matrix.trace,Matrix.diag,Fintype.sum_prod_type,amp_apply]
  apply sum_congr rfl
  intro r _
  exact hL (block X r r)

theorem PPTMap.budget {L:QMap (A×B) (C×D)}(hL:PPTMap L){X:Op (A×B)}{t:ℝ}
    (hx:budget (pt X) t):budget (pt (L X)) t:=by
  obtain ⟨P,Q,hP,hQ,he,hc⟩:=hx
  let T:=ptConj L
  have htp:TP T:=by intro Y; simp only[T,ptConj_apply,trace_pt]; rw[hL.2.1,trace_pt]
  refine ⟨T P,T Q,hL.2.2.apply_psd hP,hL.2.2.apply_psd hQ,?_,?_⟩
  · rw [←map_sub,←he]
    simp[T]
  · have h1:trR (T P)=trR P:=by unfold trR;rw[htp]
    have h2:trR (T Q)=trR Q:=by unfold trR;rw[htp]
    rwa[h1,h2]

theorem PPTMap.density {L:QMap (A×B) (C×D)}(hL:PPTMap L){X:Op (A×B)}(hx:density X):density (L X):=
  ⟨hL.1.apply_psd hx.1,(hL.2.1 X).trans hx.2⟩

#print axioms CP_iff_amplification
#print axioms measurePrepare_CP
#print axioms PPTMap.budget
end
end PlatypusPPT
