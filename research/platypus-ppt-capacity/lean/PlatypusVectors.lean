module
public import PlatypusMaps
@[expose] public section
open Matrix Finset Complex
open scoped BigOperators ComplexConjugate ComplexOrder MatrixOrder
namespace PlatypusPPT
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option maxHeartbeats 1800000
variable {I A B:Type}[Fintype I][DecidableEq I]
variable [Fintype A][DecidableEq A][Fintype B][DecidableEq B]

def evec(i:I):I→ℂ:=fun j=>if j=i then 1 else 0
def outer (v w:I→ℂ):Op I:=vecMulVec v (star w)
def inner (v w:I→ℂ):ℂ:=∑i,conj (v i)*w i
@[simp] theorem outer_apply(v w:I→ℂ)(i j:I):outer v w i j=v i*conj (w j):=rfl
@[simp] theorem proj_outer(v:I→ℂ):ketProj v=outer v v:=rfl
@[simp] theorem outer_evec(i j:I):outer (evec i) (evec j)=matrixUnit i j:=by
  ext a b
  by_cases ha:a=i <;> by_cases hb:b=j <;> simp[evec,ha,hb,Complex.star_def]
@[simp] theorem inner_evec(i j:I):inner (evec i) (evec j)=if i=j then 1 else 0:=by
  by_cases h:i=j
  · subst j;simp[inner,evec,apply_ite conj,ite_mul,mul_ite]
  · unfold inner
    simp only[h,ite_false]
    apply Finset.sum_eq_zero
    intro a _; by_cases ha:a=i <;> simp_all[evec]
@[simp] theorem inner_left_evec(i:I)(v:I→ℂ):inner (evec i) v=v i:=by
  simp[inner,evec,apply_ite conj,ite_mul]
@[simp] theorem inner_right_evec(i:I)(v:I→ℂ):inner v (evec i)=conj (v i):=by
  simp[inner,evec,mul_ite]
@[simp] theorem outer_add_l(u v w:I→ℂ):outer (u+v) w=outer u w+outer v w:=by
  ext i j;simp [add_mul]
@[simp] theorem outer_add_r(u v w:I→ℂ):outer u (v+w)=outer u v+outer u w:=by
  ext i j;simp [mul_add]
@[simp] theorem outer_sub_l(u v w:I→ℂ):outer (u-v) w=outer u w-outer v w:=by
  ext i j;simp [sub_mul]
@[simp] theorem outer_sub_r(u v w:I→ℂ):outer u (v-w)=outer u v-outer u w:=by
  ext i j;simp [mul_sub]
@[simp] theorem outer_smul_l(c:ℂ)(u v:I→ℂ):outer (c • u) v=c • outer u v:=by
  ext i j;simp[mul_assoc]
@[simp] theorem outer_smul_r(c:ℂ)(u v:I→ℂ):outer u (c • v)=conj c • outer u v:=by
  ext i j;simp[mul_left_comm]
@[simp] theorem inner_add_l(u v w:I→ℂ):inner (u+v) w=inner u w+inner v w:=by
  simp[inner,add_mul,Finset.sum_add_distrib]
@[simp] theorem inner_add_r(u v w:I→ℂ):inner u (v+w)=inner u v+inner u w:=by
  simp[inner,mul_add,Finset.sum_add_distrib]
@[simp] theorem inner_sub_l(u v w:I→ℂ):inner (u-v) w=inner u w-inner v w:=by
  simp[inner,sub_mul,Finset.sum_sub_distrib]
@[simp] theorem inner_sub_r(u v w:I→ℂ):inner u (v-w)=inner u v-inner u w:=by
  simp[inner,mul_sub,Finset.sum_sub_distrib]
@[simp] theorem inner_smul_l(c:ℂ)(u v:I→ℂ):inner (c • u) v=conj c*inner u v:=by
  simp[inner,mul_assoc,Finset.mul_sum]
@[simp] theorem inner_smul_r(c:ℂ)(u v:I→ℂ):inner u (c • v)=c*inner u v:=by
  simp[inner,mul_left_comm,Finset.mul_sum]
@[simp] theorem trace_outer(u v:I→ℂ):(outer u v).trace=inner v u:=by
  simp[Matrix.trace,Matrix.diag,inner,mul_comm]
@[simp] theorem outer_adjoint(u v:I→ℂ):(outer u v)ᴴ=outer v u:=by
  ext i j;simp[Matrix.conjTranspose_apply,Complex.star_def,mul_comm]

theorem outer_mul_outer(u v w z:I→ℂ):outer u v*outer w z=inner v w • outer u z:=by
  ext i j
  simp only[Matrix.mul_apply,outer_apply,Matrix.smul_apply,smul_eq_mul,inner,Finset.sum_mul,mul_assoc]
  apply sum_congr rfl
  intro a _;ring

theorem proj_mul_proj(u v:I→ℂ):ketProj u*ketProj v=inner u v • outer u v:=by
  simp[outer_mul_outer]

theorem proj_idem(v:I→ℂ)(hn:inner v v=1):ketProj v*ketProj v=ketProj v:=by
  rw[proj_mul_proj,hn,one_smul];rfl

theorem proj_herm(v:I→ℂ):(ketProj v).IsHermitian:=by
  unfold Matrix.IsHermitian;rw[proj_outer,outer_adjoint]

theorem projector_psd{P:Op I}(hh:P.IsHermitian)(hi:P*P=P):P.PosSemidef:=by
  have e:Pᴴ*P=P:=by rw[hh.eq,hi]
  exact e ▸ Matrix.posSemidef_conjTranspose_mul_self P

theorem projector_complement_psd{P:Op I}(hh:P.IsHermitian)(hi:P*P=P):(1-P).PosSemidef:=by
  apply projector_psd
  · unfold Matrix.IsHermitian;rw[Matrix.conjTranspose_sub,Matrix.conjTranspose_one,hh.eq]
  · calc
      (1-P)*(1-P)=1-P-P+P*P:=by noncomm_ring
      _=1-P:=by rw[hi];abel

theorem orthogonal_proj {S:Type}[Fintype S][DecidableEq S](v:S→I→ℂ)
    (h:∀i j,inner (v i) (v j)=if i=j then 1 else 0):
    (∑i:S,ketProj (v i)).IsHermitian ∧ (∑i:S,ketProj (v i))*(∑i:S,ketProj (v i))=∑i:S,ketProj (v i):=by
  constructor
  · unfold Matrix.IsHermitian
    rw[Matrix.conjTranspose_sum]
    apply sum_congr rfl;intro i _;exact (proj_herm (v i)).eq
  · rw[Matrix.sum_mul]
    simp_rw[Matrix.mul_sum,proj_mul_proj,h,ite_smul,one_smul,zero_smul]
    simp

theorem pt_matrixUnit(a c:A)(b d:B):pt (matrixUnit (a,b) (c,d))=matrixUnit (a,d) (c,b):=by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp only[pt_apply,matrixUnit_apply,Prod.mk.injEq]
  by_cases hi:i=a <;> by_cases hj:j=d <;> by_cases hk:k=c <;> by_cases hl:l=b <;> simp_all

#print axioms orthogonal_proj
#print axioms projector_complement_psd
#print axioms pt_matrixUnit
end
end PlatypusPPT
