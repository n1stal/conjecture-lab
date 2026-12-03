module
public import FiniteHoleWitness
public import FiniteDeterminantCovariance

@[expose] public section
open Finset Matrix Complex PPTBoundary
open scoped BigOperators ComplexConjugate ComplexOrder
namespace SchmidtCollar
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option maxHeartbeats 1000000
variable {K:Type*}[Fintype K][DecidableEq K]

/-- Physical cofactor vector from r+1 actual columns and r linear
constraints. The distinguished first row is the surviving vector
coordinate; the remaining rows are the actual constraints L. -/
def augCoord {r:ℕ}(L:Matrix (Fin r) K ℂ)(i:K)(v:Fin (r+1)→K→ℂ):
    Matrix (Fin (r+1)) (Fin (r+1)) ℂ:=
  fun a j=>(Fin.cons (v j i) (L*ᵥv j):Fin (r+1)→ℂ) a

def cofactorVec {r:ℕ}(L:Matrix (Fin r) K ℂ)(v:Fin (r+1)→K→ℂ):K→ℂ:=
  fun i=>(augCoord L i v).det

def cofactorWeight {r:ℕ}(L:Matrix (Fin r) K ℂ)(v:Fin (r+1)→K→ℂ)(j:Fin (r+1)):ℂ:=
  (-1:ℂ)^j.val*(Matrix.of (fun (a b:Fin r)=>(L*ᵥv (j.succAbove b)) a)).det

theorem cofactorVec_sum {r:ℕ}(L:Matrix (Fin r) K ℂ)(v:Fin (r+1)→K→ℂ):
    cofactorVec L v=∑j,cofactorWeight L v j •v j:=by
  funext i
  unfold cofactorVec
  rw [Matrix.det_succ_row_zero,Finset.sum_apply]
  apply sum_congr rfl
  intro j _
  have eq:(augCoord L i v).submatrix Fin.succ j.succAbove=
      Matrix.of (fun (a b:Fin r)=>(L*ᵥv (j.succAbove b)) a):=by
    ext a b
    simp [augCoord]
  rw [eq]
  simp [augCoord,cofactorWeight,Pi.smul_apply,smul_eq_mul]
  ring

theorem linf_sum_right {I:Type*}(s:Finset I)(h:K→ℂ)(v:I→K→ℂ):
    linf h (∑j∈s,v j)=∑j∈s,linf h (v j):=by
  have e(x:K→ℂ):linf h x=ses (1:Matrix K K ℂ) h x:=by simp [linf,ses]
  simp only [e,ses_sum_right]

def augForm {r:ℕ}(L:Matrix (Fin r) K ℂ)(h:K→ℂ)(v:Fin (r+1)→K→ℂ):
    Matrix (Fin (r+1)) (Fin (r+1)) ℂ:=
  fun a j=>(Fin.cons (linf h (v j)) (L*ᵥv j):Fin (r+1)→ℂ) a

theorem linf_cofactor_det {r:ℕ}(L:Matrix (Fin r) K ℂ)(h:K→ℂ)(v:Fin (r+1)→K→ℂ):
    linf h (cofactorVec L v)=(augForm L h v).det:=by
  rw [cofactorVec_sum,linf_sum_right,Matrix.det_succ_row_zero]
  apply sum_congr rfl
  intro j _
  have eq:(augForm L h v).submatrix Fin.succ j.succAbove=
      Matrix.of (fun (a b:Fin r)=>(L*ᵥv (j.succAbove b)) a):=by
    ext a b
    simp [augForm]
  rw [linf_smul,eq]
  simp [augForm,cofactorWeight]
  ring

theorem cofactorVec_hole {r:ℕ}(L:Matrix (Fin r) K ℂ)(q:K→ℂ)(v:Fin (r+1)→K→ℂ)
    (hv:∀j,linf q (v j)=0):linf q (cofactorVec L v)=0:=by
  rw [cofactorVec_sum,linf_sum_right]
  simp [hv]

theorem matrix_mulVec_sum {J I:Type*}[Fintype I]
    (L:Matrix J K ℂ)(v:I→K→ℂ):
    L*ᵥ(∑i,v i)=∑i,L*ᵥv i:=by
  simpa only [Matrix.mulVecBilin_apply] using
    map_sum (Matrix.mulVecBilin ℂ ℂ L) v univ

theorem cofactorVec_killed {r:ℕ}(L:Matrix (Fin r) K ℂ)(v:Fin (r+1)→K→ℂ):
    L*ᵥcofactorVec L v=0:=by
  funext a
  rw [cofactorVec_sum,matrix_mulVec_sum,Finset.sum_apply]
  simp only [Matrix.mulVec_smul,Pi.smul_apply,Pi.zero_apply,smul_eq_mul]
  let h:K→ℂ:=fun i=>conj (L a i)
  have eq(j:Fin (r+1)):linf h (v j)=(L*ᵥv j) a:=by
    simp [h,linf,dotProduct,Pi.star_apply,Complex.star_def,Matrix.mulVec]
  simp_rw [←eq]
  have e:(∑j,cofactorWeight L v j*linf h (v j))=linf h (cofactorVec L v):=by
    rw [cofactorVec_sum,linf_sum_right]
    simp [linf_smul]
  rw [e,linf_cofactor_det]
  apply Matrix.det_zero_of_row_eq (Ne.symm (Fin.succ_ne_zero a))
  funext j
  simp [augForm,eq]

theorem cofactorVec_rank {A B:Type*}[Fintype A][DecidableEq A][Fintype B][DecidableEq B]
    {r:ℕ}(L:Matrix (Fin r) (A×B) ℂ)(v:Fin (r+1)→A×B→ℂ)
    (hv:∀j,∃a:A→ℂ,∃b:B→ℂ,v j=prodVec a b):
    SchmidtTwo.rankK (r+1) (cofactorVec L v):=by
  choose a b hab using hv
  refine ⟨fun j=>cofactorWeight L v j •a j,b,?_⟩
  rw [cofactorVec_sum]
  apply sum_congr rfl
  intro j _
  rw [hab]
  funext p
  simp [prodVec,Pi.smul_apply,smul_eq_mul,mul_assoc]

def augCoordLinear {r:ℕ}(L:Matrix (Fin r) K ℂ)(i:K):
    (K→ℂ)→ₗ[ℂ](Fin (r+1)→ℂ) where
  toFun x:=Fin.cons (x i) (L*ᵥx)
  map_add' x y:=by
    funext j
    refine Fin.cases ?_ (fun a=>?_) j <;> simp [Matrix.mulVec_add]
  map_smul' c x:=by
    funext j
    refine Fin.cases ?_ (fun a=>?_) j <;> simp [Matrix.mulVec_smul]

def cofactorMulti {r:ℕ}(L:Matrix (Fin r) K ℂ):
    MultilinearMap (RingHom.id ℂ) (fun _ :Fin (r+1)=>K→ℂ) (K→ℂ):=
  MultilinearMap.pi (fun i=>
    (Matrix.detRowAlternating:(Fin (r+1)→ℂ)[⋀^Fin (r+1)]→ₗ[ℂ]ℂ).toMultilinearMap.compLinearMap
      (fun _=>augCoordLinear L i))

theorem cofactorMulti_apply {r:ℕ}(L:Matrix (Fin r) K ℂ)(v:Fin (r+1)→K→ℂ):
    cofactorMulti L v=cofactorVec L v:=by
  funext i
  change Matrix.det (Matrix.of (fun (j a:Fin (r+1))=>(Fin.cons (v j i) (L*ᵥv j):Fin (r+1)→ℂ) a))=_
  rw [←Matrix.det_transpose]
  rfl

variable {I:Type*}[Fintype I][DecidableEq I]

theorem cofactor_polynomial {r d:ℕ}(L:Matrix (Fin r) K ℂ)
    (z:(I→NoiseΩ)→K→ℂ)(hz:HoloPoly d z):
    HoloPoly ((r+1)*d) (fun x:(Fin (r+1)×I)→NoiseΩ=>
      cofactorVec L (fun j=>z (fun i=>x (j,i)))):=by
  have h:=holo_multilinear (cofactorMulti L) (fun _=>d) (fun _=>z) (fun _=>hz)
  simp only [cofactorMulti_apply,Finset.sum_const,card_univ,Fintype.card_fin,Nat.nsmul_eq_mul] at h
  exact h

#print axioms cofactorVec_sum
#print axioms linf_cofactor_det
#print axioms cofactorVec_killed
#print axioms cofactorVec_rank
#print axioms cofactor_polynomial
end
end SchmidtCollar
