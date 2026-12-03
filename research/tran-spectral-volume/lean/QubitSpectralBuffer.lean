module
public import QubitFrobeniusBall

@[expose] public section
open Matrix Complex Finset PPTBoundary
open scoped ComplexConjugate ComplexOrder BigOperators
namespace QubitCollar
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
variable {K:Type*} [Fintype K] [DecidableEq K]
def coordinateP (S:Finset K):Matrix K K ℂ:=diagonal (fun i=>if i∈S then 1 else 0)
theorem coordP_adjoint (S:Finset K):(coordinateP S)ᴴ=coordinateP S:=by
  ext i j;by_cases h:i=j
  · subst j;by_cases ht:i∈S <;> simp [coordinateP,conjTranspose_apply,ht]
  · simp [coordinateP,conjTranspose_apply,diagonal_apply,h,Ne.symm h]
theorem coordP_square (S:Finset K):coordinateP S*coordinateP S=coordinateP S:=by
  rw [coordinateP,diagonal_mul_diagonal];congr 1; funext i;split <;> simp_all
/-- An actual coordinate buffer can be removed without assuming commutation
with the input. It must miss only the small spectral directions. -/
theorem reserve_keeps_psd {X:Matrix K K ℂ} (hX:X.PosSemidef) (η:ℝ) (hη:0≤η) (T:Finset K)
    (ha:∀i:K,hX.isHermitian.eigenvalues i<η →∀j∈T,(hX.isHermitian.eigenvectorUnitary:Matrix K K ℂ) j i=0):
   (X-η • coordinateP T).PosSemidef:=by
  let ev:K→ℝ:=hX.isHermitian.eigenvalues
  let U:Matrix K K ℂ:=hX.isHermitian.eigenvectorUnitary
  let b:K→ℂ:=fun i=>if ev i<η then 0 else 1
  let Q:Matrix K K ℂ:=U*diagonal b*Uᴴ
  let P:=coordinateP T
  have uu:Uᴴ*U=1:=hX.isHermitian.eigenvectorUnitary.property.1
  have uu':U*Uᴴ=1:=hX.isHermitian.eigenvectorUnitary.property.2
  have ds:(diagonal b)ᴴ=diagonal b:=by
    ext i j;by_cases h:i=j
    · subst j;by_cases ht:ev i<η <;> simp [b,conjTranspose_apply,ht]
    · simp [conjTranspose_apply,diagonal_apply,h,Ne.symm h]
  have dq:diagonal b*diagonal b=diagonal b:=by
    rw [diagonal_mul_diagonal];congr 1;funext i;unfold b;split<;>simp_all
  have qh:Q.IsHermitian:=by simp [Q,Matrix.IsHermitian,conjTranspose_mul,ds,Matrix.mul_assoc]
  have ph:P.IsHermitian:=coordP_adjoint T
  have qs:Q*Q=Q:=by
    simp only [Q,Matrix.mul_assoc]
    rw [←Matrix.mul_assoc Uᴴ U,uu,Matrix.one_mul,←Matrix.mul_assoc (diagonal b) (diagonal b),dq]
  have pu:P*U*diagonal b=P*U:=by
    ext j i
    simp only [Matrix.mul_diagonal,P,coordinateP,Matrix.diagonal_mul]
    by_cases small:ev i<η
    · by_cases hj:j∈T
      · simp [b,small,hj]; exact (ha i small j hj).symm
      · simp [b,small,hj]
    · simp [b,small]
  have pq:P*Q=P:=by
    change P*(U*diagonal b*Uᴴ)=P
    rw [←Matrix.mul_assoc,←Matrix.mul_assoc,pu,Matrix.mul_assoc,uu',Matrix.mul_one]
  have qp:Q*P=P:=by
    have hh:=congrArg Matrix.conjTranspose pq
    simpa [conjTranspose_mul,qh.eq,ph.eq] using hh
  have hrest:(Q-P).PosSemidef:=by
    have idp:(Q-P)ᴴ*(Q-P)=Q-P:=by rw [(qh.sub ph).eq,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,qs,qp,pq,coordP_square];abel
    rw [←idp];exact Matrix.posSemidef_conjTranspose_mul_self _
  have spec:X=U*diagonal (fun i=>(ev i:ℂ))*Uᴴ:=by
    simpa [U,ev,Unitary.conjStarAlgAut_apply,Matrix.star_eq_conjTranspose,Function.comp_def] using hX.isHermitian.spectral_theorem
  have hd:(diagonal (fun i:K=>(ev i:ℂ)-(η:ℂ)*b i)).PosSemidef:=by
    apply Matrix.PosSemidef.diagonal;intro i
    by_cases small:ev i<η
    · have h:0≤ev i:=hX.eigenvalues_nonneg i
      simpa [b,small] using (show (0:ℂ)≤(ev i:ℂ) by exact_mod_cast h)
    · simp [b,small]; exact_mod_cast le_of_not_gt small
  have chunk:(X-η • Q).PosSemidef:=by
    have heq:X-η • Q=U*diagonal (fun i:K=>(ev i:ℂ)-(η:ℂ)*b i)*Uᴴ:=by
      have subd:diagonal (fun i:K=>(ev i:ℂ)-(η:ℂ)*b i)=diagonal (fun i:K=>(ev i:ℂ))-η • diagonal b:=by
        ext i j;by_cases hi:i=j <;> simp [Matrix.diagonal_apply,hi,Complex.real_smul]
      rw [subd,Matrix.mul_sub,Matrix.sub_mul,mul_smul_comm,smul_mul_assoc,spec]
    rw [heq];exact hd.mul_mul_conjTranspose_same U
  have hsum:=chunk.add (hrest.smul hη)
  convert hsum using 1
  rw [smul_sub];abel
#print axioms reserve_keeps_psd
end
end QubitCollar
