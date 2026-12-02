module

public import SchreierEndpoints
public import PositivePairCoords

@[expose] public section

-- These seven options govern style-only diagnostics, not kernel or axiom checking.
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.style.haveILetI false
namespace Pancake
open scoped BigOperators ComplexConjugate ComplexOrder Matrix
open Finset Complex Matrix
noncomputable section
set_option maxHeartbeats 2000000

theorem energy_expanded_c {n:ℕ}(c:ℝ)(v:Fin n→ℂ):
    naturalEnergy c v=∑i:Fin n,((i.val+1:ℝ)*‖v i‖^2-c*∑j:Fin n,if n-1≤ i.val+j.val then (conj (v i)*v j).re else 0):=by
  unfold naturalEnergy naturalMat
  rw [Complex.re_sum]
  apply sum_congr rfl
  intro i hi
  have h:(conj (v i)*(((i.val+1:ℕ):ℂ)*v i-(c:ℂ)*∑j:Fin n,if n-1≤ i.val+j.val then v j else 0)).re =
      ((((i.val+1:ℕ):ℂ)*(conj (v i)*v i))-(c:ℂ)*∑j:Fin n,if n-1≤ i.val+j.val then conj (v i)*v j else 0).re:=by
    congr 1
    rw [mul_sub,mul_left_comm (conj (v i)),mul_left_comm (conj (v i)),mul_sum]
    congr 2
    apply sum_congr rfl
    intro j hj
    split_ifs <;> simp
  rw [h]
  simp only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.re_sum,apply_ite,Complex.zero_re]
  rw [Complex.sq_norm]
  simp [Complex.normSq_apply]

theorem energy_abs_le {n:ℕ}(c:ℝ)(hc:0≤ c)(v:Fin n→ℂ):
    naturalEnergy c (fun i=>(‖v i‖:ℂ))≤ naturalEnergy c v:=by
  rw [energy_expanded_c,energy_expanded_c]
  apply sum_le_sum
  intro i hi
  simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),Complex.conj_ofReal]
  apply sub_le_sub_left
  apply mul_le_mul_of_nonneg_left _ hc
  apply sum_le_sum
  intro j hj
  split_ifs
  · calc
      (conj (v i)*v j).re≤‖conj (v i)*v j‖:=Complex.re_le_norm _
      _=‖v i‖*‖v j‖:=by rw [norm_mul,Complex.norm_conj]
      _≤((‖v i‖:ℂ) * (‖v j‖:ℂ)).re:=by simp [Complex.mul_re]
  · exact le_rfl

theorem natural_eigen_of_energy_eq {n:ℕ}(c:ℝ)(v:Fin n→ℂ)
    (h:naturalEnergy c v=naturalBeta n c*naturalNorm v):
    naturalMat c v=fun i=>(naturalBeta n c:ℂ)*v i:=by
  let A:=naturalMatrix n c
  let l:=naturalBeta n c
  let B:=A-(l:ℂ)•(1:Matrix (Fin n) (Fin n) ℂ)
  have hB:B.PosSemidef:=lower_psd _ (naturalMatrix_hermitian n c) _ (minEig_le _ _)
  have hn: (dotProduct (star v) (B*ᵥv)).re=0:=by
    unfold B
    rw [Matrix.sub_mulVec,dotProduct_sub,Matrix.smul_mulVec,Matrix.one_mulVec,dotProduct_smul]
    change (dotProduct (star v) (A*ᵥv)-(l:ℂ)*dotProduct (star v) v).re=0
    rw [Complex.sub_re,Complex.mul_re]
    simp only [Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    unfold A
    rw [naturalMatrix_mulVec]
    change naturalEnergy c v-l*naturalNorm v=0
    linarith
  have hi:(dotProduct (star v) (B*ᵥv)).im=0:=(Complex.nonneg_iff.mp (hB.dotProduct_mulVec_nonneg v)).2.symm
  have hz:dotProduct (star v) (B*ᵥv)=0:=Complex.ext (by simpa using hn) (by simpa using hi)
  have h0:=hB.dotProduct_mulVec_zero_iff.mp hz
  unfold B at h0
  rw [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec] at h0
  have hA:=sub_eq_zero.mp h0
  rw [naturalMatrix_mulVec] at hA
  exact hA

theorem nonneg_natural_eigen {n:ℕ}(hn:0< n)(c:ℝ)(hc:0≤ c):
    ∃x:Fin n→ℝ, (∀i,0≤ x i) ∧ x≠0 ∧ naturalMat c (fun i=>(x i:ℂ))=fun i=>(naturalBeta n c:ℂ)*(x i:ℂ):=by
  obtain ⟨v,hv,he⟩:=naturalBeta_eigen c hn
  let x:Fin n→ℝ:=fun i=>‖v i‖
  have hnorm:naturalNorm (fun i=>(x i:ℂ))=naturalNorm v:=by
    repeat rw [naturalNorm_eq_norm_sq]
    simp [x,Complex.norm_real]
  have hE:=naturalEnergy_eigen c v _ he
  have hL:=naturalBeta_lower c (fun i=>(x i:ℂ))
  have hU:=energy_abs_le c hc v
  change naturalEnergy c (fun i=>(x i:ℂ))≤ naturalEnergy c v at hU
  rw [hE,←hnorm] at hU
  have hh:=le_antisymm hU hL
  refine ⟨x,fun i=>norm_nonneg _,?_,natural_eigen_of_energy_eq _ _ hh⟩
  intro hx
  apply hv
  funext i
  have h0:=congrFun hx i
  exact norm_eq_zero.mp h0

theorem real_natural_equation {n:ℕ}(c l:ℝ)(x:Fin n→ℝ)
    (he:naturalMat c (fun i=>(x i:ℂ))=fun i=>(l:ℂ)*(x i:ℂ))(i:Fin n):
    ((i.val+1:ℝ)-l)*x i=c*thresholdSum x i:=by
  have h:=congrArg Complex.re (congrFun he i)
  unfold naturalMat at h
  simp only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,mul_zero,sub_zero,Complex.re_sum,apply_ite,Complex.zero_re,Nat.cast_add,Nat.cast_one] at h
  simp only [Complex.add_re,Complex.natCast_re,Complex.one_re] at h
  unfold thresholdSum
  linarith

theorem pos_natural_eigen {n:ℕ}(hn:0< n)(c:ℝ)(hc:0< c):
    ∃x:Fin n→ℝ,(∀i,0< x i) ∧ ∀i,((i.val+1:ℝ)-naturalBeta n c)*x i=c*thresholdSum x i:=by
  obtain ⟨x,hx,hne,he⟩:=nonneg_natural_eigen hn c hc.le
  have hEq:=real_natural_equation c (naturalBeta n c) x he
  refine ⟨x,?_,hEq⟩
  intro i
  by_contra hbad
  have hz:x i=0:=le_antisymm (le_of_not_gt hbad) (hx i)
  have ht:thresholdSum x i=0:=by have h:=hEq i;rw [hz,mul_zero] at h;exact ((mul_eq_zero.mp h.symm).resolve_left hc.ne')
  let b:Fin n:=⟨n-1,by omega⟩
  have hB:x b≤ thresholdSum x i:=by
    unfold thresholdSum
    let g (j:Fin n):ℝ:=if n-1≤ i.val+j.val then x j else 0
    have hg:∀j,0≤g j:=by
      intro j
      unfold g
      split_ifs
      · exact hx j
      · exact le_rfl
    have hh2:x b=g b:=by unfold g;dsimp [b];rw [ite_eq_left (by omega)]
    change x b≤∑j,g j
    rw [hh2]
    exact single_le_sum (fun j _=>hg j) (mem_univ b)
  have hb:x b=0:=by linarith [hx b,ht]
  have hs:thresholdSum x b=0:=by have h:=hEq b;rw [hb,mul_zero] at h;exact ((mul_eq_zero.mp h.symm).resolve_left hc.ne')
  apply hne
  funext j
  have hT:x j≤ thresholdSum x b:=by
    unfold thresholdSum
    have h0:∀k:Fin n,n-1≤ b.val+k.val:=by intro k;dsimp [b];omega
    simp_rw [ite_eq_left (h0 _)]
    exact single_le_sum (fun k _=>hx k) (mem_univ j)
  exact le_antisymm (hT.trans_eq hs) (hx j)

#print axioms pos_natural_eigen
end
end Pancake
