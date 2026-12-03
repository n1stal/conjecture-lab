module
public import EuclideanPhysicalNorm

@[expose] public section
open Finset Matrix Complex PPTBoundary SchmidtTwo QubitCollar
open scoped BigOperators ComplexConjugate ComplexOrder Matrix.Norms.Frobenius
namespace SchmidtCollar
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 800000
variable {I J K:Type*}[Fintype I][Fintype J][Fintype K]
  [DecidableEq I][DecidableEq J][DecidableEq K]

theorem frob_sq_sum (M:Matrix I J ℂ):‖M‖^2=∑i,∑j,‖M i j‖^2:=by
  rw [Matrix.frobenius_norm_def,←Real.sqrt_eq_rpow,Real.sq_sqrt (by positivity)]
  simp_rw [Real.rpow_two]

theorem frob_sq_trace (M:Matrix I J ℂ):‖M‖^2=(Mᴴ*M).trace.re:=by
  rw [frob_sq_sum]
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.re_sum]
  symm
  rw [Finset.sum_comm]
  apply sum_congr rfl;intro i _
  apply sum_congr rfl;intro j _
  change (conj (M i j)*M i j).re=_
  rw [mul_comm,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

theorem frob_sq_eFrob (M:Matrix K K ℂ):‖M‖^2=eFrob M:=by
  rw [frob_sq_sum]
  rfl

theorem frob_flat_eNorm(M:Matrix I J ℂ):
    eNorm (fun p:I×J=>M p.1 p.2)=‖M‖:=by
  have e:=eNorm_sq (fun p:I×J=>M p.1 p.2)
  rw [mass,Fintype.sum_prod_type] at e
  simp only [Complex.normSq_eq_norm_sq] at e
  rw [←frob_sq_sum M] at e
  exact (sq_le_sq₀ (eNorm_nonneg _) (norm_nonneg _)).mp e.le |>.antisymm
    ((sq_le_sq₀ (norm_nonneg _) (eNorm_nonneg _)).mp e.ge)

theorem frob_pairing_bound(H E:Matrix K K ℂ)(hh:H.IsHermitian):
    |(H*E).trace.re|≤‖H‖*‖E‖:=by
  let u:K×K→ℂ:=fun p=>H p.1 p.2
  let v:K×K→ℂ:=fun p=>E p.1 p.2
  have ex:linf u v=(H*E).trace:=by
    rw [show (H*E).trace=(Hᴴ*E).trace by rw [hh.eq]]
    simp only [u,v,linf,dotProduct,Pi.star_apply,Complex.star_def,Matrix.trace,
      Matrix.diag_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_prod_type]
    rw [Finset.sum_comm]
  rw [←ex]
  exact (Complex.abs_re_le_norm _).trans (by
    simpa only [u,v,frob_flat_eNorm] using linf_cauchy u v)

theorem frob_left_contract(M:Matrix I J ℂ)(B:Matrix J K ℂ)
    (h:(1-Mᴴ*M).PosSemidef):‖M*B‖≤‖B‖:=by
  have p:0≤(Bᴴ*(1-Mᴴ*M)*B).trace.re:=
    (Complex.nonneg_iff.mp (h.conjTranspose_mul_mul_same B).trace_nonneg).1
  rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,Matrix.trace_sub,Complex.sub_re] at p
  have e:Bᴴ*(Mᴴ*M)*B=(M*B)ᴴ*(M*B):=by
    rw [Matrix.conjTranspose_mul];simp only [Matrix.mul_assoc]
  rw [e,←frob_sq_trace B,←frob_sq_trace (M*B)] at p
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)

theorem frob_near_id_isUnit(M:Matrix J J ℂ)(δ:ℝ)(hd:‖M-1‖≤δ)(hδ:δ<1):IsUnit M:=by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro u v huv
  have h0:M*ᵥ(u-v)=0:=by rw [Matrix.mulVec_sub,huv,sub_self]
  let B:Matrix J Unit ℂ:=Matrix.replicateCol Unit (u-v)
  have b0:M*B=0:=by
    ext i j
    change (M*ᵥ(u-v)) i=0
    rw [h0];rfl
  have e:B=(1-M)*B:=by rw [Matrix.sub_mul,Matrix.one_mul,b0,sub_zero]
  have le1:‖B‖≤δ*‖B‖:=by
    calc
      _=‖(1-M)*B‖:=congrArg norm e
      _≤‖1-M‖*‖B‖:=Matrix.frobenius_norm_mul _ _
      _≤_:=by rw [norm_sub_rev];exact mul_le_mul_of_nonneg_right hd (norm_nonneg _)
  have bn:‖B‖=0:=by
    by_contra hn
    have bp:0<‖B‖:=lt_of_le_of_ne (norm_nonneg _) (Ne.symm hn)
    have lt:=mul_lt_mul_of_pos_right hδ bp
    nlinarith
  have bz:B=0:=norm_eq_zero.mp bn
  apply sub_eq_zero.mp
  funext i
  exact congrFun (congrFun bz i) ()

theorem frob_near_id_inverse_right(M:Matrix J J ℂ)(B:Matrix I J ℂ)(δ:ℝ)
    (hd:‖M-1‖≤δ)(hδ:δ<1):‖B*M⁻¹‖≤‖B‖/(1-δ):=by
  have u:=frob_near_id_isUnit M δ hd hδ
  let C:Matrix I J ℂ:=B*M⁻¹
  have inv:M⁻¹*M=1:=M.nonsing_inv_mul (M.isUnit_iff_isUnit_det.mp u)
  have cm:C*M=B:=by unfold C;rw [Matrix.mul_assoc,inv,Matrix.mul_one]
  have e:C=B-C*(M-1):=by rw [Matrix.mul_sub,cm,Matrix.mul_one];abel
  have mb:‖C*(M-1)‖≤‖C‖*‖M-1‖:=Matrix.frobenius_norm_mul C (M-1)
  have mm:‖C‖*‖M-1‖≤‖C‖*δ:=mul_le_mul_of_nonneg_left hd (norm_nonneg C)
  have nc:‖C‖≤‖B‖+‖C‖*δ:=by
    calc
      _=‖B-C*(M-1)‖:=congrArg norm e
      _≤‖B‖+‖C*(M-1)‖:=norm_sub_le _ _
      _≤‖B‖+‖C‖*‖M-1‖:=add_le_add (le_refl (‖B‖)) mb
      _≤_:=add_le_add (le_refl (‖B‖)) mm
  apply (le_div_iff₀ (by linarith:0<1-δ)).2
  change ‖C‖*(1-δ)≤‖B‖
  nlinarith only [nc]

end
end SchmidtCollar
#print axioms SchmidtCollar.frob_left_contract
#print axioms SchmidtCollar.frob_near_id_inverse_right

