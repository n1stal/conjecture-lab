module
public import SNkFrame
public import SNkSpectral
public import SN2Complete

@[expose] public section
open Matrix Finset Complex PPTBoundary QubitCollar
open scoped ComplexOrder ComplexConjugate BigOperators
namespace SchmidtTwo
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
variable {A B:Type*}[Fintype A][Fintype B][DecidableEq A][DecidableEq B]

theorem normalized_kBP_nonnegative {k:ℕ}(hk:3≤k)(kd:k<Fintype.card (A×B))
    (H X:Mat A B)(hh:H.IsHermitian)(hb:kBP k H)
    (ht:H.trace.re=1)(hx:X.PosSemidef)(hf:eFrob (X-1)≤(k:ℝ)):
    0≤(H*X).trace.re:=by
  let U:=hh.eigenvectorUnitary
  let M:Mat A B:=U
  let l:=hh.eigenvalues
  let Y:=Mᴴ*X*M
  let y (i:A×B):ℝ:=(Y i i).re
  have spec:H=specM U l:=by
    simpa [specM,U,l,Matrix.star_eq_conjTranspose,Unitary.conjStarAlgAut_apply,Function.comp_def] using hh.spectral_theorem
  have u1:Mᴴ*M=1:=U.property.1
  have u2:M*Mᴴ=1:=U.property.2
  have py:Y.PosSemidef:=hx.conjTranspose_mul_mul_same M
  have yp:∀i,0≤y i:=fun i=>(Complex.nonneg_iff.mp (py.diag_nonneg (i:=i))).1
  have fy:eFrob (Y-1)=eFrob (X-1):=by
    have eq:Y-1=Mᴴ*(X-1)*M:=by unfold Y;rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,u1]
    rw [eq]
    let V:unitary (Mat A B):=⟨Mᴴ,⟨by change Mᴴᴴ*Mᴴ=1;rw [conjTranspose_conjTranspose,u2],
      by change Mᴴ*Mᴴᴴ=1;rw [conjTranspose_conjTranspose,u1]⟩⟩
    have e:=unitary_frob V (X-1)
    change eFrob (Mᴴ*(X-1)*Mᴴᴴ)=eFrob (X-1) at e
    rwa [conjTranspose_conjTranspose] at e
  have normY:(∑i,(y i-1)^2)≤(k:ℝ):=by
    apply le_trans _ (fy.trans_le hf)
    unfold eFrob
    apply sum_le_sum;intro i _
    apply le_trans _ (single_le_sum (f:=fun j=>‖(Y-1) i j‖^2) (fun _ _=>sq_nonneg _) (mem_univ i))
    have g:((Y-1) i i).re=y i-1:=by simp [y,Matrix.one_apply]
    have e:=Complex.sq_norm_sub_sq_re ((Y-1) i i)
    rw [g] at e
    linarith [sq_nonneg ((Y-1) i i).im]
  have b:=gamma_spectral_radius k l y hk kd (witness_gamma_condition H hh hb ht) yp normY
  have tr:(H*X).trace.re=∑i,l i*y i:=by
    rw [spec]
    change (M*diagonal (fun i=>(l i:ℂ))*Mᴴ*X).trace.re=_
    have e:(M*diagonal (fun i=>(l i:ℂ))*Mᴴ*X).trace=(diagonal (fun i=>(l i:ℂ))*Y).trace:=by
      simp only [Matrix.mul_assoc,Y]
      rw [Matrix.trace_mul_comm M]
      simp only [Matrix.mul_assoc]
    rw [e,Matrix.trace,Complex.re_sum]
    apply sum_congr rfl;intro i _
    simp [Matrix.diag,Matrix.diagonal_mul,y,Complex.mul_re]
  rw [tr]
  exact b

/-- Full physical dual positivity at radius squared k, for all 3≤k<dim. -/
theorem kBP_ball_nonnegative {k:ℕ}(hk:3≤k)(kd:k<Fintype.card (A×B))
    (H X:Mat A B)(hh:H.IsHermitian)(hb:kBP k H)
    (hx:X.PosSemidef)(hf:eFrob (X-1)≤(k:ℝ)):0≤(H*X).trace.re:=by
  obtain ⟨ht,hs⟩:=twoBP_trace_nonnegative H hh (kBP_two (by omega) hb)
  by_cases hz:H.trace.re=0
  · rw [hz,zero_pow (by decide:2≠0)] at hs
    have he:H=0:=by
      ext i j
      have e:‖H i j‖^2≤eFrob H:=(single_le_sum (s:=univ) (fun j _=>sq_nonneg ‖H i j‖) (mem_univ j)).trans
        (single_le_sum (s:=univ) (fun k _=>sum_nonneg fun l _=>sq_nonneg ‖H k l‖) (mem_univ i))
      have n:‖H i j‖=0:=by nlinarith only [e,hs,norm_nonneg (H i j)]
      exact norm_eq_zero.mp n
    simp [he]
  let c:=H.trace.re⁻¹
  have cp:0<c:=inv_pos.mpr (lt_of_le_of_ne ht (Ne.symm hz))
  have hc:(c •H).IsHermitian:=by rw [Matrix.IsHermitian,conjTranspose_smul,hh.eq];rfl
  have ht1:(c •H).trace.re=1:=by rw [trace_smul,Complex.smul_re];exact inv_mul_cancel₀ hz
  have h:=normalized_kBP_nonnegative hk kd (c •H) X hc (kBP_scale H hb c cp.le) ht1 hx hf
  rw [Matrix.smul_mul,Matrix.trace_smul,Complex.smul_re] at h
  change 0≤c*(H*X).trace.re at h
  exact nonneg_of_mul_nonneg_right h cp
#print axioms kBP_ball_nonnegative
end
end SchmidtTwo

