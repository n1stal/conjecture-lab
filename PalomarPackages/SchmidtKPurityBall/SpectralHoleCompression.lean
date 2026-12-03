module
public import RelativeBP2Stability
public import NoClipTailData
public import ClipGeometry

@[expose] public section
open Finset Matrix Complex PPTBoundary SchmidtTwo SchmidtK QubitCollar
open scoped BigOperators ComplexConjugate ComplexOrder Matrix.Norms.Frobenius
namespace SchmidtCollar
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
variable {K A B:Type*}[Fintype K][Fintype A][Fintype B][DecidableEq K][DecidableEq A][DecidableEq B]

def spectralCol(U:unitary (Matrix K K ℂ))(p:K):K→ℂ:=fun i=>(U:Matrix K K ℂ) i p
theorem spectralCol_mass(U:unitary (Matrix K K ℂ))(p:K):mass (spectralCol U p)=1:=
  isometry_col_mass (U:Matrix K K ℂ) U.property.1 p
theorem spectralCol_eq_mulVec(U:unitary (Matrix K K ℂ))(p:K):
    (U:Matrix K K ℂ)*ᵥPi.single p 1=spectralCol U p:=by
  rw [Matrix.mulVec_single,MulOpposite.op_one,one_smul]
  funext i
  rfl

theorem spectralCol_ev(U:unitary (Matrix K K ℂ))(f:K→ℝ)(p:K):
    specM U f*ᵥspectralCol U p=(f p:ℂ) •spectralCol U p:=by
  let M:Matrix K K ℂ:=U
  have eq:specM U f*M=M*diagonal (fun i=>(f i:ℂ)):=by
    unfold specM
    rw [Matrix.mul_assoc (M*diagonal _),show Mᴴ*M=1 from U.property.1,Matrix.mul_one]
  rw [←spectralCol_eq_mulVec U p,Matrix.mulVec_mulVec,eq,←Matrix.mulVec_mulVec,
    Matrix.diagonal_mulVec_single,mul_one]
  have e:(Pi.single p (f p:ℂ):K→ℂ)=(f p:ℂ) •Pi.single p 1:=by
    funext i
    by_cases hi:i=p <;> simp [Pi.single_apply,hi]
  rw [e,Matrix.mulVec_smul]

theorem spectralCol_form(U:unitary (Matrix K K ℂ))(f:K→ℝ)(p:K):
    (ses (specM U f) (spectralCol U p) (spectralCol U p)).re=f p:=by
  change (linf (spectralCol U p) (specM U f*ᵥspectralCol U p)).re=f p
  rw [spectralCol_ev,linf_smul_r,linf_mass,spectralCol_mass,Complex.ofReal_one,mul_one,Complex.ofReal_re]

theorem explicit_spectral_form_upper(U:unitary (Matrix K K ℂ))(f:K→ℝ)(c:ℝ)
    (hc:∀i,f i≤c)(x:K→ℂ):(ses (specM U f) x x).re≤c*mass x:=by
  have h:(c •(1:Matrix K K ℂ)-specM U f).PosSemidef:=by
    rw [←specM_one U,specM_real_scale,specM_sub]
    exact specM_psd_real U _ (fun i=>by simpa using sub_nonneg.mpr (hc i))
  have hb:0≤(ses (c •(1:Matrix K K ℂ)-specM U f) x x).re:=
    (Complex.nonneg_iff.mp (h.dotProduct_mulVec_nonneg x)).1
  rw [ses_sub_matrix,Complex.sub_re,ses_smul_matrix] at hb
  have e:ses 1 x x=linf x x:=by simp [ses,linf]
  rw [e,linf_mass,Complex.ofReal_re] at hb
  linarith

theorem canonical_eig_bounded_by_input [Nonempty K](H:Matrix K K ℂ)(hh:H.IsHermitian)
    (U:unitary (Matrix K K ℂ))(f:K→ℝ)(h:H=specM U f)(p:K):
    ∃i:K,hh.eigenvalues p≤f i:=by
  obtain ⟨i,_,hmax⟩:=exists_max_image (univ:Finset K) f univ_nonempty
  refine ⟨i,?_⟩
  let v:=spectralCol hh.eigenvectorUnitary p
  have hv:mass v=1:=spectralCol_mass _ _
  have hs:H=specM hh.eigenvectorUnitary hh.eigenvalues:=by
    simpa [specM,Matrix.star_eq_conjTranspose,Unitary.conjStarAlgAut_apply,Function.comp_def] using hh.spectral_theorem
  have form:(ses H v v).re=hh.eigenvalues p:=by
    conv_lhs => rw [hs]
    exact spectralCol_form _ _ _
  have e:=explicit_spectral_form_upper U f (f i) (fun j=>hmax j (mem_univ j)) v
  rw [←h,form,hv,mul_one] at e
  exact e

theorem spectral_singleton_dyad(U:unitary (Matrix K K ℂ))(p:K):
    dyad (spectralCol U p) (spectralCol U p)=specM U (fun i=>if i=p then 1 else 0):=by
  rw [←spectralCol_eq_mulVec U p,rectangular_map_dyad]
  unfold specM
  have eq:dyad (Pi.single p 1:K→ℂ) (Pi.single p 1)=diagonal (fun i=>((if i=p then (1:ℝ) else 0):ℂ)):=by
    ext i j
    by_cases hi:i=p <;> by_cases hj:j=p
    · subst i;subst j;simp [dyad_apply,Pi.single_apply,Matrix.diagonal_apply]
    · subst i;simp [dyad_apply,Pi.single_apply,Matrix.diagonal_apply,hj,Ne.symm hj]
    · subst j;simp [dyad_apply,Pi.single_apply,Matrix.diagonal_apply,hi,Ne.symm hi]
    · by_cases hij:i=j <;> simp [dyad_apply,Pi.single_apply,Matrix.diagonal_apply,hi,hj,hij]
  rw [eq]
  apply congrArg (fun D:Matrix K K ℂ=>(U:Matrix K K ℂ)*D*(U:Matrix K K ℂ)ᴴ)
  apply congrArg Matrix.diagonal
  funext i
  by_cases hi:i=p <;> simp [hi]

theorem spectral_singleton_hole(U:unitary (Matrix K K ℂ))(p:K):
    holeProj (spectralCol U p)=specM U (fun i=>if i=p then 0 else 1):=by
  unfold holeProj
  rw [spectral_singleton_dyad,←specM_one U,specM_sub]
  congr 1
  funext i
  by_cases hi:i=p <;> simp [hi]

/-- Normalized original spectral residual after a one-dimensional hole.
The relative BP₂ stability theorem is applied to the actual physical
compressed witness, not to a proxy eigenvalue list. -/
theorem relative_single_hole_top [Nonempty A][Nonempty B]
    (U:unitary (Mat A B))(l:A×B→ℝ)(h:twoBP (specM U l))(p:A×B)
    (T R:ℝ)(hT:T=∑i∈univ.erase p,l i)(hR:R=∑i∈univ.erase p,l i^2)
    (Tp:0<T)(Rp:0<R)(δ:ℝ)(hδ:0≤δ)
    (hL:1≤T^2/R)(hLu:T^2/R≤1+δ)
    (hErr:relativeStabilityError δ<1):
    ∃i∈univ.erase p,1-relativeStabilityError δ≤l i/T:=by
  let q:=spectralCol U p
  let P:=holeProj q
  let H:=specM U l
  let g(i:A×B):ℝ:=if i=p then 0 else l i/T
  let G:=specM U g
  have hq:mass q=1:=spectralCol_mass U p
  have hp:P=specM U (fun i=>if i=p then 0 else 1):=spectral_singleton_hole U p
  have hg:G.IsHermitian:=specM_herm U g
  have hGp:G*P=G:=by
    unfold G
    rw [hp,specM_mul]
    congr 1
    funext i
    by_cases hi:i=p <;> simp [g,hi]
  have eq:G=(1/T:ℝ) •(P*H*P):=by
    unfold G H
    rw [hp,specM_mul,specM_mul,specM_real_scale]
    congr 1
    funext i
    by_cases hi:i=p <;> simp [g,hi,div_eq_mul_inv,mul_comm]
  have hBP:relativeKPositive 2 P G:=by
    intro z hz hr
    rw [eq,ses_smul_matrix,projector_compression_form P H (holeProj_hermitian q),hz]
    exact mul_nonneg (one_div_nonneg.mpr Tp.le) (h _ (rankK_two.mp hr))
  have htr:G.trace.re=1:=by
    unfold G
    rw [specM_trace]
    rw [split_sum p g]
    have e:(∑i∈univ.erase p,g i)=∑i∈univ.erase p,l i/T:=by
      apply sum_congr rfl
      intro i hi
      simp [g,(mem_erase.mp hi).1]
    rw [e,←Finset.sum_div,←hT,show g p=0 by simp [g],zero_add,div_self Tp.ne']
  have hnorm:eFrob G=R/T^2:=by
    unfold G
    rw [specM_frob,split_sum p (fun i=>(g i)^2)]
    have e:(∑i∈univ.erase p,(g i)^2)=∑i∈univ.erase p,l i^2/T^2:=by
      apply sum_congr rfl
      intro i hi
      simp [g,(mem_erase.mp hi).1,div_pow]
    rw [e,←Finset.sum_div,←hR,show g p=0 by simp [g],zero_pow (by decide:2≠0),zero_add]
  have e0:0≤1-R/T^2:=by
    have e1:R≤T^2:=by
      have h1:1*R≤T^2:=(le_div_iff₀ Rp).mp hL
      simpa using h1
    exact sub_nonneg.mpr ((div_le_one (sq_pos_of_pos Tp)).mpr e1)
  have ebd:1-R/T^2≤δ:=by
    have h1:R≤T^2:=by
      have h1:1*R≤T^2:=(le_div_iff₀ Rp).mp hL
      simpa using h1
    have h2:T^2≤(1+δ)*R:=(div_le_iff₀ Rp).mp hLu
    have h3:T^2-R≤δ*T^2:=by nlinarith only [h2,mul_le_mul_of_nonneg_left h1 hδ]
    have e:(1-R/T^2)=(T^2-R)/T^2:=by field_simp [Tp.ne']
    rw [e]
    exact (div_le_iff₀ (sq_pos_of_pos Tp)).mpr h3
  obtain ⟨j,hj⟩:=relative_BP2_top q hq G hg hGp hBP htr
  rw [hnorm] at hj
  obtain ⟨i,hi⟩:=canonical_eig_bounded_by_input G hg U g rfl j
  have err:=relativeStabilityError_mono e0 ebd
  have hval:1-relativeStabilityError δ≤g i:=by linarith
  have hne:i≠p:=by
    intro eq
    subst i
    simp [g] at hval
    linarith
  exact ⟨i,mem_erase.mpr ⟨hne,mem_univ _⟩,by simpa [g,hne] using hval⟩

theorem relative_single_hole_one_hot [Nonempty A][Nonempty B]
    (U:unitary (Mat A B))(l:A×B→ℝ)(h:twoBP (specM U l))(p:A×B)
    (T R:ℝ)(hT:T=∑i∈univ.erase p,l i)(hR:R=∑i∈univ.erase p,l i^2)
    (Tp:0<T)(Rp:0<R)(δ:ℝ)(hδ:0≤δ)
    (hL:1≤T^2/R)(hLu:T^2/R≤1+δ)(hErr:relativeStabilityError δ<1):
    ∃i∈univ.erase p,
      (∑j∈univ.erase p,((T/R)*l j-(if j=i then 1 else 0))^2)≤δ+2*relativeStabilityError δ:=by
  obtain ⟨i,hi,hv⟩:=relative_single_hole_top U l h p T R hT hR Tp Rp δ hδ hL hLu hErr
  let y(j:A×B):ℝ:=(T/R)*l j
  have eq:y i=(T^2/R)*(l i/T):=by unfold y;field_simp [Tp.ne']
  have yp:1-relativeStabilityError δ≤y i:=by
    have p:0≤l i/T:=by linarith
    rw [eq]
    exact hv.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hL p)
  have ys:(∑j∈univ.erase p,(y j)^2)=T^2/R:=by
    unfold y
    simp_rw [mul_pow,←Finset.mul_sum]
    rw [←hR]
    field_simp [Rp.ne']
  refine ⟨i,hi,?_⟩
  change (∑j∈univ.erase p,(y j-(if j=i then 1 else 0))^2)≤_
  rw [single_hot_distance _ y i hi,ys]
  linarith
end
end SchmidtCollar
#print axioms SchmidtCollar.relative_single_hole_one_hot
