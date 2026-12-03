module
public import SpectralHoleCompression
public import PhysicalClipGeometry
public import ObliqueWitnessMargin
public import CompressedMoment

@[expose] public section
open Finset Matrix Complex PPTBoundary SchmidtTwo SchmidtK QubitCollar
open scoped BigOperators ComplexConjugate ComplexOrder Matrix.Norms.Frobenius
namespace SchmidtCollar
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
variable {A B I:Type*}[Fintype A][Fintype B][Fintype I]
  [DecidableEq A][DecidableEq B][DecidableEq I]

/-- A global two-block-positive operator has a unit vector with Rayleigh
score at least twice its Frobenius norm minus its trace. -/
theorem global_twoBP_rayleigh [Nonempty A][Nonempty B](H:Mat A B)
    (hh:H.IsHermitian)(hb:twoBP H)(ht:0<H.trace.re):
    ∃v:A×B→ℂ,mass v=1∧2*‖H‖-H.trace.re≤(ses H v v).re:=by
  let c:ℝ:=H.trace.re⁻¹
  let G:=c •H
  have hc:0<c:=inv_pos.mpr ht
  have hg:G.IsHermitian:=by
    unfold G Matrix.IsHermitian
    rw [Matrix.conjTranspose_smul,hh.eq]
    rfl
  have gt:G.trace.re=1:=by unfold G c;rw [Matrix.trace_smul,Complex.smul_re];exact inv_mul_cancel₀ ht.ne'
  have gb:=twoBP_scale H hb c hc.le
  change twoBP G at gb
  have gn:0<‖G‖:=by
    by_contra! no
    have e:G=0:=norm_eq_zero.mp (le_antisymm no (norm_nonneg _))
    simp [e] at gt
  let l:=hg.eigenvalues
  let U:=hg.eigenvectorUnitary
  have spec:G=specM U l:=canonical_spec G hg
  obtain ⟨p,_,pm⟩:=exists_max_image (univ:Finset (A×B)) l univ_nonempty
  have sq:‖G‖^2=∑i,l i^2:=by rw [frob_sq_eFrob,spec,specM_frob]
  have e:=first_comparison l (witness_spectral_condition G hg gb gt) p
    (fun i=>pm i (mem_univ i)) ‖G‖ gn sq
  let v:=spectralCol U p
  have rv:(ses G v v).re=l p:=by rw [spec];exact spectralCol_form U l p
  rw [←rv,show G=c •H from rfl,ses_smul_matrix,norm_smul,Real.norm_eq_abs,abs_of_pos hc] at e
  have ci:c*H.trace.re=1:=inv_mul_cancel₀ ht.ne'
  refine ⟨v,spectralCol_mass U p,?_⟩
  apply le_of_mul_le_mul_left ?_ hc
  nlinarith only [e,ci]

/-- The oblique map T whose covariance differs from a projection by
Frobenius norm at most ζ has squared norm distortion at most 1+ζ. -/
theorem oblique_mass_upper(Q P:Matrix (A×B) I ℂ)(hq:Qᴴ*Q=1)
    (ζ:ℝ)(hz:0≤ζ)(hE:‖oblique Q P*(oblique Q P)ᴴ-orthoCompProj Q‖≤ζ)
    (v:A×B→ℂ):mass (oblique Q P*ᵥv)≤(1+ζ)*mass v:=by
  let T:=oblique Q P
  let S:=orthoCompProj Q
  let E:=T*Tᴴ-S
  have sf(u:A×B→ℂ):(ses S u u).re≤mass u:=by
    have hs:(1-S).PosSemidef:=by
      have e:1-S=Q*Qᴴ:=by unfold S orthoCompProj;abel
      rw [e];exact Matrix.posSemidef_self_mul_conjTranspose Q
    have h:= (Complex.nonneg_iff.mp (hs.dotProduct_mulVec_nonneg u)).1
    change 0≤(ses (1-S) u u).re at h
    rw [ses_sub_matrix,Complex.sub_re] at h
    have e:ses 1 u u=linf u u:=by simp [ses,linf]
    rw [e,linf_mass,Complex.ofReal_re] at h
    linarith
  have hf(u:A×B→ℂ):mass (Tᴴ*ᵥu)≤(1+ζ)*mass u:=by
    rw [mass_adjoint_form]
    have e: (ses (T*Tᴴ) u u).re=(ses E u u).re+(ses S u u).re:=by
      unfold E;rw [ses_sub_matrix,Complex.sub_re];ring
    rw [e]
    have a: (ses E u u).re≤ζ*mass u:=
      (le_abs_self _).trans ((matrix_form_frob_bound E u).trans
        (mul_le_mul_of_nonneg_right hE (mass_nonneg _)))
    nlinarith only [a,sf u]
  let u:=T*ᵥv
  have hu:‖linf (Tᴴ*ᵥu) v‖=mass u:=by
    rw [linf_rect_adjoint,←show u=T*ᵥv from rfl,linf_mass,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (mass_nonneg _)]
  have c:=linf_cauchy (Tᴴ*ᵥu) v
  rw [hu] at c
  have cc:= (sq_le_sq₀ (mass_nonneg u) (mul_nonneg (eNorm_nonneg _) (eNorm_nonneg _))).mpr c
  rw [mul_pow,eNorm_sq,eNorm_sq] at cc
  have d:=mul_le_mul_of_nonneg_right (hf u) (mass_nonneg v)
  change mass u≤_
  by_cases h:mass u=0
  · rw [h];exact mul_nonneg (by linarith) (mass_nonneg v)
  · have pp:0<mass u:=lt_of_le_of_ne (mass_nonneg u) (Ne.symm h)
    apply le_of_mul_le_mul_left ?_ pp
    nlinarith only [cc,d]

/-- A near-common-factor hole allows a global two-block-positive pullback
of any relatively k-block-positive operator for k≥3. Its Frobenius norm
can only increase, while its trace and squared action distortion change
by at most ζ. This forces a nearly pure relative detector to have a
large *actual* positive eigenvalue. -/
theorem oblique_relative_near_one [Nonempty A][Nonempty B]{k:ℕ}(hk:3≤k)
    (Q P:Matrix (A×B) I ℂ)(hq:Qᴴ*Q=1)(hp:CommonColumns P)
    (δ ζ e:ℝ)(hd:‖P-Q‖≤δ)(hd1:δ<1)(hz:0≤ζ)(hz1:ζ<1)
    (hcast:(δ/(1-δ))^2≤ζ)
    (U:unitary (Mat A B))(g:A×B→ℝ)
    (hs:specM U g*orthoCompProj Q=specM U g)
    (hb:relativeKPositive k (orthoCompProj Q) (specM U g))
    (ht:(specM U g).trace.re=1)(hN:‖specM U g‖≤1)
    (hl:1-e≤‖specM U g‖):
    ∃p:A×B,1-2*e-2*ζ≤g p:=by
  let G:=specM U g
  let T:=oblique Q P
  let S:=orthoCompProj Q
  let E:=T*Tᴴ-S
  let J:=Tᴴ*G*T
  have gh:G.IsHermitian:=specM_herm U g
  have hu:=oblique_isUnit Q P hq hd hd1
  obtain ⟨hE,eb⟩:=oblique_covariance_error Q P hq hd hd1
  have eE:‖E‖≤ζ:=eb.trans hcast
  have jh:J.IsHermitian:=by
    unfold J Matrix.IsHermitian
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,gh.eq]
    rw [Matrix.mul_assoc]
  have form(v:A×B→ℂ):ses J v v=ses G (T*ᵥv) (T*ᵥv):=by
    change linf v ((Tᴴ*G*T)*ᵥv)=linf (T*ᵥv) (G*ᵥ(T*ᵥv))
    rw [←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,←linf_rect_adjoint Tᴴ v _,
      Matrix.conjTranspose_conjTranspose]
  have jb:twoBP J:=by
    intro v hv
    rw [form]
    exact hb _ (oblique_supported Q P hu _) (rankK_mono (by omega:3≤k)
      (oblique_rank_increase Q P hp (rankK_two.mpr hv)))
  have tr:J.trace.re=1+(G*E).trace.re:=by
    have eq:G*(T*Tᴴ)=G+G*E:=by
      unfold E
      rw [Matrix.mul_sub,show G*S=G from hs]
      abel
    have et:J.trace=(G*(T*Tᴴ)).trace:=by
      have z:=factor_compress_trace Tᴴ G
      rw [Matrix.conjTranspose_conjTranspose] at z
      exact z
    rw [et,eq,Matrix.trace_add,Complex.add_re,show G.trace.re=1 from ht]
  have pair:|(G*E).trace.re|≤ζ:=
    (frob_pairing_bound G E gh).trans (by
      calc
        ‖G‖*‖E‖≤‖G‖*ζ:=mul_le_mul_of_nonneg_left eE (norm_nonneg _)
        _≤1*ζ:=mul_le_mul_of_nonneg_right hN hz
        _=ζ:=one_mul _)
  have jp:0<J.trace.re:=by rw [tr];have a:=neg_le_of_abs_le pair;linarith
  have jt:J.trace.re≤1+ζ:=by rw [tr];linarith [le_abs_self (G*E).trace.re]
  have jn:‖G‖≤‖J‖:=by
    have mdom:(T*Tᴴ-(1:ℝ) •S).PosSemidef:=by rw [one_smul];exact hE
    have u:=matrix_moment_lower G (T*Tᴴ) S gh hs 1 zero_le_one mdom
    have eq:‖J‖^2=(G*(T*Tᴴ)*G*(T*Tᴴ)).trace.re:=by
      unfold J
      convert cross_factor_norm_sq Tᴴ Tᴴ G gh using 1 <;>
        rw [Matrix.conjTranspose_conjTranspose]
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rwa [one_pow,one_mul,←frob_sq_eFrob,←eq] at u
  obtain ⟨v,hv,vr⟩:=global_twoBP_rayleigh J jh jb jp
  obtain ⟨p,_,pg⟩:=exists_max_image (univ:Finset (A×B)) g univ_nonempty
  have gp:0≤g p:=by
    by_contra! h
    have z:∑i,g i≤∑i,(0:ℝ):=sum_le_sum fun i _=>(pg i (mem_univ i)).trans h.le
    rw [sum_const_zero,←specM_trace U g,ht] at z
    linarith
  have ga:g p≤1:=by
    have q:(g p)^2≤∑i,(g i)^2:=single_le_sum (fun i _=>sq_nonneg (g i)) (mem_univ p)
    rw [←specM_frob U g,←frob_sq_eFrob] at q
    exact ((sq_le_sq₀ gp (norm_nonneg _)).mp q).trans hN
  have up:=explicit_spectral_form_upper U g (g p) (fun i=>pg i (mem_univ i)) (T*ᵥv)
  have m:=oblique_mass_upper Q P hq ζ hz eE v
  rw [hv,mul_one] at m
  have upper:(ses J v v).re≤g p*(1+ζ):=by rw [form];exact up.trans (mul_le_mul_of_nonneg_left m gp)
  refine ⟨p,?_⟩
  nlinarith only [upper,vr,jt,jn,hl,mul_le_mul_of_nonneg_right ga hz]

end
end SchmidtCollar
#print axioms SchmidtCollar.oblique_relative_near_one
