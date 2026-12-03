module
public import EuclideanPhysicalNorm

@[expose] public section
open Finset Complex Matrix PPTBoundary SchmidtTwo
open scoped BigOperators ComplexConjugate ComplexOrder
namespace SchmidtCollar
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 700000
variable {A B:Type*}[Fintype A][DecidableEq A][Fintype B][DecidableEq B]

def bobContraction(q:A×B→ℂ)(b:B→ℂ):A→ℂ:=fun i=>∑j,q (i,j)*conj (b j)

theorem bobContraction_mass (q:A×B→ℂ)(b:B→ℂ):
    ses (reducedB q) b b=(mass (bobContraction q b):ℂ):=by
  have e:reducedB q=∑i:A,dyad (fun j=>q (i,j)) (fun j=>q (i,j)):=by
    ext j l
    simp [reducedB,Matrix.sum_apply,dyad,Matrix.vecMulVec_apply,Pi.star_apply,Complex.star_def]
  rw [e]
  simp only [ses,Matrix.sum_mulVec,dotProduct_sum,Complex.ofReal_sum,mass,dyad_mulVec_eq]
  apply sum_congr rfl
  intro i _
  rw [dotProduct_smul,smul_eq_mul]
  change linf (fun j=>q (i,j)) b * linf b (fun j=>q (i,j))=_
  have eq:linf b (fun j=>q (i,j))=bobContraction q b i:=by
    simp only [linf,dotProduct,Pi.star_apply,Complex.star_def,bobContraction,mul_comm]
  rw [←linf_conj b (fun j=>q (i,j)),eq]
  exact Complex.normSq_eq_conj_mul_self.symm

theorem bobContraction_inner (q:A×B→ℂ)(b:B→ℂ):
    linf (prodVec (bobContraction q b) b) q=(mass (bobContraction q b):ℂ):=by
  rw [←linf_mass]
  simp only [linf,dotProduct,Pi.star_apply,Complex.star_def,prodVec,map_mul,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  calc
    _=(conj (bobContraction q b i))*(∑j,q (i,j)*conj (b j)):=by
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro j _
      ring
    _=_:=rfl

theorem exists_unit_bob_large (q:A×B→ℂ)(c:ℝ)(h:¬(c •(1:Matrix B B ℂ)-reducedB q).PosSemidef):
    ∃b:B→ℂ,mass b=1∧c<(ses (reducedB q) b b).re:=by
  by_contra! hn
  have hh:(-reducedB q).IsHermitian:=(reducedB_psd q).isHermitian.neg
  have hs:∀b:B→ℂ,mass b=1→(1:Matrix B B ℂ)*ᵥb=b→-c≤(ses (-reducedB q) b b).re:=by
    intro b hb _
    have h1:=hn b hb
    have e:ses (-reducedB q) b b= -ses (reducedB q) b b:=by
      simp [ses,Matrix.neg_mulVec,dotProduct_neg]
    rw [e,Complex.neg_re]
    linarith
  have hp:=projector_unit_form_lower (-reducedB q) (1:Matrix B B ℂ)
    hh Matrix.isHermitian_one (by simp) (by simp) (by simp) (-c) hs
  have e: -reducedB q-(-c) •(1:Matrix B B ℂ)=c •1-reducedB q:=by rw [neg_smul,sub_neg_eq_add];abel
  exact h (e ▸hp)

/-- No Schmidt decomposition or ambient-dimension estimates are needed:
a failed reduced-state spectral gap gives a unit Bob contraction and
a phase-matched nearby unit product. -/
theorem near_product_of_small_gap (q:A×B→ℂ)(hq:mass q=1)
    {τ:ℝ}(ht:0≤τ)(ht':τ<1)(h:¬((1-τ) •(1:Matrix B B ℂ)-reducedB q).PosSemidef):
    ∃a:A→ℂ,∃b:B→ℂ,eNorm a=1∧eNorm b=1∧eNorm (q-prodVec a b)≤Real.sqrt (2*τ):=by
  obtain ⟨b,hb,hlarge⟩:=exists_unit_bob_large q (1-τ) h
  rw [bobContraction_mass,Complex.ofReal_re] at hlarge
  let v:=bobContraction q b
  let r:=eNorm v
  have hr0:0≤r:=eNorm_nonneg v
  have hr2:r^2>1-τ:=by unfold r;rw [eNorm_sq];exact hlarge
  have hr:0<r:=by nlinarith
  have hrn:(r:ℂ)≠0:=by exact_mod_cast hr.ne'
  let a:=((r:ℂ)⁻¹) •v
  have ha:eNorm a=1:=by
    unfold a
    rw [eNorm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
    change r⁻¹*r=1
    exact inv_mul_cancel₀ hr.ne'
  have hb1:eNorm b=1:=eNorm_unit hb
  have e:prodVec a b=((r:ℂ)⁻¹) •prodVec v b:=by
    funext p
    simp [a,prodVec,Pi.smul_apply,mul_assoc]
  have hi:linf (prodVec a b) q=(r:ℂ):=by
    rw [e,linf_smul_l,map_inv₀,Complex.conj_ofReal,bobContraction_inner,
      ←eNorm_sq (bobContraction q b),Complex.ofReal_pow]
    change (r:ℂ)⁻¹*(r:ℂ)^2=(r:ℂ)
    field_simp
  have hi':linf q (prodVec a b)=(r:ℂ):=by rw [←linf_conj,hi,Complex.conj_ofReal]
  have hp:eNorm (prodVec a b)=1:=by rw [eNorm_product,ha,hb1,one_mul]
  have hq1:=eNorm_unit hq
  have hr1:r≤1:=by
    have h1:=linf_cauchy q (prodVec a b)
    rw [hi',Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,hq1,hp,one_mul] at h1
    exact h1
  refine ⟨a,b,ha,hb1,?_⟩
  apply (sq_le_sq₀ (eNorm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (by positivity),eNorm_sub_pow,hq,←eNorm_sq (prodVec a b),hp,one_pow,hi',Complex.ofReal_re]
  nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hr1)]
end
end SchmidtCollar
#print axioms SchmidtCollar.near_product_of_small_gap
