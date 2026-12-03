module
public import FiniteHoleWitness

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
set_option maxHeartbeats 900000
variable {K Ω:Type*}[Fintype K][DecidableEq K][Fintype Ω][Nonempty Ω]

theorem covariance_scale (c:ℂ)(z:Ω→K→ℂ):
    covariance (fun x=>c •z x)=normSq c •covariance z:=by
  ext i j
  rw [Matrix.smul_apply,Complex.real_smul]
  unfold covariance
  simp only [Pi.smul_apply,smul_eq_mul,map_mul]
  rw [Finset.mul_expect]
  apply expect_congr rfl
  intro x _
  rw [Complex.normSq_eq_conj_mul_self]
  ring

theorem expect_fin_two (f:Fin 2→ℂ):
    (𝔼 i,f i)=(f 0+f 1)/2:=by
  rw [Fintype.expect_eq_sum_div_card,Fin.sum_univ_two,Fintype.card_fin]
  norm_num

def holeFrameScale:ℂ:=(Real.sqrt (1/2):ℂ)
theorem holeFrameScale_norm: normSq holeFrameScale=1/2:=by
  unfold holeFrameScale
  rw [Complex.normSq_ofReal,←pow_two,Real.sq_sqrt (by norm_num)]

variable {A B:Type*}[Fintype A][DecidableEq A][Fintype B][DecidableEq B]
abbrev HoleFrameSample(A B:Type*):=Fin 2×ChartSample A B×ChartSample B A

def holeFrameVec(q:A×B→ℂ)(x:HoleFrameSample A B):A×B→ℂ:=
  if x.1=0 then holeFrameScale •finiteChartA q x.2.1
  else holeFrameScale •finiteChartB q x.2.2

theorem scaled_product {z:A×B→ℂ}(c:ℂ)(h:∃a:A→ℂ,∃b:B→ℂ,z=prodVec a b):
    ∃a:A→ℂ,∃b:B→ℂ,c •z=prodVec a b:=by
  obtain ⟨a,b,rfl⟩:=h
  refine ⟨c •a,b,?_⟩
  funext p
  simp [prodVec,Pi.smul_apply,smul_eq_mul,mul_assoc]

theorem holeFrameVec_product (q:A×B→ℂ)(x:HoleFrameSample A B):
    ∃a:A→ℂ,∃b:B→ℂ,holeFrameVec q x=prodVec a b:=by
  unfold holeFrameVec
  split_ifs
  · exact scaled_product holeFrameScale (finiteChartA_product q _)
  · exact scaled_product holeFrameScale (finiteChartB_product q _)

theorem holeFrameVec_orthogonal (q:A×B→ℂ)(x:HoleFrameSample A B):
    linf q (holeFrameVec q x)=0:=by
  unfold holeFrameVec
  split_ifs
  · simp [finiteChartA_orthogonal]
  · simp [finiteChartB_orthogonal]

theorem covariance_equal_mixture {X Y:Type*}[Fintype X][Fintype Y][Nonempty X][Nonempty Y]
    (f:X→K→ℂ)(g:Y→K→ℂ):
    covariance (fun p:Fin 2×X×Y=>if p.1=0 then f p.2.1 else g p.2.2)=
      (1/2:ℝ) •(covariance f+covariance g):=by
  ext i j
  rw [Matrix.smul_apply,Matrix.add_apply,Complex.real_smul]
  unfold covariance
  rw [expect_prod_complex,expect_fin_two]
  simp only [ite_eq_left (rfl:(0:Fin 2)=0),show (1:Fin 2)≠0 by decide,ite_false,ite_true]
  rw [expect_prod_complex (fun p:X×Y=>f p.1 i*conj (f p.1 j)),
      expect_prod_complex (fun p:X×Y=>g p.2 i*conj (g p.2 j))]
  simp only [Fintype.expect_const]
  norm_num
  ring

/-- Exact isotropic product frame on the entire rank-one hole,
formed by mixing the two finite chart families equally. -/
theorem holeFrameCovariance (q:A×B→ℂ)(hq:SchmidtTwo.mass q=1):
    covariance (holeFrameVec q)=holeProj q:=by
  have e:covariance (holeFrameVec q)=
      (1/2:ℝ) •(covariance (fun x=>holeFrameScale •finiteChartA q x)+
        covariance (fun x=>holeFrameScale •finiteChartB q x)):=
    covariance_equal_mixture (fun x=>holeFrameScale •finiteChartA q x)
      (fun x=>holeFrameScale •finiteChartB q x)
  rw [e,covariance_scale,covariance_scale,holeFrameScale_norm,←smul_add,
    finiteChart_covariance_sum,hq,one_smul]
  change (1/2:ℝ) •((1/2:ℝ) •((4:ℝ) •holeProj q))=holeProj q
  rw [smul_smul,smul_smul]
  norm_num

abbrev FullProductSample(A B:Type*):=(A→NoiseΩ)×(B→NoiseΩ)
def fullProductVec(s:FullProductSample A B):A×B→ℂ:=prodVec (noiseVec s.1) (noiseVec s.2)

theorem fullProductCovariance:covariance (fullProductVec (A:=A) (B:=B))=1:=by
  ext ⟨i,j⟩ ⟨k,l⟩
  unfold covariance fullProductVec
  have e(s:FullProductSample A B):
      prodVec (noiseVec s.1) (noiseVec s.2) (i,j)*
       conj (prodVec (noiseVec s.1) (noiseVec s.2) (k,l))=
      (noiseVec s.1 i*conj (noiseVec s.1 k))*(noiseVec s.2 j*conj (noiseVec s.2 l)):=by
    simp [prodVec,map_mul]
    ring
  simp_rw [e]
  rw [expect_pair_mul (fun x=>noiseVec x i*conj (noiseVec x k))
      (fun y=>noiseVec y j*conj (noiseVec y l)),noise_iid_second,noise_iid_second]
  by_cases h:i=k <;> by_cases e:j=l <;> simp [Matrix.one_apply,Prod.ext_iff,h,e]

abbrev FullProductVar(A B:Type*):=A⊕B
def fullProductOn (x:FullProductVar A B→NoiseΩ):A×B→ℂ:=
  fullProductVec (Equiv.sumArrowEquivProdArrow A B NoiseΩ x)
theorem fullProductOn_covariance:covariance (fullProductOn (A:=A) (B:=B))=1:=by
  rw [←fullProductCovariance (A:=A) (B:=B)]
  ext i j
  unfold covariance fullProductOn
  exact Fintype.expect_equiv (Equiv.sumArrowEquivProdArrow A B NoiseΩ) _ _ (fun x=>rfl)

def productSlots(u:A×B):Fin 2→FullProductVar A B:=![Sum.inl u.1,Sum.inr u.2]
theorem productSlots_bound (u:A×B)(r:FullProductVar A B):slotCount (productSlots u) r≤2:=by
  unfold slotCount
  rw [Fin.sum_univ_two]
  split_ifs <;> omega

def productExponent(u:A×B):FullProductVar A B→Fin 3:=
  slotExponent (productSlots u) (productSlots_bound u)
theorem productExponent_mono (u:A×B)(x:FullProductVar A B→NoiseΩ):
    varMono (productExponent u) x=noise (x (Sum.inl u.1))*noise (x (Sum.inr u.2)):=by
  unfold productExponent
  rw [slotExponent_mono,Fin.prod_univ_two]
  rfl

theorem fullProduct_holo:HoloPoly 2 (fullProductOn (A:=A) (B:=B)):=by
  let v(u:A×B):A×B→ℂ:=Pi.single u 1
  have eq(x:FullProductVar A B→NoiseΩ):fullProductOn x=∑u,varMono (productExponent u) x •v u:=by
    funext p
    rw [Finset.sum_apply,Finset.sum_eq_single p]
    · rw [productExponent_mono]
      change noise (x (Sum.inl p.1))*noise (x (Sum.inr p.2))=_
      simp [v,Pi.smul_apply,smul_eq_mul]
    · intro u _ hu
      simp [v,Pi.single_apply,Ne.symm hu]
    · simp
  obtain ⟨c,hc,he⟩:=holo_of_terms 2 productExponent v (fun u _=>slotExponent_degree _ _)
  exact ⟨c,hc,fun x=>(eq x).trans (he x)⟩

#print axioms holeFrameCovariance
#print axioms fullProductCovariance
#print axioms fullProduct_holo
end
end SchmidtCollar
