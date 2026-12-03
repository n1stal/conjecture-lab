module
public import FiniteNoiseMoments
public import FiniteOrthogonalMoment
public import Mathlib.Tactic.LinearCombination

@[expose] public section
open Finset Complex
open scoped BigOperators ComplexConjugate
namespace SchmidtCollar
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option maxHeartbeats 1200000

abbrev NoiseLabel:=Fin 3×Fin 3

def labelDegree (p:NoiseLabel):ℕ:=p.1.val+p.2.val

def radialCoeff (p:NoiseLabel)(i:Fin 6):ℝ:=
  let R:=radiusSq i
  if p.1=p.2 then
    if p.1=0 then 1 else if p.1=1 then R-1 else R^2-3*R+1
  else if labelDegree p=1 then Real.sqrt R
  else if labelDegree p=2 then R
  else Real.sqrt R*(R-2)

def noiseBasis (p:NoiseLabel)(x:Fin 6×Fin 8):ℂ:=
  (radialCoeff p x.1:ℂ)*((phase8 x.2)^p.1.val*(conj (phase8 x.2))^p.2.val)

def noiseWeight (p:NoiseLabel):ℝ:=
  if p=(2,0) ∨ p=(0,2) then 2 else 1

theorem noiseWeight_nonneg (p:NoiseLabel):0≤noiseWeight p:=by
  unfold noiseWeight;split_ifs <;> norm_num

theorem radialGram (p q:NoiseLabel)
    (he:p.2.val+q.1.val=p.1.val+q.2.val):
    (𝔼 i:Fin 6,radialCoeff p i*radialCoeff q i)=if p=q then noiseWeight p else 0:=by
  rcases p with ⟨a,b⟩
  rcases q with ⟨c,d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> norm_num at he
  all_goals
    rw [Fintype.expect_eq_sum_div_card]
    norm_num [radialCoeff,labelDegree,noiseWeight,radiusSq,Fin.sum_univ_succ]
    try nlinarith only [Real.sq_sqrt (by norm_num:0≤(3:ℝ))]

theorem noiseBasis_orthogonal:OrthogonalFamily noiseBasis noiseWeight:=by
  intro p q
  rw [expect_prod_complex]
  have e(i:Fin 6)(j:Fin 8):conj (noiseBasis p (i,j))*noiseBasis q (i,j)=
      ((radialCoeff p i*radialCoeff q i:ℝ):ℂ)*
      ((phase8 j)^(p.2.val+q.1.val)*(conj (phase8 j))^(p.1.val+q.2.val)):=by
    simp only [noiseBasis,map_mul,map_pow,Complex.conj_ofReal,Complex.conj_conj,Complex.ofReal_mul,pow_add]
    ring
  have hp:p.2.val+q.1.val≤4:=by omega
  have hq:p.1.val+q.2.val≤4:=by omega
  simp_rw [e,←Finset.mul_expect,phase8_mixed_expect _ _ hp hq]
  by_cases he:p.2.val+q.1.val=p.1.val+q.2.val
  · simp only [he,ite_true,mul_one]
    rw [←expect_ofReal,radialGram p q he]
    by_cases h:p=q <;> simp [h]
  · have h:p≠q:=by intro h;subst q;apply he;omega
    simp [he,h]

theorem noiseBasis00 (x:Fin 6×Fin 8):noiseBasis (0,0) x=1:=by
  norm_num [noiseBasis,radialCoeff,labelDegree]

theorem noiseBasis10 (x:Fin 6×Fin 8):noiseBasis (1,0) x=noise x:=by
  norm_num [noiseBasis,radialCoeff,labelDegree,noise]

theorem noiseBasis01 (x:Fin 6×Fin 8):noiseBasis (0,1) x=conj (noise x):=by
  norm_num [noiseBasis,radialCoeff,labelDegree,noise,map_mul,Complex.conj_ofReal]

theorem noiseBasis20 (x:Fin 6×Fin 8):noiseBasis (2,0) x=(noise x)^2:=by
  norm_num [noiseBasis,radialCoeff,labelDegree,noise,mul_pow]
  rw [←Complex.ofReal_pow,Real.sq_sqrt (radiusSq_nonneg _)]
  exact Or.inl rfl

theorem noiseBasis02 (x:Fin 6×Fin 8):noiseBasis (0,2) x=(conj (noise x))^2:=by
  norm_num [noiseBasis,radialCoeff,labelDegree,noise,map_mul,Complex.conj_ofReal,mul_pow]
  rw [←Complex.ofReal_pow,Real.sq_sqrt (radiusSq_nonneg _)]
  exact Or.inl rfl

theorem noiseBasis11 (x:Fin 6×Fin 8):noiseBasis (1,1) x=(radiusSq x.1-1:ℝ):=by
  norm_num [noiseBasis,radialCoeff,labelDegree,phase8_mul_conj]

theorem noiseBasis22 (x:Fin 6×Fin 8):noiseBasis (2,2) x=(radiusSq x.1^2-3*radiusSq x.1+1:ℝ):=by
  norm_num [noiseBasis,radialCoeff,labelDegree]
  rw [←mul_pow,phase8_mul_conj,one_pow,mul_one]

theorem noiseBasis21 (x:Fin 6×Fin 8):noiseBasis (2,1) x=noise x*(radiusSq x.1-2:ℝ):=by
  norm_num [noiseBasis,radialCoeff,labelDegree,noise]
  have e:(phase8 x.2)^2*conj (phase8 x.2)=phase8 x.2:=by
    rw [pow_two,mul_assoc,phase8_mul_conj,mul_one]
  rw [e]
  ring

theorem noiseBasis12 (x:Fin 6×Fin 8):noiseBasis (1,2) x=conj (noise x)*(radiusSq x.1-2:ℝ):=by
  norm_num [noiseBasis,radialCoeff,labelDegree,noise,map_mul,Complex.conj_ofReal]
  have e:phase8 x.2*(conj (phase8 x.2))^2=conj (phase8 x.2):=by
    rw [pow_two,←mul_assoc,phase8_mul_conj,one_mul]
  rw [e]
  ring

def monomialNoise (p:NoiseLabel)(x:Fin 6×Fin 8):ℂ:=
   (noise x)^p.1.val*(conj (noise x))^p.2.val

/-- Exact upper-triangular expansion: only monomials with the same
phase character and lower total degree can occur below the leading one. -/
def triCoeff (p q:NoiseLabel):ℂ:=
  if q=p then 1
  else if p=(1,1) ∧ q=(0,0) then 1
  else if p=(2,1) ∧ q=(1,0) then 2
  else if p=(1,2) ∧ q=(0,1) then 2
  else if p=(2,2) ∧ q=(1,1) then 3
  else if p=(2,2) ∧ q=(0,0) then 2
  else 0

theorem triCoeff_diag (p:NoiseLabel):triCoeff p p=1:=by simp [triCoeff]

theorem triCoeff_degree {p q:NoiseLabel}(h:triCoeff p q≠0):
    q=p ∨ labelDegree q<labelDegree p:=by
  unfold triCoeff at h
  split_ifs at h with a b c d e f
  · exact Or.inl a
  all_goals
    first
    | exact False.elim (h rfl)
    | right
      first | rw [b.1,b.2] | rw [c.1,c.2] | rw [d.1,d.2] | rw [e.1,e.2] | rw [f.1,f.2]
      try norm_num [labelDegree]

theorem noise_monomial_expansion (p:NoiseLabel)(x:Fin 6×Fin 8):
    monomialNoise p x=∑q,triCoeff p q*noiseBasis q x:=by
  have h:(noise x)*conj (noise x)=(radiusSq x.1:ℂ):=by rw [Complex.mul_conj,noise_normSq]
  rcases p with ⟨a,b⟩
  fin_cases a <;> fin_cases b
  all_goals
    norm_num [monomialNoise,triCoeff,Fintype.sum_prod_type,Fin.sum_univ_succ,
      noiseBasis00,noiseBasis01,noiseBasis02,noiseBasis10,noiseBasis11,
      noiseBasis12,noiseBasis20,noiseBasis21,noiseBasis22]
  all_goals
    try exact h
    try (rw [h];ring)
    try (rw [←mul_pow,h];ring)
    try (linear_combination (noise x)*h)
    try (linear_combination (conj (noise x))*h)
    try (linear_combination (noise x*conj (noise x)+↑(radiusSq x.1))*h)

def holoWeight (a:Fin 3):ℝ:=if a=2 then 2 else 1

theorem noiseWeight_ratio (p:NoiseLabel):
    (1/4:ℝ)*holoWeight p.1*holoWeight p.2≤noiseWeight p:=by
  rcases p with ⟨a,b⟩
  fin_cases a <;> fin_cases b <;> norm_num [noiseWeight,holoWeight]

theorem noiseWeight_zero:noiseWeight (0,0)=1:=by norm_num [noiseWeight]

#print axioms noiseBasis_orthogonal
#print axioms noise_monomial_expansion
#print axioms triCoeff_degree
#print axioms noiseWeight_ratio
end
end SchmidtCollar
