module
public import FiniteNoiseBasis
public import FiniteTensorMoment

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
set_option maxHeartbeats 900000
abbrev NoiseTuple(n:ℕ):=Fin n→NoiseLabel
abbrev SampleTuple(n:ℕ):=Fin n→(Fin 6×Fin 8)

def tupleDegree {n:ℕ}(a:NoiseTuple n):ℕ:=∑i,labelDegree (a i)

def monoTensor {n:ℕ}(a:NoiseTuple n)(x:SampleTuple n):ℂ:=
  ∏i,monomialNoise (a i) (x i)

def triTensor {n:ℕ}(a b:NoiseTuple n):ℂ:=∏i,triCoeff (a i) (b i)

def orthCoeff {n:ℕ}(c:NoiseTuple n→ℂ)(b:NoiseTuple n):ℂ:=
  ∑a,c a*triTensor a b

theorem monoTensor_expand {n:ℕ}(a:NoiseTuple n)(x:SampleTuple n):
    monoTensor a x=∑b,triTensor a b*tensorBasis noiseBasis b x:=by
  unfold monoTensor triTensor tensorBasis
  simp_rw [noise_monomial_expansion]
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro b _
  rw [Finset.prod_mul_distrib]

theorem monoEval_expand {n:ℕ}(c:NoiseTuple n→ℂ)(x:SampleTuple n):
    familyEval monoTensor c x=familyEval (tensorBasis noiseBasis) (orthCoeff c) x:=by
  unfold familyEval orthCoeff
  simp_rw [monoTensor_expand,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

theorem triTensor_diag {n:ℕ}(a:NoiseTuple n):triTensor a a=1:=by
  simp [triTensor,triCoeff_diag]

theorem triTensor_component {n:ℕ}{a b:NoiseTuple n}(h:triTensor a b≠0)(i:Fin n):
    b i=a i ∨ labelDegree (b i)<labelDegree (a i):=
  triCoeff_degree (Finset.prod_ne_zero_iff.mp h i (mem_univ _))

theorem triTensor_degree_le {n:ℕ}{a b:NoiseTuple n}(h:triTensor a b≠0):
    tupleDegree b≤tupleDegree a:=by
  unfold tupleDegree
  apply sum_le_sum
  intro i _
  rcases triTensor_component h i with e|e
  · rw [e]
  · exact e.le

theorem triTensor_equal_degree {n:ℕ}{a b:NoiseTuple n}(h:triTensor a b≠0)
    (hd:tupleDegree a=tupleDegree b):a=b:=by
  have le(i:Fin n):labelDegree (b i)≤labelDegree (a i):=by
    rcases triTensor_component h i with e|e
    · rw [e]
    · exact e.le
  funext i
  rcases triTensor_component h i with e|e
  · exact e.symm
  · have lt:(∑j,labelDegree (b j))<∑j,labelDegree (a j):=
      sum_lt_sum (fun j _=>le j) ⟨i,mem_univ _,e⟩
    exact False.elim ((ne_of_lt lt) hd.symm)

theorem orthCoeff_degree {n d:ℕ}(c:NoiseTuple n→ℂ)(hc:∀a,c a≠0→tupleDegree a=d)
    {b:NoiseTuple n}(hb:d<tupleDegree b):orthCoeff c b=0:=by
  unfold orthCoeff
  apply sum_eq_zero
  intro a _
  by_cases ha:c a=0
  · rw [ha,zero_mul]
  · have z:triTensor a b=0:=by
      by_contra! z
      exact (not_le_of_gt hb) ((triTensor_degree_le z).trans_eq (hc a ha))
    rw [z,mul_zero]

theorem orthCoeff_top {n d:ℕ}(c:NoiseTuple n→ℂ)(hc:∀a,c a≠0→tupleDegree a=d)
    {b:NoiseTuple n}(hb:tupleDegree b=d):orthCoeff c b=c b:=by
  unfold orthCoeff
  rw [sum_eq_single b]
  · rw [triTensor_diag,mul_one]
  · intro a _ ab
    by_cases ha:c a=0
    · rw [ha,zero_mul]
    · have z:triTensor a b=0:=by
        by_contra! z
        exact ab (triTensor_equal_degree z ((hc a ha).trans hb.symm))
      rw [z,mul_zero]
  · simp

theorem supportCount_le_degree {n:ℕ}(a:NoiseTuple n):
    supportCount (0,0) a≤tupleDegree a:=by
  unfold supportCount tupleDegree
  apply sum_le_sum
  intro i _
  by_cases h:a i=(0,0)
  · simp [h,labelDegree]
  · rw [ite_eq_right h]
    rcases ha:a i with ⟨b,c⟩
    have q:¬(b.val=0∧c.val=0):=by
      intro ⟨hb,hc⟩
      apply h
      rw [ha]
      exact Prod.ext (Fin.ext hb) (Fin.ext hc)
    unfold labelDegree
    simp only
    omega

def tupleMonoWeight {n:ℕ}(a:NoiseTuple n):ℝ:=
  ∏i,holoWeight (a i).1*holoWeight (a i).2

theorem holoWeight_nonneg(i:Fin 3):0≤holoWeight i:=by
  unfold holoWeight;split_ifs <;> norm_num

theorem tupleMonoWeight_nonneg {n:ℕ}(a:NoiseTuple n):0≤tupleMonoWeight a:=
  prod_nonneg (fun i _=>mul_nonneg (holoWeight_nonneg _) (holoWeight_nonneg _))

theorem tuple_weight_ratio {n d:ℕ}(a:NoiseTuple n)(h:tupleDegree a≤d):
    (1/4:ℝ)^d*tupleMonoWeight a≤tensorWeight noiseWeight a:=by
  let w(p:NoiseLabel):ℝ:=if p=(0,0) then 1 else 1/4
  have h1(p:NoiseLabel):w p*(holoWeight p.1*holoWeight p.2)≤noiseWeight p:=by
    by_cases hp:p=(0,0)
    · subst p;norm_num [w,holoWeight,noiseWeight]
    · unfold w
      rw [ite_eq_right hp,←mul_assoc]
      exact noiseWeight_ratio p
  have p: (∏i,w (a i)*(holoWeight (a i).1*holoWeight (a i).2))≤tensorWeight noiseWeight a:=by
    unfold tensorWeight
    apply Finset.prod_le_prod₀
    · intro i _
      exact mul_nonneg (by unfold w;split_ifs <;> norm_num)
        (mul_nonneg (holoWeight_nonneg _) (holoWeight_nonneg _))
    · intro i _
      exact h1 _
  rw [Finset.prod_mul_distrib] at p
  have ww:(∏i,w (a i))=(1/4:ℝ)^(supportCount (0,0) a):=by
    unfold w supportCount
    rw [←Finset.prod_pow_eq_pow_sum]
    apply prod_congr rfl
    intro i _
    by_cases e:a i=(0,0) <;> simp [e]
  rw [ww] at p
  change (1/4:ℝ)^(supportCount (0,0) a)*tupleMonoWeight a≤_ at p
  have le: supportCount (0,0) a≤d:=(supportCount_le_degree a).trans h
  have powle:(1/4:ℝ)^d≤(1/4:ℝ)^(supportCount (0,0) a):=by
    conv_lhs => rw [show d=supportCount (0,0) a+(d-supportCount (0,0) a) by omega,pow_add]
    exact mul_le_of_le_one_right (pow_nonneg (by norm_num) _) (pow_le_one₀ (by norm_num) (by norm_num))
  exact (mul_le_mul_of_nonneg_right powle (tupleMonoWeight_nonneg a)).trans p

/-- The completely finite homogeneous moment coefficient estimate.
Every coordinate has exponents in {0,1,2}; the homogeneous total degree
is d, and the number n of coordinates is arbitrary. The constant is
independent of n. -/
theorem homogeneous_positive_moments (n d:ℕ)(c:NoiseTuple n→ℂ)
    (hc:∀a,c a≠0→tupleDegree a=d)
    (f:SampleTuple n→ℝ)(hf:∀x,0≤f x)
    (he:∀x,(f x:ℂ)=familyEval monoTensor c x):
    (1/4:ℝ)^d*(∑a,tupleMonoWeight a*normSq (c a))≤(52:ℝ)^(2*d)*(𝔼 x,f x)^2:=by
  let b:=orthCoeff c
  have hd(a:NoiseTuple n)(ha:b a≠0):supportCount (0,0) a≤d:=by
    apply (supportCount_le_degree a).trans
    by_contra! h
    exact ha (orthCoeff_degree c hc h)
  have eq(x:SampleTuple n):(f x:ℂ)=familyEval (tensorBasis noiseBasis) b x:=
    (he x).trans (monoEval_expand c x)
  have U:=tensor_nonnegative_mean_bound noiseBasis_orthogonal (0,0) noiseBasis00 noiseWeight_zero
    noiseWeight_nonneg n d b hd f hf eq
  have hcard:((Fintype.card (Fin 6×Fin 8):ℝ)+4)=52:=by norm_num
  rw [hcard,←pow_mul] at U
  have pr:=family_parseval (tensor_family_orthogonal noiseBasis_orthogonal n) b
  simp_rw [←eq,normSq_ofReal,←pow_two] at pr
  have lo:(1/4:ℝ)^d*(∑a,tupleMonoWeight a*normSq (c a))≤
      ∑a,tensorWeight noiseWeight a*normSq (b a):=by
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro a _
    by_cases ha:c a=0
    · simp [ha,mul_nonneg (tensorWeight_nonneg noiseWeight_nonneg a) (normSq_nonneg _)]
    · have e:=orthCoeff_top c hc (hc a ha)
      have e':b a=c a:=e
      rw [e',←mul_assoc]
      exact mul_le_mul_of_nonneg_right (tuple_weight_ratio a (hc a ha).le) (normSq_nonneg _)
  rw [←pr] at lo
  have U':(𝔼 x,(f x)^2)≤(52:ℝ)^(2*d)*(𝔼 x,f x)^2:=by
    simpa [Nat.mul_comm] using U
  exact lo.trans U'

#print axioms homogeneous_positive_moments
end
end SchmidtCollar
