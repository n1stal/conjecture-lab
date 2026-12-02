module

public import NaturalEigen
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

-- These six options govern style-only diagnostics, not kernel or axiom checking.
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace Pancake
open scoped BigOperators ComplexConjugate ComplexOrder
open Finset Matrix Complex
noncomputable section
set_option maxHeartbeats 1500000

def degreeSqrt {n:ℕ}(i:Fin n):ℝ := Real.sqrt (i.val+ 1)

theorem degreeSqrt_pos {n:ℕ}(i:Fin n):0< degreeSqrt i:=by
  unfold degreeSqrt
  positivity

theorem degreeSqrt_sq {n:ℕ}(i:Fin n):
    (degreeSqrt i)^2=(i.val+ 1:ℝ):=by
  unfold degreeSqrt
  exact Real.sq_sqrt (by positivity)

def normalizedH (n:ℕ):Matrix (Fin n) (Fin n) ℂ :=
  fun i j=>natH n i j / ((degreeSqrt i:ℂ)*(degreeSqrt j:ℂ))

theorem normalizedH_hermitian (n:ℕ):(normalizedH n).IsHermitian:=by
  apply Matrix.IsHermitian.ext
  intro i j
  have h : n-1≤ i.val+ j.val ↔ n-1≤ j.val+ i.val :=by rw [Nat.add_comm]
  by_cases hij:n-1≤ i.val+ j.val
  · simp [normalizedH,natH,hij,h.mp hij,mul_comm]
  · have hji:¬n-1≤j.val+i.val:=fun hh=>hij (h.mpr hh)
    simp only [normalizedH,natH,ite_eq_right hij,ite_eq_right hji,zero_div,star_zero]

theorem normalizedH_eval {n:ℕ}(v:Fin n→ℂ)(i:Fin n):
    (normalizedH n*ᵥv) i =
      (degreeSqrt i:ℂ)⁻¹ * ∑ j:Fin n,if n-1≤ i.val+ j.val then v j/(degreeSqrt j:ℂ) else 0 :=by
  unfold Matrix.mulVec dotProduct normalizedH natH
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  by_cases hij:n-1≤ i.val+ j.val
  · simp only [ite_eq_left hij]
    have hi:(degreeSqrt i:ℂ)≠0:=by exact_mod_cast (degreeSqrt_pos i).ne'
    have hj:(degreeSqrt j:ℂ)≠0:=by exact_mod_cast (degreeSqrt_pos j).ne'
    field_simp
  · simp [hij]

theorem normalizedH_eigen_exact {n:ℕ}(i:Fin n):
    ∃k:Fin n, ((normalizedH_hermitian n).eigenvalues i:ℂ)=
      (-1:ℂ)^k.val/((k.val+ 1:ℕ):ℂ):=by
  let h:=normalizedH_hermitian n
  let v:Fin n→ℂ := h.eigenvectorBasis i
  let x:Fin n→ℂ := fun j=>v j/(degreeSqrt j:ℂ)
  have hv:v≠0:=by
    intro he
    have hv0:h.eigenvectorBasis i=(0:EuclideanSpace ℂ (Fin n)):=by
      apply PiLp.ext
      intro j
      exact congrFun he j
    have hh:=h.eigenvectorBasis.orthonormal.1 i
    rw [hv0,norm_zero] at hh
    norm_num at hh
  have hx:x≠0:=by
    intro he
    apply hv
    funext j
    have hj:(degreeSqrt j:ℂ)≠0:=by exact_mod_cast (degreeSqrt_pos j).ne'
    have hh:=congrFun he j
    change v j/(degreeSqrt j:ℂ)=0 at hh
    exact (div_eq_zero_iff.mp hh).resolve_right hj
  apply weighted_eigen_exact x hx
  intro j
  have hh:=congrFun (h.mulVec_eigenvectorBasis i) j
  change (normalizedH n*ᵥv) j=(h.eigenvalues i:ℂ)*v j at hh
  rw [normalizedH_eval] at hh
  change (degreeSqrt j:ℂ)⁻¹*(∑ k:Fin n,if n-1≤ j.val+ k.val then x k else 0)=
    (h.eigenvalues i:ℂ)*v j at hh
  have hs:(degreeSqrt j:ℂ)≠0:=by exact_mod_cast (degreeSqrt_pos j).ne'
  have hsq:(degreeSqrt j:ℂ)^2=((j.val+ 1:ℕ):ℂ):=by
    exact_mod_cast degreeSqrt_sq j
  change _ = (h.eigenvalues i:ℂ)*((j.val+ 1:ℕ):ℂ)*(v j/(degreeSqrt j:ℂ))
  rw [←hsq]
  field_simp [hs] at hh ⊢
  linear_combination hh

theorem normalizedH_eigen_bounds {n:ℕ}(i:Fin n):
    -(1/2:ℝ)≤(normalizedH_hermitian n).eigenvalues i ∧
      (normalizedH_hermitian n).eigenvalues i≤ 1:=by
  obtain ⟨k,hk⟩:=normalizedH_eigen_exact i
  by_cases hz:k.val=0
  · rw [hz] at hk
    norm_num at hk
    have hh: (normalizedH_hermitian n).eigenvalues i=1:=by exact_mod_cast hk
    rw [hh]
    constructor <;> norm_num
  · have hnorm:=congrArg norm hk
    simp only [Complex.norm_real,norm_div,norm_pow,norm_neg,norm_one,one_pow,one_div,Complex.norm_natCast] at hnorm
    have hK:2≤ k.val+ 1:=by omega
    have hK':(2:ℝ)≤(k.val+ 1:ℕ):=by exact_mod_cast hK
    have hpos:0<((k.val+ 1:ℕ):ℝ):=by positivity
    have h1:1/((k.val+1:ℕ):ℝ)≤(1/2:ℝ):=by
      apply (div_le_div_iff₀ hpos (by norm_num : 0<(2:ℝ))).mpr
      linarith
    have hh:|(normalizedH_hermitian n).eigenvalues i|≤(1/2:ℝ):=by
      rw [Real.norm_eq_abs] at hnorm
      rw [hnorm]
      simpa [one_div] using h1
    constructor <;> linarith [(abs_le.mp hh).1,(abs_le.mp hh).2]

theorem form_lower_any {n:ℕ}(A:Matrix (Fin n) (Fin n) ℂ)(hA:A.IsHermitian)
    (a:ℝ)(ha:∀i,a≤ hA.eigenvalues i)(v:Fin n→ℂ):
    a*naturalNorm v≤(dotProduct (star v) (A*ᵥv)).re:=by
  have h:=lower_psd A hA a ha
  have hh:0≤(dotProduct (star v) ((A-(a:ℂ) • (1:Matrix (Fin n) (Fin n) ℂ))*ᵥv)).re:=
    (Complex.nonneg_iff.mp (h.dotProduct_mulVec_nonneg v)).1
  rw [Matrix.sub_mulVec,dotProduct_sub,Matrix.smul_mulVec,Matrix.one_mulVec,dotProduct_smul] at hh
  change 0≤(dotProduct (star v) (A*ᵥv) - (a:ℂ)*dotProduct (star v) v).re at hh
  simp only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hh
  change 0≤(dotProduct (star v) (A*ᵥv)).re-a*naturalNorm v at hh
  linarith

def weightedNorm {n:ℕ}(v:Fin n→ℂ):ℝ := ∑ i,(i.val+ 1:ℝ)*‖v i‖^2

theorem weightedNorm_ge {n:ℕ}(v:Fin n→ℂ):naturalNorm v≤ weightedNorm v:=by
  rw [naturalNorm_eq_norm_sq,weightedNorm]
  apply sum_le_sum
  intro i _
  have hi:1≤(i.val+ 1:ℝ):=by
    have h:0≤(i.val:ℝ):=by positivity
    linarith
  nlinarith [sq_nonneg ‖v i‖]

theorem weightedNorm_eq_scale {n:ℕ}(v:Fin n→ℂ):
    naturalNorm (fun i=>(degreeSqrt i:ℂ)*v i)=weightedNorm v:=by
  rw [naturalNorm_eq_norm_sq,weightedNorm]
  apply sum_congr rfl
  intro i _
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (degreeSqrt_pos i),mul_pow,degreeSqrt_sq]

theorem normH_form_eq {n:ℕ}(v:Fin n→ℂ):
    dotProduct (star (fun i=>(degreeSqrt i:ℂ)*v i))
      (normalizedH n*ᵥ (fun i=>(degreeSqrt i:ℂ)*v i))=
      dotProduct (star v) (natH n*ᵥv):=by
  unfold dotProduct
  apply sum_congr rfl
  intro i _
  rw [normalizedH_eval]
  have h : (∑j:Fin n,if n-1≤ i.val+ j.val then ((degreeSqrt j:ℂ)*v j)/(degreeSqrt j:ℂ) else 0)=
      ∑j:Fin n,if n-1≤ i.val+ j.val then v j else 0:=by
    apply sum_congr rfl
    intro j _
    have hj:(degreeSqrt j:ℂ)≠0:=by exact_mod_cast (degreeSqrt_pos j).ne'
    simp [mul_comm _ (v j),hj]
  rw [h]
  have hi:(degreeSqrt i:ℂ)≠0:=by exact_mod_cast (degreeSqrt_pos i).ne'
  simp only [Pi.star_apply,star_mul,Complex.star_def,Complex.conj_ofReal,Matrix.mulVec,dotProduct,natH]
  simp_rw [ite_mul,one_mul,zero_mul]
  field_simp

theorem natH_form_ge_neg_half {n:ℕ}(v:Fin n→ℂ):
    -(1/2:ℝ)*weightedNorm v≤(dotProduct (star v) (natH n*ᵥv)).re:=by
  let y:Fin n→ℂ:=fun i=>(degreeSqrt i:ℂ)*v i
  have h:=form_lower_any (normalizedH n) (normalizedH_hermitian n) (-(1/2:ℝ))
    (fun i=>(normalizedH_eigen_bounds i).1) y
  change _ * naturalNorm (fun i=>(degreeSqrt i:ℂ)*v i) ≤
    (dotProduct (star (fun i=>(degreeSqrt i:ℂ)*v i)) (normalizedH n*ᵥ(fun i=>(degreeSqrt i:ℂ)*v i))).re at h
  rw [weightedNorm_eq_scale,normH_form_eq] at h
  exact h

theorem natD_form_eq {n:ℕ}(v:Fin n→ℂ):
    (dotProduct (star v) (natD n*ᵥv)).re=weightedNorm v:=by
  unfold dotProduct natD weightedNorm
  simp only [Complex.re_sum]
  apply sum_congr rfl
  intro i _
  have h:(natD n*ᵥv) i=((i.val+ 1:ℕ):ℂ)*v i:=by simp [natD,Matrix.mulVec,dotProduct,Matrix.diagonal]
  change (conj (v i)*(natD n*ᵥv) i).re=_
  rw [h]
  have he:conj (v i)*((i.val+ 1:ℕ):ℂ)*v i=((i.val+ 1:ℕ):ℂ)*(conj (v i)*v i):=by ring
  rw [←mul_assoc,he]
  simp only [Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero]
  rw [Complex.sq_norm,Nat.cast_add,Nat.cast_one]
  congr 1
  simp only [Complex.conj_re,Complex.conj_im]
  unfold Complex.normSq
  change (v i).re*(v i).re - -(v i).im*(v i).im = (v i).re*(v i).re+(v i).im*(v i).im
  ring

theorem natural_half_weighted {n:ℕ}(v:Fin n→ℂ):
    (1/2:ℝ)*weightedNorm v≤ naturalEnergy (-1) v:=by
  rw [natural_energy_neg_one,natA,Matrix.add_mulVec,dotProduct_add,Complex.add_re,natD_form_eq]
  linarith [natH_form_ge_neg_half v]

theorem beta2_ge_half {n:ℕ}(hn:0< n):(1/2:ℝ)≤ beta2 n:=by
  obtain ⟨v,hnorm,hE⟩:=beta2_attains hn
  have h:=natural_half_weighted v
  have hw:=weightedNorm_ge v
  rw [hnorm] at hw
  rw [hE] at h
  linarith

#print axioms normalizedH_eigen_bounds
#print axioms natural_half_weighted
#print axioms beta2_ge_half
end
end Pancake
