module
public import PurePhaseLocal
public import Mathlib.Analysis.CStarAlgebra.Matrix

@[expose] public section
noncomputable section
namespace PurePrefactor
open scoped BigOperators InnerProductSpace Matrix ComplexOrder
open Finset Matrix Unitary
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 7000000
set_option maxRecDepth 4096

variable {m d:ℕ}

def physicalGramMatrix (ψ:Fin m→Hilbert d):Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of (actualGram ψ)

theorem physicalGramMatrix_psd (ψ:Fin m→Hilbert d):
    (physicalGramMatrix ψ).PosSemidef := by
  let V:Matrix (Fin d) (Fin m) ℂ:=Matrix.of (fun k i=>ψ i k)
  have h:Vᴴ*V=physicalGramMatrix ψ:=by
    ext i j
    change (∑k:Fin d,star (ψ i k)*ψ j k)=⟪ψ i,ψ j⟫_ℂ
    rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm]
    rfl
  rw [←h]
  exact Matrix.posSemidef_conjTranspose_mul_self V

/-- Entrywise control of a matrix displacement controls every eigenvalue
of an actual Hermitian matrix (a coarse Rayleigh quotient bound). -/
lemma phase_eigenvalue_deviation {A:Matrix (Fin m) (Fin m) ℂ}(hA:A.IsHermitian)
    {t:ℝ}(ht:0≤t)(hclose:∀i j:Fin m,‖(A-1) i j‖≤t)(k:Fin m):
    |hA.eigenvalues k-1|≤(m:ℝ)^2*t := by
  let v:=hA.eigenvectorBasis k
  let u:Fin m→ℂ:=⇑v
  have hv:‖v‖=1:=hA.eigenvectorBasis.orthonormal.1 k
  have hu(i:Fin m):‖u i‖≤1:=by
    change ‖v i‖≤1
    rw [←hv]
    exact PiLp.norm_apply_le v i
  have hone:((star u) ⬝ᵥ u).re=1:=by
    have he:(star u) ⬝ᵥ u=⟪v,v⟫_ℂ:=by
      rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm]
    rw [he,inner_self_eq_norm_sq_to_K,hv]
    norm_num
  have hR:hA.eigenvalues k-1=((star u) ⬝ᵥ ((A-1)*ᵥ u)).re:=by
    rw [sub_mulVec,dotProduct_sub,Complex.sub_re,one_mulVec,hone]
    rw [hA.eigenvalues_eq k] <;> rfl
  have hin(i:Fin m):‖((A-1)*ᵥ u) i‖≤(m:ℝ)*t:=by
    change ‖∑j:Fin m,(A-1) i j*u j‖≤_
    calc
      _≤∑j:Fin m,‖(A-1) i j*u j‖:=norm_sum_le _ _
      _≤∑j:Fin m,t:=by
        apply sum_le_sum
        intro j _
        rw [norm_mul]
        exact (mul_le_mul (hclose i j) (hu j) (norm_nonneg _) ht).trans_eq (mul_one _)
      _=_:=by simp [nsmul_eq_mul]
  have hout:‖(star u) ⬝ᵥ ((A-1)*ᵥ u)‖≤(m:ℝ)^2*t:=by
    unfold dotProduct
    calc
      _≤∑i:Fin m,‖(star u) i*((A-1)*ᵥ u) i‖:=norm_sum_le _ _
      _≤∑i:Fin m,(m:ℝ)*t:=by
        apply sum_le_sum
        intro i _
        change ‖star (u i)*((A-1)*ᵥ u) i‖≤_
        rw [norm_mul,norm_star]
        exact (mul_le_mul (hu i) (hin i) (norm_nonneg _) (by norm_num : (0:ℝ)≤1)).trans_eq
          (one_mul _)
      _=_:=by simp [nsmul_eq_mul];ring
  rw [hR]
  exact (Complex.abs_re_le_norm _).trans hout

/-- Exact scalar second-order square-root remainder for every e≥0. -/
lemma sqrt_remainder_bound {e L:ℝ}(he:0≤e)(hL:0≤L)(hd:|e-1|≤L):
    |Real.sqrt e-(1+e)/2|≤L^2/2 := by
  have hs:0≤Real.sqrt e:=Real.sqrt_nonneg _
  have hs2:(Real.sqrt e)^2=e:=Real.sq_sqrt he
  have hprod:|Real.sqrt e-1| * (Real.sqrt e+1)=|e-1|:=by
    rw [←abs_of_nonneg (show 0≤Real.sqrt e+1 by positivity),←abs_mul]
    congr 1
    nlinarith
  have hh:|Real.sqrt e-1|≤|e-1|:=by
    rw [←hprod]
    calc
      _=|Real.sqrt e-1| * 1:=by ring
      _≤_:=mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  have hsq:=pow_le_pow_left₀ (abs_nonneg _) (hh.trans hd) 2
  rw [sq_abs] at hsq
  have heq:Real.sqrt e-(1+e)/2= -((Real.sqrt e-1)^2)/2:=by nlinarith
  rw [heq,abs_div,abs_neg,abs_of_nonneg (sq_nonneg _),abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact div_le_div_of_nonneg_right hsq (by norm_num)

lemma diagonal_conjugate_entry (V:Matrix (Fin m) (Fin m) ℂ)(s:Fin m→ℂ)(i j:Fin m):
    (V*diagonal s*Vᴴ) i j=∑k:Fin m,V i k*s k*star (V j k) := by
  rw [Matrix.mul_apply]
  simp_rw [Matrix.mul_diagonal,Matrix.conjTranspose_apply]

/-- A genuine Hermitian Gram square root, with explicit phase-independent
quadratic remainder on every off-diagonal entry. The constants are
coarse but valid for every finite dimension, including singular Grams. -/
theorem phase_square_root_close {A:Matrix (Fin m) (Fin m) ℂ}(hA:A.PosSemidef)
    {t:ℝ}(ht:0≤t)(hclose:∀i j:Fin m,‖(A-1) i j‖≤t):
    ∃ S:Matrix (Fin m) (Fin m) ℂ,
      Sᴴ*S=A ∧ ∀i j:Fin m,i≠j→‖S i j-A i j/2‖≤(m:ℝ)^5*t^2/2 := by
  let V:Matrix (Fin m) (Fin m) ℂ:=hA.isHermitian.eigenvectorUnitary
  let e:Fin m→ℝ:=hA.isHermitian.eigenvalues
  let D:Matrix (Fin m) (Fin m) ℂ:=diagonal (fun k=>(Real.sqrt (e k):ℂ))
  let S:Matrix (Fin m) (Fin m) ℂ:=V*D*Vᴴ
  have hD:Dᴴ=D:=by
    ext i j
    by_cases he:i=j
    · subst j;simp [D,Matrix.conjTranspose_apply]
    · simp [D,Matrix.conjTranspose_apply,he,Ne.symm he]
  have hDD:D*D=diagonal (fun k=>(e k:ℂ)):=by
    unfold D
    rw [diagonal_mul_diagonal]
    congr 1
    funext k
    rw [←Complex.ofReal_mul,Real.mul_self_sqrt (hA.eigenvalues_nonneg k)]
  have hV1:Vᴴ*V=1:=by
    change star V*V=1
    exact Unitary.coe_star_mul_self hA.isHermitian.eigenvectorUnitary
  have hV2:V*Vᴴ=1:=by
    change V*star V=1
    exact Unitary.coe_mul_star_self hA.isHermitian.eigenvectorUnitary
  have hVs(i j:Fin m):‖V i j‖≤1:=by
    change ‖hA.isHermitian.eigenvectorBasis j i‖≤1
    rw [←hA.isHermitian.eigenvectorBasis.orthonormal.1 j]
    exact PiLp.norm_apply_le _ _
  have hAdec:A=V*diagonal (fun k=>(e k:ℂ))*Vᴴ:=by
    have hh:=hA.isHermitian.spectral_theorem
    rw [conjStarAlgAut_apply,Matrix.star_eq_conjTranspose] at hh
    simpa [V,e,Function.comp_def] using hh
  have hSH:Sᴴ=S:=by
    unfold S
    rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,hD]
    noncomm_ring
  have hS:Sᴴ*S=A:=by
    rw [hSH]
    calc
      S*S=V*D*(Vᴴ*V)*D*Vᴴ:=by unfold S;noncomm_ring
      _=V*(D*D)*Vᴴ:=by rw [hV1];noncomm_ring
      _=A:=by rw [hDD,←hAdec]
  let rem(k:Fin m):ℝ:=Real.sqrt (e k)-(1+e k)/2
  have hrem(k:Fin m):|rem k|≤(m:ℝ)^4*t^2/2:=by
    have hb:=phase_eigenvalue_deviation hA.isHermitian ht hclose k
    have hh:=sqrt_remainder_bound (hA.eigenvalues_nonneg k)
      (show 0≤(m:ℝ)^2*t by positivity) hb
    change |rem k|≤((m:ℝ)^2*t)^2/2 at hh
    convert hh using 1 <;> ring
  refine ⟨S,hS,?_⟩
  intro i j hij
  have hsEntry:S i j=∑k:Fin m,V i k*(Real.sqrt (e k):ℂ)*star (V j k):=
    diagonal_conjugate_entry V _ i j
  have hAEntry:A i j=∑k:Fin m,V i k*(e k:ℂ)*star (V j k):=by
    rw [hAdec,diagonal_conjugate_entry]
  have hiEntry:(∑k:Fin m,V i k*star (V j k))=0:=by
    change (V*Vᴴ) i j=0
    rw [hV2,Matrix.one_apply_ne hij]
  have hident:S i j-A i j/2=∑k:Fin m,V i k*(rem k:ℂ)*star (V j k):=by
    rw [hsEntry,hAEntry]
    calc
      _=(∑k:Fin m,V i k*(Real.sqrt (e k):ℂ)*star (V j k))-
          (∑k:Fin m,V i k*(e k:ℂ)*star (V j k))/2-
          (∑k:Fin m,V i k*star (V j k))/2:=by rw [hiEntry];ring
      _=_:=by
        rw [sum_div,sum_div,←sum_sub_distrib,←sum_sub_distrib]
        apply sum_congr rfl
        intro k _
        unfold rem
        push_cast
        ring
  rw [hident]
  calc
    _≤∑k:Fin m,‖V i k*(rem k:ℂ)*star (V j k)‖:=norm_sum_le _ _
    _≤∑k:Fin m,(m:ℝ)^4*t^2/2:=by
      apply sum_le_sum
      intro k _
      rw [norm_mul,norm_mul,norm_star,Complex.norm_real,Real.norm_eq_abs]
      have h1:=mul_le_mul (hVs i k) (hrem k) (abs_nonneg _) (by norm_num : (0:ℝ)≤1)
      have h2:=mul_le_mul h1 (hVs j k) (norm_nonneg _) (by positivity : 0≤1*((m:ℝ)^4*t^2/2))
      simpa using h2
    _=_:=by simp [nsmul_eq_mul];ring

#print axioms physicalGramMatrix_psd
#print axioms phase_eigenvalue_deviation
#print axioms phase_square_root_close
end PurePrefactor
end

