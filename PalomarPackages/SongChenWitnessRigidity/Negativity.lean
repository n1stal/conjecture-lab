module
public import Source
@[expose] public section
open Matrix Finset Complex
open scoped BigOperators ComplexConjugate ComplexOrder
namespace SongChen
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {α : Type*} [Fintype α] [DecidableEq α]




theorem herm_trace_sq (A : Matrix α α ℂ) (hA : A.IsHermitian) :
    (trace (A*A)).re = ∑ i, (hA.eigenvalues i)^2 := by
  have ht : trace (A*A) = ∑ i, ((hA.eigenvalues i : ℂ)^2) := by
    conv_lhs => rw [hA.spectral_theorem]
    rw [← map_mul]
    simp only [Unitary.conjStarAlgAut_apply]
    rw [trace_mul_cycle, Unitary.coe_star_mul_self, one_mul]
    simp [diagonal_mul_diagonal, pow_two]
  rw [ht]
  simp [Complex.mul_re,pow_two]

theorem quad_smul (A : Matrix α α ℂ) (c : ℂ) (x : α → ℂ) : quad (c • A) x=c*quad A x := by
  rw [quad_eq_ip,quad_eq_ip,Matrix.smul_mulVec,ip_smul_right]

theorem normpt_neg_mass (m : ℕ) (W : Matrix (Fin m × Fin m) (Fin m × Fin m) ℂ)
    (hW : W.IsHermitian) (ht : trace W=1) (hn : negMass W hW=((m : ℝ)-1)/2) :
    ∑ i, |hW.eigenvalues i|=(m : ℝ) := by
  have he : (∑ i, hW.eigenvalues i)=1 := by
    have e := congrArg Complex.re hW.trace_eq_sum_eigenvalues
    rw [ht] at e
    simpa using e.symm
  have h (x : ℝ) : |x|=x+2*max 0 (-x) := by
    by_cases hx : 0≤x
    · rw [abs_of_nonneg hx,max_eq_left (by linarith : -x≤0)]; ring
    · have hx' : x≤0 := le_of_not_ge hx
      rw [abs_of_nonpos hx',max_eq_right (by linarith : 0≤-x)]; ring
  simp only [h,sum_add_distrib,← Finset.mul_sum,he]
  change 1+2*negMass W hW=_
  rw [hn]; ring

theorem scaled_eigs_abs_one (m : ℕ) (W : Matrix (Fin m × Fin m) (Fin m × Fin m) ℂ)
    (hW : W.IsHermitian) (ht : trace W=1) (hp : BP W)
    (hn : ∑ i, |hW.eigenvalues i|=(m : ℝ)) :
    ∀ i, |(m : ℝ)*hW.eigenvalues i|=1 := by
  have hf := frobenius_bound W hW hp
  rw [herm_trace_sq W hW,ht] at hf
  norm_num at hf
  let f (i : Fin m×Fin m) := |(m : ℝ)*hW.eigenvalues i|
  have hs : (∑ i, f i)=(m : ℝ)^2 := by
    simp [f,abs_mul,abs_of_nonneg (show 0≤(m:ℝ) by exact Nat.cast_nonneg m),← Finset.mul_sum,hn,pow_two]
  have hsq : (∑ i, (f i)^2)≤(m : ℝ)^2 := by
    simp only [f,sq_abs,mul_pow,← Finset.mul_sum]
    exact mul_le_of_le_one_right (sq_nonneg (m : ℝ)) hf
  have hsum : (∑ i, (f i-1)^2)=0 := by
    have hterm (i : Fin m×Fin m) : (f i-1)^2=f i^2-2*f i+1 := by ring
    have hh : (∑ i, (f i-1)^2)≤0 := by
      simp only [hterm,sum_add_distrib,sum_sub_distrib,← Finset.mul_sum,sum_const,card_univ,nsmul_eq_mul,mul_one,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,hs]
      nlinarith
    exact le_antisymm hh (sum_nonneg (fun i _ => sq_nonneg (f i-1)))
  intro i
  have hi := (sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (f i-1))).mp hsum i (mem_univ _)
  change f i=1
  nlinarith

theorem one_sub_reflection_psd (H : Matrix α α ℂ) (hh : H.IsHermitian) (hu : H*H=1) :
    (1-H).PosSemidef := by
  have hp := Matrix.posSemidef_conjTranspose_mul_self (1-H)
  have he : (1-H)ᴴ*(1-H)=(2:ℂ) • (1-H) := by
    rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,hh.eq]
    simp [sub_mul,mul_sub,one_mul,mul_one,hu,two_smul]
    abel
  rw [he] at hp
  have h := hp.smul (show 0≤(1/2:ℂ) by norm_num [Complex.nonneg_iff])
  simpa [smul_smul] using h

theorem scaled_reflection (m : ℕ) (W : Matrix (Fin m × Fin m) (Fin m × Fin m) ℂ)
    (hW : W.IsHermitian) (ht : trace W=1) (hp : BP W)
    (hn : ∑ i, |hW.eigenvalues i|=(m : ℝ)) : reflectionHyp ((m:ℂ) • W) := by
  let H := (m:ℂ) • W
  have hh : H.IsHermitian := by
    apply Matrix.IsHermitian.ext; intro i j
    simp [H,Matrix.smul_apply,map_mul,hW.apply i j]
  have htrace : trace H=(Fintype.card (Fin m):ℂ) := by simp [H,trace_smul,ht]
  have hb : BP H := by
    intro x y
    change 0≤(quad ((m:ℂ) • W) _).re
    rw [quad_smul]
    simp only [Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero]
    exact mul_nonneg (Nat.cast_nonneg m) (hp x y)
  have hsq := scaled_eigs_abs_one m W hW ht hp hn
  have hu : H*H=1 := by
    let V := Unitary.conjStarAlgAut ℂ (Matrix (Fin m×Fin m) (Fin m×Fin m) ℂ) hW.eigenvectorUnitary
    let d : (Fin m×Fin m)→ℂ := fun i => (m:ℂ)*(hW.eigenvalues i:ℂ)
    have he : H=V (diagonal d) := by
      unfold H
      rw [hW.spectral_theorem,← map_smul]
      congr 1
      ext i j
      by_cases he : i=j <;> simp [diagonal_apply,he,d,Matrix.smul_apply]
    rw [he,← map_mul]
    have hdiag : diagonal d * diagonal d=1 := by
      rw [diagonal_mul_diagonal]
      ext i j
      by_cases he : i=j
      · subst j
        simp only [diagonal_apply_eq,one_apply_eq]
        have hd : ((m:ℝ)*hW.eigenvalues i)^2=1 := by
          calc
            _ = |(m : ℝ)*hW.eigenvalues i|^2 := (sq_abs _).symm
            _ = 1 := by rw [hsq i]; norm_num
        change d i*d i=1
        unfold d
        exact_mod_cast (show ((m:ℝ)*hW.eigenvalues i)*((m:ℝ)*hW.eigenvalues i)=1 by nlinarith)
      · simp [diagonal_apply_ne _ he,one_apply_ne he]
    rw [hdiag,map_one]
  exact ⟨hh,hu,htrace,hb,one_sub_reflection_psd _ hh hu⟩

theorem partialTranspose_invol (W : Matrix (α × α) (α × α) ℂ) :
    partialTranspose (partialTranspose W)=W := by rfl

theorem negativity_saturation_copositive (m : ℕ) (hm : 0<m)
    (W : Matrix (Fin m × Fin m) (Fin m × Fin m) ℂ) (hW : W.IsHermitian)
    (ht : trace W=1) (hp : BP W) (hn : negMass W hW=((m : ℝ)-1)/2) :
    (partialTranspose W).PosSemidef := by
  have h := scaled_reflection m W hW ht hp (normpt_neg_mass m W hW ht hn)
  obtain ⟨U,hu,he⟩ := reflection_swap _ h
  let v : Fin m×Fin m → ℂ := fun p => U p.2 p.1
  have heq : (m:ℂ) • partialTranspose W=outer v := by
    ext p q
    rcases p with ⟨i,a⟩; rcases q with ⟨j,b⟩
    exact he j i a b
  have hpsd : (outer v).PosSemidef := by
    unfold outer
    exact Matrix.posSemidef_vecMulVec_self_star v
  rw [← heq] at hpsd
  have hsc := hpsd.smul (show 0≤(m:ℂ)⁻¹ by
    rw [← Complex.ofReal_natCast,← Complex.ofReal_inv,Complex.nonneg_iff]
    exact ⟨inv_nonneg.mpr (Nat.cast_nonneg m),rfl⟩)
  have hm0 : (m:ℂ)≠0 := by exact_mod_cast (Nat.ne_of_gt hm)
  simpa [smul_smul,inv_mul_cancel₀ hm0] using hsc

/-- Song–Chen Conjecture 12: maximum negativity is unattainable by an indecomposable
trace-one block-positive witness in every square local dimension. -/
theorem conjecture12 (m : ℕ) (hm : 0<m)
    (W : Matrix (Fin m × Fin m) (Fin m × Fin m) ℂ) (hW : W.IsHermitian)
    (ht : trace W=1) (hp : BP W) (hnd : ¬decomposable W) : negMass W hW≠((m : ℝ)-1)/2 := by
  intro hn
  have hb := negativity_saturation_copositive m hm W hW ht hp hn
  apply hnd
  exact ⟨0,partialTranspose W,Matrix.PosSemidef.zero,hb,by rw [zero_add,partialTranspose_invol]⟩

#print axioms conjecture12

end
end SongChen
