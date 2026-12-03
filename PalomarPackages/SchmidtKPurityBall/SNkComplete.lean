module
public import SNkPhysical
public import SNkCone

@[expose] public section
open Matrix Finset Complex PPTBoundary QubitCollar SchmidtTwo
open scoped ComplexOrder ComplexConjugate BigOperators
namespace SchmidtK
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
variable {A B :Type*}[Fintype A][Fintype B][DecidableEq A][DecidableEq B]

/-- Every pure vector is a sum of at most |A| actual product vectors;
this handles all large k including empty dimensions without a gap. -/
theorem rankK_full_left (z:A×B→ℂ)(k:ℕ)(hk:Fintype.card A≤k):rankK k z:=by
  have h:=rankK_fintype k hk (fun a:A=>Pi.single a (1:ℂ)) (fun a b=>z (a,b))
  have e:z=∑a:A,prodVec (Pi.single a (1:ℂ)) (fun b=>z (a,b)):=by
    ext p
    simp only [Finset.sum_apply,prodVec,Pi.single_apply]
    rw [Finset.sum_eq_single p.1]
    · simp
    · intro i _ hi;simp [Ne.symm hi,hi]
    · simp
  exact e.symm ▸ h

theorem rankK_full (z:A×B→ℂ)(k:ℕ)(hk:Fintype.card (A×B)≤k):rankK k z:=by
  cases isEmpty_or_nonempty B with
  | inl h =>
    letI:=h
    have e:z=0:=funext fun p=>isEmptyElim p.2
    rw [e];exact rankK_zero k
  | inr h =>
    letI:=h
    apply rankK_full_left z k
    rw [Fintype.card_prod] at hk
    have hB:1≤Fintype.card B:=Fintype.card_pos
    calc
      Fintype.card A=Fintype.card A*1:=by simp
      _≤Fintype.card A*Fintype.card B:=Nat.mul_le_mul_left _ hB
      _≤k:=hk

theorem PSD_SNk_of_dim (X:Mat A B)(hx:X.PosSemidef)(k:ℕ)
    (hk:Fintype.card (A×B)≤k):schmidtK k X:=by
  let U:=hx.isHermitian.eigenvectorUnitary
  let M:Mat A B:=U
  let f:=hx.isHermitian.eigenvalues
  let v(i:A×B):A×B→ℂ:=fun p=>M p i
  have spec:X=specM U f:=by
    simpa [specM,U,f,Matrix.star_eq_conjTranspose,Unitary.conjStarAlgAut_apply,Function.comp_def] using hx.isHermitian.spectral_theorem
  let e:=Fintype.equivFin (A×B)
  refine ⟨Fintype.card (A×B),f ∘ e.symm,v ∘ e.symm,
    fun i=>hx.eigenvalues_nonneg _,fun i=>rankK_full _ k hk,?_⟩
  have eq:X=∑i:A×B,f i •dyad (v i) (v i):=by
    rw [spec]
    ext i j
    change (M*diagonal (fun p=>(f p:ℂ))*Mᴴ) i j=_
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal,Matrix.conjTranspose_apply,Matrix.sum_apply,Matrix.smul_apply,dyad_apply,Complex.real_smul,v]
    apply Finset.sum_congr rfl
    intro p _
    rw [Complex.star_def]
    ring
  rw [eq]
  simpa only [Function.comp_apply,Equiv.symm_apply_apply] using e.sum_comp (fun i=>f (e.symm i) •dyad (v (e.symm i)) (v (e.symm i)))

/-- Universal PSD-relative Hilbert--Schmidt radius sqrt(k) at the identity.
The conclusion uses a genuine finite physical tensor-ray decomposition,
not a proxy for Schmidt number, for every k≥1 and every pair of finite
complex local dimensions. -/
theorem schmidtK_frobenius_radius (k:ℕ)(hk:1≤k)(X:Mat A B)
    (hx:X.PosSemidef)(hf:eFrob (X-1)≤(k:ℝ)):schmidtK k X:=by
  by_cases dim:Fintype.card (A×B)≤k
  · exact PSD_SNk_of_dim X hx k dim
  have kd:k<Fintype.card (A×B):=lt_of_not_ge dim
  by_cases one:k=1
  · subst k
    exact separable_SNk le_rfl (arbitrary_unit_ball hx.isHermitian (by simpa using hf))
  by_cases two:k=2
  · subst k
    exact SN2_SNk le_rfl (schmidtTwo_frobenius_radius_two X hx (by simpa using hf))
  have k3:3≤k:=by omega
  have dpos:0<Fintype.card (A×B):=by omega
  letI:Nonempty (A×B):=Fintype.card_pos_iff.mp dpos
  let p:A×B:=Classical.arbitrary _
  letI:Nonempty A:=⟨p.1⟩
  letI:Nonempty B:=⟨p.2⟩
  by_contra ne
  obtain ⟨H,hh,hb,hn⟩:=strict_kBP_separator hk hx.isHermitian ne
  exact (not_lt_of_ge (kBP_ball_nonnegative k3 kd H X hh hb hx hf)) hn

theorem schmidtK_purity_ball (k:ℕ)(hk:1≤k)(X:Mat A B)(hx:X.PosSemidef)(ht:X.trace=1)
    (hd:(k:ℝ)<(Fintype.card (A×B):ℝ))
    (hp:purity X≤((Fintype.card (A×B):ℝ)-(k:ℝ))⁻¹):schmidtK k X:=by
  have p:=density_purity_pos hx.isHermitian ht
  let r:ℝ:=(purity X)⁻¹
  have rp:0<r:=inv_pos.mpr p
  have ri: r*(purity X)=1:=inv_mul_cancel₀ p.ne'
  have low:(Fintype.card (A×B):ℝ)-(k:ℝ)≤r:=by
    have hp0:0<(Fintype.card (A×B):ℝ)-(k:ℝ):=sub_pos.mpr hd
    have e:((Fintype.card (A×B):ℝ)-(k:ℝ))*purity X≤1:=by
      have h:=mul_le_mul_of_nonneg_left hp hp0.le
      rwa [mul_inv_cancel₀ hp0.ne'] at h
    dsimp [r]
    rw [←one_div]
    exact (le_div_iff₀ p).2 e
  have dev:eFrob (r •X-1)≤(k:ℝ):=by
    rw [density_scaled_dev hx.isHermitian ht r]
    have e:r^2*purity X=r:=by rw [pow_two,mul_assoc,ri,mul_one]
    linarith
  have ss:=schmidtK_frobenius_radius k hk (r •X) (hx.smul rp.le) dev
  have s:=SNk_smul ss r⁻¹ (inv_nonneg.mpr rp.le)
  simpa [smul_smul,inv_mul_cancel₀ rp.ne'] using s

/-- Absolute Schmidt number at most k from the universal purity bound.
No structural restriction on the global unitary. -/
theorem absolute_schmidtK_purity_ball (k:ℕ)(hk:1≤k)(X:Mat A B)(hx:X.PosSemidef)(ht:X.trace=1)
    (hd:(k:ℝ)<(Fintype.card (A×B):ℝ))
    (hp:purity X≤((Fintype.card (A×B):ℝ)-(k:ℝ))⁻¹):
    ∀U:unitary (Mat A B),schmidtK k ((U:Mat A B)*X*(U:Mat A B)ᴴ):=by
  intro U
  have hY:=hx.mul_mul_conjTranspose_same (U:Mat A B)
  have hu:(U:Mat A B)ᴴ*(U:Mat A B)=1:=U.property.1
  have tr:((U:Mat A B)*X*(U:Mat A B)ᴴ).trace=1:=by rw [trace_mul_cycle,hu,Matrix.one_mul,ht]
  have pur:purity ((U:Mat A B)*X*(U:Mat A B)ᴴ)=purity X:=by
    rw [purity_eq_eFrob hY.isHermitian,purity_eq_eFrob hx.isHermitian,unitary_frob]
  apply schmidtK_purity_ball k hk _ hY tr hd
  rw [pur]
  exact hp
#print axioms PSD_SNk_of_dim
#print axioms schmidtK_frobenius_radius
#print axioms absolute_schmidtK_purity_ball
end
end SchmidtK

