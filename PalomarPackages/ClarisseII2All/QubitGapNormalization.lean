module
public import QubitFrobeniusBall

@[expose] public section
open Matrix Complex Finset PPTBoundary
open scoped ComplexConjugate ComplexOrder BigOperators
namespace QubitCollar
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
variable {K:Type*} [Fintype K] [DecidableEq K]

theorem scale_optimal_identity {X:Matrix K K ℂ} (hX:X.IsHermitian) (ht:X.trace=1) (a:ℝ):
    eFrob (a • X-1)=a^2*purity X-2*a+(Fintype.card K:ℝ):=by
  have hh:(a • X-1).IsHermitian:=(hX.smul (show IsSelfAdjoint a by simp [IsSelfAdjoint])).sub Matrix.isHermitian_one
  rw [eFrob,←hsNormSq_sum,hh.eq,sub_mul,mul_sub,mul_sub,trace_sub,trace_sub,trace_sub,
    Complex.sub_re,Complex.sub_re,Complex.sub_re]
  simp only [smul_mul_assoc,mul_smul_comm,Matrix.mul_one,Matrix.one_mul,trace_smul,Matrix.trace_one,ht,
    Complex.smul_re,Complex.one_re,Complex.natCast_re]
  unfold purity;ring

theorem normalized_gap_from_unnormalized {m n:ℕ} {c:ℝ} (hd:1<((m*n:ℕ):ℝ))
    (hg:∀X:Matrix (Fin m×Fin n) (Fin m×Fin n) ℂ,X.PosSemidef → (HildebrandPhysical.pt X).PosSemidef →
      ¬Separable X → 1+c≤eFrob (X-1)) {ρ:Matrix (Fin m×Fin n) (Fin m×Fin n) ℂ} (hρ:PPTEntangled ρ):
    1+c≤((m*n:ℕ):ℝ)-(purity ρ)⁻¹ :=by
  have hp:0<purity ρ:=(inv_pos.mpr (sub_pos.mpr hd)).trans (purity_gt_classical_ball hd hρ)
  let a:ℝ:=(purity ρ)⁻¹
  have ha:0<a:=inv_pos.mpr hp
  have hsep:¬Separable (a • ρ):=by
    intro h;apply hρ.2.2.2;simpa [smul_smul,inv_mul_cancel₀ ha.ne'] using pos_smul_sep (inv_nonneg.mpr ha.le) h
  have hpt:(HildebrandPhysical.pt (a • ρ)).PosSemidef:=(hρ.2.2.1).smul ha.le
  have hi:=hg _ (hρ.2.1.smul ha.le) hpt hsep
  rw [scale_optimal_identity hρ.2.1.isHermitian hρ.1] at hi
  simp only [Fintype.card_prod,Fintype.card_fin] at hi
  have mulp:a*purity ρ=1:=inv_mul_cancel₀ hp.ne'
  have mulp2:a^2*purity ρ=a:=by calc
    _=a*(a*purity ρ):=by ring
    _=a:=by rw [mulp,mul_one]
  rw [mulp2] at hi
  change 1+c≤((m*n:ℕ):ℝ)-a
  linarith

theorem normalized_distance_factor {m n:ℕ} [Nonempty (Fin m×Fin n)] {c:ℝ} (hc:0≤c) (hd:1<((m*n:ℕ):ℝ))
    {ρ:Matrix (Fin m×Fin n) (Fin m×Fin n) ℂ} (hρ:PPTEntangled ρ)
    (hg:1+c≤((m*n:ℕ):ℝ)-(purity ρ)⁻¹):
    (1+c)/(((m*n:ℕ):ℝ)*(((m*n:ℕ):ℝ)-1)) ≤ hsDistSq ρ (mixed (Fin m×Fin n)) :=by
  let D:ℝ:=((m*n:ℕ):ℝ)
  have hD:1<D:=hd
  have dpos:0<D:=by linarith
  have hDm:0<D-1:=by linarith
  have hp:0<purity ρ:=(inv_pos.mpr (sub_pos.mpr hd)).trans (purity_gt_classical_ball hd hρ)
  change 1+c≤D-(purity ρ)⁻¹ at hg
  have hpbound:1≤(D-1-c)*purity ρ:=by
    have hi:(purity ρ)⁻¹≤D-1-c:=by linarith
    simpa [inv_mul_cancel₀ hp.ne'] using mul_le_mul_of_nonneg_right hi hp.le
  have hmore:1≤(D-1)*purity ρ:=le_trans hpbound (by nlinarith [mul_nonneg hc hp.le])
  have cple:c≤c*((D-1)*purity ρ):=by simpa using mul_le_mul_of_nonneg_left hmore hc
  rw [hsDistSq_mixed hρ.2.1.isHermitian hρ.1]
  simp only [Fintype.card_prod,Fintype.card_fin]
  change (1+c)/(D*(D-1))≤purity ρ-D⁻¹
  apply (div_le_iff₀ (mul_pos dpos hDm)).mpr
  have cancelD:D⁻¹*(D*(D-1))=D-1:=by rw [←mul_assoc,inv_mul_cancel₀ dpos.ne',one_mul]
  rw [sub_mul,cancelD]
  nlinarith only [hpbound,hmore,cple,mul_nonneg hc hp.le,
    mul_le_mul_of_nonneg_left hpbound hDm.le]

#print axioms normalized_gap_from_unnormalized
#print axioms normalized_distance_factor
end
end QubitCollar
