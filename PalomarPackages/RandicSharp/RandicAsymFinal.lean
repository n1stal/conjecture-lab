module
public import RandicAsymLower
public import RandicUpper
@[expose] public section
namespace AkbariRandic
open Finset
noncomputable section
set_option linter.unusedSectionVars false
universe u

/-- Uniform large-matching lower estimate, with the exact optimal asymptotic
leading coefficient, for all finite simple graphs. -/
theorem asymptotic_lower_all (ε:ℝ) (hε:0<ε) :
    ∃ K:ℕ, ∀ (V:Type u) [_fV:Fintype V] [_oV:LinearOrder V]
      (G:SimpleGraph V) [_dAdj:DecidableRel G.Adj], K≤matchingNumber G →
        (sharpConst-ε)*(matchingNumber G:ℝ)^(2/3:ℝ)≤randic G := by
  obtain ⟨T,N,hT,hN,hpar⟩:=asym_parameters ε hε
  let X := T^(4*N+3)
  obtain ⟨K,hK⟩:=exists_nat_gt (max (1:ℝ) (X^3))
  refine ⟨K,?_⟩
  intro V _ _ G _ hk
  let k := matchingNumber G
  have hkR : (K:ℝ)≤(k:ℝ) := by exact_mod_cast hk
  have hk1 : 1≤(k:ℝ) := (lt_of_le_of_lt (le_max_left _ _) hK).le.trans hkR
  have hkt : 0<(k:ℝ) := by linarith
  let q:ℝ := (k:ℝ)^(1/3:ℝ)
  have hq0 : 0<q := Real.rpow_pos_of_pos hkt _
  have hq1 : 1≤q := Real.one_le_rpow hk1 (by norm_num)
  have hq3 : q^3=(k:ℝ) := by
    dsimp [q]
    rw [←Real.rpow_natCast (↑k^(1/3:ℝ)) 3,←Real.rpow_mul hkt.le]
    norm_num
  have hq2 : q^2=(k:ℝ)^(2/3:ℝ) := by
    dsimp [q]
    rw [←Real.rpow_natCast (↑k^(1/3:ℝ)) 2,←Real.rpow_mul hkt.le]
    congr 1; norm_num
  have hX0 : 0≤X := by dsimp [X]; positivity
  have hqX : X<q := by
    by_contra! hx
    have hp:=pow_le_pow_left₀ hq0.le hx 3
    have hlt : X^3<(k:ℝ) := (lt_of_le_of_lt (le_max_right _ _) hK).trans_le hkR
    linarith
  have hlarge : T^(4*N+3)<q^2 := by
    change X<q^2
    exact hqX.trans_le (by nlinarith)
  change (sharpConst-ε)*(k:ℝ)^(2/3:ℝ)≤randic G
  rw [←hq2]
  by_cases hR:randic G≤3*q^2
  · obtain ⟨M,hM,hMk⟩:=matchingNumber_witness G
    have hM3 : (M.card:ℝ)=q^3 := by rw [hMk,hq3]
    have hquant:=asym_lower_quant G M hM q T N hq0 hM3 hT hN hlarge hR
    have he : sharpConst-ε ≤ sharpConst-24*(36/T)-18*(6/Real.sqrt T+36/N+1296/T) := by linarith
    exact (mul_le_mul_of_nonneg_right he (sq_nonneg q)).trans hquant
  · have hconst:sharpConst-ε≤3 := by linarith [sharpConst_le_three]
    exact (mul_le_mul_of_nonneg_right hconst (sq_nonneg q)).trans (le_of_lt (lt_of_not_ge hR))

/-- The optimal ratio at matching number k converges precisely to 3·2^(-1/3):
every sufficiently large matching number obeys the universal lower estimate,
and a concrete graph of each such matching number attains the upper estimate. -/
theorem asymptotic_sharp_limit (ε:ℝ) (hε:0<ε) :
    ∃ K:ℕ,
      (∀ (V:Type) [_fV:Fintype V] [_oV:LinearOrder V] (G:SimpleGraph V)
        [_dAdj:DecidableRel G.Adj], K≤matchingNumber G →
        (sharpConst-ε)*(matchingNumber G:ℝ)^(2/3:ℝ)≤randic G) ∧
      (∀ k:ℕ,K≤k → ∃ n:ℕ, ∃ G:SimpleGraph (Fin n), ∃ dAdj:DecidableRel G.Adj,
        @matchingNumber (Fin n) _ _ G dAdj=k ∧
        @randic (Fin n) _ _ G dAdj≤(sharpConst+ε)*(k:ℝ)^(2/3:ℝ)) := by
  obtain ⟨KL,hL⟩:=asymptotic_lower_all.{0} ε hε
  obtain ⟨KU,hU⟩:=windmill_asym_upper ε hε
  refine ⟨max KL KU,?_,?_⟩
  · intro V _ _ G _ hK
    exact hL V G ((le_max_left _ _).trans hK)
  · intro k hK
    obtain ⟨r,_,hr,hb⟩:=hU k ((le_max_right _ _).trans hK)
    exact ⟨2*(k-r)+(2*r+1),windmill (k-r) (2*r+1),inferInstance,hr,hb⟩

end
end AkbariRandic
#print axioms AkbariRandic.asymptotic_lower_all
#print axioms AkbariRandic.asymptotic_sharp_limit
