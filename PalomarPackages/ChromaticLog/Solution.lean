module
public import GraphProperties
@[expose] public section
namespace ChromaticLog

theorem dong_conjecture_2_false :
    ∃ (G : SimpleGraph (Bool ⊕ (Fin 3 × Fin 31))) (P : Polynomial ℝ) (x : ℝ),
      G.Connected ∧ IsChromatic G P ∧ x<0 ∧
      0 < (-1:ℝ)^(Fintype.card (Bool ⊕ (Fin 3 × Fin 31)))*P.eval x ∧
      0 < iteratedDeriv 2 (fun t=>Real.log ((-1:ℝ)^(Fintype.card (Bool ⊕ (Fin 3 × Fin 31)))*P.eval t)) x := by
  refine ⟨thetaGraph 3 31,thetaPoly 3 31,-1/12,theta_connected _ _ (by decide),
    theta_chromatic _ _ (by decide),by norm_num,?_ ,?_⟩
  · rw [witness_card]
    norm_num
    linarith only [witness_real_jet.1]
  · rw [witness_card]
    norm_num
    simpa [div_eq_mul_inv] using witness_log_pos

theorem dong_conjecture_3_false :
    ∃ (G : SimpleGraph (Bool ⊕ (Fin 3 × Fin 31))) (P K : Polynomial ℝ) (x : ℝ),
      G.Connected ∧ G≠⊤ ∧ G≠⊥ ∧ IsChromatic G P ∧ IsChromatic (⊤:SimpleGraph (Bool ⊕ (Fin 3 × Fin 31))) K ∧
      x<0 ∧
      0 < (-1:ℝ)^(Fintype.card (Bool ⊕ (Fin 3 × Fin 31)))*P.eval x ∧
      0 < (-1:ℝ)^(Fintype.card (Bool ⊕ (Fin 3 × Fin 31)))*K.eval x ∧
      iteratedDeriv 2 (fun t=>Real.log ((-1:ℝ)^(Fintype.card (Bool ⊕ (Fin 3 × Fin 31)))*K.eval t)) x <
      iteratedDeriv 2 (fun t=>Real.log ((-1:ℝ)^(Fintype.card (Bool ⊕ (Fin 3 × Fin 31)))*P.eval t)) x := by
  refine ⟨thetaGraph 3 31,thetaPoly 3 31,completePoly (Fintype.card (Bool ⊕ (Fin 3 × Fin 31))),-1/12,
    theta_connected _ _ (by decide),theta_ne_top _ _ (by decide),theta_ne_bot _ _ (by decide),
    theta_chromatic _ _ (by decide),complete_chromatic,by norm_num,?_,?_,?_⟩
  · rw [witness_card]
    norm_num
    linarith only [witness_real_jet.1]
  · exact complete_signed_pos _ _ (by norm_num)
  · rw [witness_card]
    have h := complete_log_neg 95 (by decide) (-1/12) (by norm_num)
    norm_num at h ⊢
    exact h.trans (by simpa [div_eq_mul_inv] using witness_log_pos)

#print axioms dong_conjecture_2_false
#print axioms dong_conjecture_3_false

end ChromaticLog
