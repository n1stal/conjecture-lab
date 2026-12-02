module
public import QCFinal
@[expose] public section
open Finset Function Polynomial
namespace QC
set_option linter.unusedSectionVars false
variable {V:Type*} [hF : Fintype V] [hD : DecidableEq V]

noncomputable def normalizedPoly (es:List (Edge V)) : Polynomial (Polynomial ℤ) :=
  ∑ j∈range (Fintype.card V+1),
    C (C ((-1:ℤ)^(Fintype.card V-j)) * (coeffCert es j).map (Nat.castRingHom ℤ)) * X^j

theorem normalizedPoly_coeff (es:List (Edge V)) (j:ℕ) :
    (normalizedPoly es).coeff j =
      if j≤Fintype.card V then C ((-1:ℤ)^(Fintype.card V-j)) *
        (coeffCert es j).map (Nat.castRingHom ℤ) else 0 := by
  classical
  unfold normalizedPoly
  simp only [finsetSum_coeff,coeff_C_mul,coeff_X_pow]
  by_cases hj:j≤Fintype.card V
  · rw [ite_eq_left hj]
    rw [sum_eq_single j]
    · simp
    · intro b hb hne
      simp [Ne.symm hne]
    · intro hnot
      exact (hnot (mem_range.mpr (by omega))).elim
  · rw [ite_eq_right hj]
    apply sum_eq_zero
    intro b hb
    have hne : j≠b := by
      have hh:=mem_range.mp hb
      omega
    simp [hne]

theorem signed_normalizedPoly_coeff (es:List (Edge V)) (j k:ℕ) :
    0≤(-1:ℤ)^(Fintype.card V-j)*((normalizedPoly es).coeff j).coeff k := by
  rw [normalizedPoly_coeff]
  split
  · rw [coeff_C_mul,coeff_map,←mul_assoc,←mul_pow]
    norm_num
  · simp

theorem qChi_coeff_above (q:ℝ) (es:List (Edge V)) (j:ℕ)
    (hj:Fintype.card V<j) : (qChi q es).coeff j=0 := by
  classical
  rw [qChi_coeff]
  have h : ∀ W:Finset V, W.card≠j := by
    intro W he
    have hh:=card_le_univ W
    omega
  simp [h]

theorem normalizedPoly_map (q:ℝ) (hq:0<q) (hql:q<1)
    (es:List (Edge V)) (hn:es.Nodup) :
    (normalizedPoly es).map (eval₂RingHom (Int.castRingHom ℝ) q) =
      C (qFactorial q (Fintype.card V)) * qChi q es := by
  ext j
  rw [coeff_map,normalizedPoly_coeff,coeff_C_mul]
  by_cases hj:j≤Fintype.card V
  · rw [ite_eq_left hj,map_mul]
    simp only [coe_eval₂RingHom,map_pow,map_neg,map_one,eval₂_map]
    have he : ((Int.castRingHom ℝ).comp (Nat.castRingHom ℤ))=Nat.castRingHom ℝ := by
      ext n
      simp
    rw [he,coeffCert_eval q hq hql es hn j]
    have hs : (-1:ℝ)^(Fintype.card V-j) * (-1:ℝ)^(Fintype.card V-j)=1 := by
      rw [←mul_pow]; norm_num
    calc
      _ = ((-1:ℝ)^(Fintype.card V-j)*(-1:ℝ)^(Fintype.card V-j))*
          qFactorial q (Fintype.card V)*(qChi q es).coeff j := by ring
      _ = _ := by rw [hs,one_mul]
  · rw [ite_eq_right hj,map_zero,qChi_coeff_above q es j (by omega),mul_zero]

/-- A single bivariate integer polynomial with the original strongly alternating
coefficient signs, equal to the [d]_q!-normalized q-chromatic polynomial for
every positive q<1 and every palette. No separate q-dependent choice is made. -/
theorem normalized_qchromatic_bivariate (G:SimpleGraph V) :
    ∃ P:Polynomial (Polynomial ℤ),
      (∀ j k:ℕ,0≤(-1:ℤ)^(Fintype.card V-j)*(P.coeff j).coeff k) ∧
      ∀ q:ℝ,0<q→q<1→∀ t:ℕ,
        (P.map (eval₂RingHom (Int.castRingHom ℝ) q)).eval (qInt q t) =
          qFactorial q (Fintype.card V)*properColorWeight q G t := by
  refine ⟨normalizedPoly (graphEdges G),signed_normalizedPoly_coeff _,?_⟩
  intro q hq hql t
  rw [normalizedPoly_map q hq hql _ (graphEdges_nodup G),eval_mul,eval_C]
  exact congrArg (fun z=>qFactorial q (Fintype.card V)*z) (graphQChi_eval q hq hql G t)

#print axioms normalized_qchromatic_bivariate
end QC
