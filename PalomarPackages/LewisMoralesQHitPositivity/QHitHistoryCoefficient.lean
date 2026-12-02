module
public import QHitHistoryCard
@[expose] public section
namespace QHit
open Finset Polynomial Classical
open scoped BigOperators
noncomputable section
universe u v
variable {K:Type u} [Field K] [Fintype K]
variable {V:Type v} [AddCommGroup V] [Module K V] [Fintype V]

theorem power_history_scale (q a:ℚ)(m e j:ℕ)(hq:q≠0)(hj:j≤m):
    q^m * (q^e*(a*(q⁻¹)^j))=a*q^(m-j+e) := by
  rw [inv_pow]
  field_simp
  calc
    _ = a*q^(m+e) := by rw [pow_add];ring
    _ = _ := by
      rw [←show m-j+e+j=m+e by omega,pow_add]
      ring

theorem lineHistory_coeff {m:ℕ}(U:Fin (m+1)→Submodule K V)(L:ProjectiveLine K V)(i:ℕ)
    (hz:letI:=lineQuotFintype L.val
        ∀ j:ℕ, m < j → (scaledHit (lineImageRows (tail U) L.val)).coeff j=0) :
    (Fintype.card K:ℚ)^m * (lineHistoryTerm U L).coeff i =
      letI:=lineQuotFintype L.val
      (scaledHit (lineImageRows (tail U) L.val)).coeff (i-hitDelta U L) *
        (Fintype.card K:ℚ)^(m-(i-hitDelta U L)+containedCount (tail U) L.val) *
        (if hitDelta U L ≤ i then 1 else 0) := by
  let := lineQuotFintype L.val
  let q:ℚ:=Fintype.card K
  have hq:q≠0 := by unfold q; exact_mod_cast Fintype.card_ne_zero
  let p:=scaledHit (lineImageRows (tail U) L.val)
  let e:=containedCount (tail U) L.val
  change q^m*(C (q^e)*(if L.val≤U 0 then X*p.comp (C q⁻¹*X) else p.comp (C q⁻¹*X))).coeff i =
    p.coeff (i-hitDelta U L)*q^(m-(i-hitDelta U L)+e)*(if hitDelta U L ≤ i then 1 else 0)
  rw [coeff_C_mul]
  by_cases hL:L.val≤U 0
  · simp only [hL,ite_true,hitDelta]
    cases i with
    | zero => simp
    | succ i =>
      simp only [coeff_X_mul,Nat.add_sub_cancel, Nat.succ_le_succ_iff,Nat.zero_le,ite_true,mul_one]
      rw [coeff_comp_scale]
      by_cases hi:i≤m
      · exact power_history_scale q (p.coeff i) m e i hq hi
      · have hzi:p.coeff i=0:=hz i (by omega)
        rw [hzi];ring
  · simp only [hL,ite_false,hitDelta,Nat.sub_zero,Nat.zero_le,ite_true,mul_one]
    rw [coeff_comp_scale]
    by_cases hi:i≤m
    · exact power_history_scale q (p.coeff i) m e i hq hi
    · have hzi:p.coeff i=0:=hz i (by omega)
      rw [hzi];ring

end
end QHit
