module
public import Score
@[expose] public section
namespace BinaryMW
open Finset Module Submodule Classical
noncomputable section
variable {n r:ℕ}

def sanitize (A:Columns n r) : Columns n r := fun e=> if A e=0 then fun _=>1 else A e

theorem sanitize_nonzero (A:Columns n r)(hr:0<r) : ∀e,sanitize A e≠0 := by
  intro e
  unfold sanitize
  split
  · intro h
    have he:=congrFun h ⟨0,hr⟩
    exact one_ne_zero he
  · assumption

theorem sanitize_rk (A:Columns n r)(S:Finset (Fin n)) : rk A S≤rk (sanitize A) S := by
  unfold rk
  apply Submodule.finrank_mono
  apply span_le.mpr
  rintro v ⟨e,he,rfl⟩
  by_cases h:A e=0
  · rw [h];exact zero_mem _
  · apply subset_span
    exact ⟨e,he,by simp [sanitize,h]⟩

theorem sanitize_bases (A:Columns n r): fullBases A≤fullBases (sanitize A) := by
  unfold fullBases
  apply Finset.card_le_card
  intro S hS
  obtain ⟨hC,hR⟩:=Finset.mem_filter.mp hS
  refine Finset.mem_filter.mpr ⟨hC,?_⟩
  have h:=sanitize_rk A S
  have hr:=rk_le_r (sanitize A) S
  omega

theorem sanitize_left (A:Columns n r){x:ℝ}(hx:2≤x): liftAxis (sanitize A) x≤liftAxis A x := by
  unfold liftAxis
  apply Finset.sum_le_sum
  intro S _
  apply pow_le_pow_right₀ (by linarith)
  have h:=sanitize_rk A S
  omega

theorem sanitize_right (A:Columns n r){x:ℝ}(hx:2≤x): rightAxis (sanitize A) x≤rightAxis A x := by
  unfold rightAxis
  apply Finset.sum_le_sum
  intro S _
  apply div_le_div_of_nonneg_left (pow_nonneg (by nlinarith) _) (pow_pos (by linarith) _)
  exact pow_le_pow_right₀ (by linarith) (sanitize_rk A S)

theorem exists_good_nonzero_columns (m:ℕ)(hm:0<m){x:ℝ}(hx:2≤x)(hx3:x≤3) :
    ∃ A:Columns (3*m) (2*m), (∀e,A e≠0) ∧ span F (Set.range A)=⊤ ∧
      ((3*m).choose (2*m):ℝ)/8≤fullBases A ∧
      liftAxis A x≤64*(growth x)^m ∧ rightAxis A x≤64*(growth x)^(2*m) := by
  obtain ⟨A,hB,hL,hR⟩:=exists_good_columns m hx hx3
  have hBa : ((3*m).choose (2*m):ℝ)/8≤fullBases (sanitize A):=hB.trans (by exact_mod_cast sanitize_bases A)
  have hn:0<(3*m).choose (2*m):=Nat.choose_pos (by omega)
  have hb:0<fullBases (sanitize A):=by
    have hn':(0:ℝ)<((3*m).choose (2*m):ℝ):=by exact_mod_cast hn
    exact_mod_cast (show 0<(fullBases (sanitize A):ℝ) by linarith)
  exact ⟨sanitize A,sanitize_nonzero A (by omega),fullBases_spans _ hb,hBa,(sanitize_left A hx).trans hL,(sanitize_right A hx).trans hR⟩

theorem small_left (A:Columns n r)(hV:span F (Set.range A)=⊤){x:ℝ}(hx:0≤x)(hx2:x≤2) :
    |tutte (doubled A) x 0|≤(2:ℝ)^n := by
  rw [left_axis_eq A hV]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have ha:|x-1|≤1:=abs_le.mpr ⟨by linarith,by linarith⟩
  have hterm:∀ S:Finset (Fin n),|(x-1)^(r-rk A S)*(-1)^(S.card-rk A S)|≤1:=by
    intro S
    rw [abs_mul,abs_pow,abs_pow,abs_neg,abs_one,one_pow,mul_one]
    exact pow_le_one₀ (abs_nonneg _) ha
  calc
    _ ≤ ∑ _S:Finset (Fin n),(1:ℝ) := Finset.sum_le_sum (fun S _=>hterm S)
    _ = _ := by simp

theorem small_right (A:Columns n r){x:ℝ}(hx:0≤x)(hx2:x≤2) :
    |tutte (doubled A) 0 x|≤(2:ℝ)^(2*n) := by
  unfold tutte
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have ha:|x-1|≤1:=abs_le.mpr ⟨by linarith,by linarith⟩
  have hterm:∀ S:Finset (Fin n×Bool),|((0:ℝ)-1)^((doubled A).eRank.toNat-((doubled A).eRk (S:Set _)).toNat)*(x-1)^(S.card-((doubled A).eRk (S:Set _)).toNat)|≤1:=by
    intro S
    rw [zero_sub,abs_mul,abs_pow,abs_pow,abs_neg,abs_one,one_pow,one_mul]
    exact pow_le_one₀ (abs_nonneg _) ha
  calc
    _ ≤ ∑ _S:Finset (Fin n×Bool),(1:ℝ) := Finset.sum_le_sum (fun S _=>hterm S)
    _ = _ := by simp [Nat.mul_comm]
#print axioms exists_good_nonzero_columns
#print axioms small_left
#print axioms small_right
end
end BinaryMW
