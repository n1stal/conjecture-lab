module
public import HLDistSum
public import HLGrid
@[expose] public section
namespace HL
open scoped BigOperators
open Finset
set_option maxHeartbeats 2000000

lemma prox_total_nonneg (n k:ℕ) (hn:0 < n) : 0 ≤ sInf (distanceTotals n k) := by
  apply le_csInf (totals_nonempty n k hn)
  rintro v ⟨i,hi,rfl⟩
  unfold totalDist
  positivity

lemma remote_total_nonneg (n k:ℕ) (hk:0 < k) (hkn:k ≤ n) : 0 ≤ sSup (distanceTotals n k) := by
  have h : totalDist n (k-1) 0 ∈ distanceTotals n k := ⟨0,by omega,rfl⟩
  exact (show 0 ≤ totalDist n (k-1) 0 by unfold totalDist; positivity).trans (le_csSup (totals_bddAbove n k hk hkn) h)

lemma prox_orig_upper (N:ℕ) (hN:1 ≤ N) :
    sInf (distanceTotals (10*N) (5*N)) ≤ (25/2:ℝ)*(N:ℝ)^2+(15/2:ℝ)*(N:ℝ)-1 := by
  have hv : totalDist (10*N) (5*N-1) (5*N-1) ∈ distanceTotals (10*N) (5*N) :=
    ⟨5*N-1,by omega,rfl⟩
  apply (csInf_le (totals_bddBelow _ _) hv).trans
  rw [total_root _ _ (by omega)]
  rw [show 10*N-(5*N-1)-1=5*N by omega]
  push_cast [Nat.cast_sub (by omega : 1 ≤ 5*N)]
  ring_nf
  exact le_rfl

lemma prox_challenger_lower (N:ℕ) (hN:1 ≤ N) :
    (17*(N:ℝ)^2+6*(N:ℝ)-5/4) ≤ sInf (distanceTotals (10*N) (4*N)) := by
  apply le_csInf (totals_nonempty _ _ (by omega))
  rintro v ⟨i,hi,rfl⟩
  rw [total_formula _ _ _ (by omega) hi]
  rw [show 4*N-1+1=4*N by omega,show 10*N-(4*N-1)-1=6*N by omega]
  let x : ℕ := i-(4*N-1)
  have hx : x ≤ 6*N := by dsimp [x]; omega
  change _ ≤ ((4*N:ℕ):ℝ)*x+(x:ℝ)*((x:ℝ)-1)/2+((6*N-x:ℕ):ℝ)*(((6*N-x:ℕ):ℝ)+1)/2+
    (if i < 4*N-1 then ((10*N:ℕ):ℝ)-1 else ((4*N-1:ℕ):ℝ))
  push_cast [Nat.cast_sub hx,Nat.cast_sub (by omega : 1 ≤ 4*N)]
  have hn : (0:ℝ) ≤ N := by positivity
  split_ifs <;> nlinarith [sq_nonneg ((x:ℝ)-(N:ℝ)-1/2)]

lemma remote_original_upper (n k:ℕ) (hk:0 < k) (hkn:k ≤ n) :
    sSup (distanceTotals n k) ≤ (k:ℝ)*(n-k:ℕ)+((n-k:ℕ):ℝ)*(((n-k:ℕ):ℝ)+1)/2+n := by
  apply csSup_le (totals_nonempty n k (by omega))
  rintro v ⟨i,hi,rfl⟩
  have h := total_upper n (k-1) i (by omega) hi
  rwa [show k-1+1=k by omega,show n-(k-1)-1=n-k by omega] at h

lemma remote_challenger_lower (N:ℕ) (hN:1 ≤ N) :
    32*(N:ℝ)^2-2*(N:ℝ) ≤ sSup (distanceTotals (10*N) (6*N)) := by
  have hb := totals_bddAbove (10*N) (6*N) (by omega) (by omega)
  have hv : totalDist (10*N) (6*N-1) (10*N-1) ∈ distanceTotals (10*N) (6*N) :=
    ⟨10*N-1,by omega,rfl⟩
  apply le_trans _ (le_csSup hb hv)
  have h := total_endpoint_lower (10*N) (6*N-1) (by omega)
  rw [show 6*N-1+1=6*N by omega,show 10*N-(6*N-1)-1=4*N by omega] at h
  push_cast at h
  nlinarith

lemma prox_margin (N:ℝ) (hN:100 ≤ N) :
    (10*N)*((25/2:ℝ)*N^2+(15/2:ℝ)*N-1) <
      (8*N-2)*(17*N^2+6*N-5/4) := by
  let u := N-100
  have hu:0 ≤ u := sub_nonneg.mpr hN
  have hNu:N=u+100 := by dsimp [u]; ring
  apply sub_pos.mp
  rw [hNu]
  calc
    _ = 11*u^3 + 3239*u^2 + 317788*u + (20777605/2:ℝ) := by ring
    _ > 0 := by positivity

theorem conjecture22_product_counterexamples (N:ℕ) (hN:100 ≤ N) :
    qIndex (10*N) ((10*N)/2)*proximity (10*N) ((10*N)/2) <
      qIndex (10*N) (4*N)*proximity (10*N) (4*N) := by
  rw [show 10*N/2=5*N by omega]
  have hq1:=qIndex_upper_of (10*N) (5*N) (by omega) (by omega)
  have hq2:=qIndex_lower_of (10*N) (4*N) (by omega) (by omega)
  push_cast at hq1 hq2
  have hp1:=prox_orig_upper N (by omega)
  have hp2:=prox_challenger_lower N (by omega)
  have hn:(100:ℝ) ≤ N := by exact_mod_cast hN
  have hu : qIndex (10*N) (5*N)*sInf (distanceTotals (10*N) (5*N)) ≤ (10*(N:ℝ))*((25/2:ℝ)*(N:ℝ)^2+(15/2:ℝ)*(N:ℝ)-1) := by
    apply mul_le_mul _ hp1 (prox_total_nonneg _ _ (by omega)) (by linarith)
    linarith
  have hl : (8*(N:ℝ)-2)*(17*(N:ℝ)^2+6*(N:ℝ)-5/4) ≤ qIndex (10*N) (4*N)*sInf (distanceTotals (10*N) (4*N)) := by
    apply mul_le_mul _ hp2 _ (by linarith)
    · linarith
    · nlinarith [sq_nonneg (N:ℝ)]
  unfold proximity
  rw [←mul_div_assoc,←mul_div_assoc]
  apply div_lt_div_of_pos_right (hu.trans_lt ((prox_margin _ hn).trans_le hl))
  push_cast
  linarith

lemma remote_margin (N:ℝ) (hN:100 ≤ N) (d:ℝ) (hd:d=2∨d=3) :
    2*(5*N+d)*((5*N+d)*(5*N-d)+(5*N-d)*(5*N-d+1)/2+10*N) <
      (12*N-2)*(32*N^2-2*N) := by
  let u := N-100
  have hu:0 ≤ u := sub_nonneg.mpr hN
  have hNu:N=u+100 := by dsimp [u]; ring
  rcases hd with rfl|rfl
  · apply sub_pos.mp
    rw [hNu]
    calc
      _ = 9*u^3+2437*u^2+217424*u+6372412 := by ring
      _ > 0 := by positivity
  · apply sub_pos.mp
    rw [hNu]
    calc
      _ = 9*u^3+2412*u^2+212479*u+6127936 := by ring
      _ > 0 := by positivity

lemma remote_product_one (N:ℕ) (hN:100 ≤ N) (d:ℕ) (hd:d=2∨d=3) :
    qIndex (10*N) (5*N+d)*remoteness (10*N) (5*N+d) <
      qIndex (10*N) (6*N)*remoteness (10*N) (6*N) := by
  have hdle:d ≤ 3:=by omega
  have hq1:=qIndex_upper_of (10*N) (5*N+d) (by omega) (by omega)
  have hq2:=qIndex_lower_of (10*N) (6*N) (by omega) (by omega)
  push_cast at hq1 hq2
  have hp1:=remote_original_upper (10*N) (5*N+d) (by omega) (by omega)
  rw [show 10*N-(5*N+d)=5*N-d by omega] at hp1
  push_cast [Nat.cast_sub (by omega : d ≤ 5*N)] at hp1
  have hp2:=remote_challenger_lower N (by omega)
  have hn:(100:ℝ) ≤ N := by exact_mod_cast hN
  have hd' : (d:ℝ)=2∨(d:ℝ)=3 := by rcases hd with rfl|rfl <;> norm_num
  have hpd : (0:ℝ) ≤ d := by positivity
  have hu : qIndex (10*N) (5*N+d)*sSup (distanceTotals (10*N) (5*N+d)) ≤ 2*(5*(N:ℝ)+d)*((5*(N:ℝ)+d)*(5*(N:ℝ)-d)+(5*(N:ℝ)-d)*(5*(N:ℝ)-d+1)/2+10*(N:ℝ)) := by
    apply mul_le_mul hq1 hp1 (remote_total_nonneg _ _ (by omega) (by omega)) (by positivity)
  have hl : (12*(N:ℝ)-2)*(32*(N:ℝ)^2-2*(N:ℝ)) ≤ qIndex (10*N) (6*N)*sSup (distanceTotals (10*N) (6*N)) := by
    apply mul_le_mul _ hp2 _ (by linarith)
    · linarith
    · nlinarith [mul_nonneg (show 0 ≤ (N:ℝ) by positivity) (show 0 ≤ (N:ℝ)-1 by linarith)]
  unfold remoteness
  rw [←mul_div_assoc,←mul_div_assoc]
  apply div_lt_div_of_pos_right (hu.trans_lt ((remote_margin _ hn _ hd').trans_le hl))
  push_cast
  linarith

theorem conjecture23_product_counterexamples (N:ℕ) (hN:100 ≤ N) :
    (qIndex (10*N) ((10*N)/2+2)*remoteness (10*N) ((10*N)/2+2) <
      qIndex (10*N) (6*N)*remoteness (10*N) (6*N)) ∧
    (qIndex (10*N) ((10*N)/2+3)*remoteness (10*N) ((10*N)/2+3) <
      qIndex (10*N) (6*N)*remoteness (10*N) (6*N)) := by
  rw [show 10*N/2=5*N by omega]
  exact ⟨remote_product_one N hN 2 (Or.inl rfl),remote_product_one N hN 3 (Or.inr rfl)⟩

#print axioms conjecture22_product_counterexamples
#print axioms conjecture23_product_counterexamples
end HL
