module
public import HLTriangle
public import HLDegree

@[expose] public section
namespace HL
open Finset
open scoped BigOperators
set_option maxHeartbeats 2000000

lemma cov_orig (N:ℕ) (hN:100 ≤ N) :
    (∑ i ∈ range (6*N),∑ j ∈ range (6*N),(covScaled (6*N) (2*N) i j)^2) ≤ ((88/1000:ℝ)*(6*(N:ℝ))^3)^2 := by
  have hb:=cov_sq_bound (6*N) (2*N) (by omega)
  have hsub : 6*N-2*N-1=4*N-1 := by omega
  rw [hsub] at hb
  have hF:=orig_tail_bound N
  have hbound:=tailF_bound N hN
  push_cast at hb
  linarith [hb,hF,hbound]

lemma kernel_sq_simple {n t u:ℕ} (ht:t ≤ n) (hu:u ≤ n) :
    kernelN n t u ^2 ≤ (n:ℝ)^4 := by
  wlog htu : t ≤ u generalizing t u
  · rw [kernel_symm]; exact this hu ht (by omega)
  rw [kernel_of_le htu]
  have ht0 : (0:ℝ) ≤ t := by positivity
  have hu0 : (0:ℝ) ≤ u := by positivity
  have htn : (t:ℝ) ≤ n := by exact_mod_cast ht
  have hun : (u:ℝ) ≤ n := by exact_mod_cast hu
  have hprod : (t:ℝ)*((n:ℝ)-u) ≤ (n:ℝ)^2 := by
    calc
      _ ≤ (n:ℝ)*((n:ℝ)-u) := mul_le_mul_of_nonneg_right htn (sub_nonneg.mpr hun)
      _ ≤ _ := by nlinarith
  have hp0 : 0 ≤ (t:ℝ)*((n:ℝ)-u) := mul_nonneg ht0 (sub_nonneg.mpr hun)
  nlinarith [sq_nonneg ((n:ℝ)^2-(t:ℝ)*((n:ℝ)-u)),mul_nonneg hp0 (sub_nonneg.mpr hprod)]

lemma cov_crude (n r:ℕ) (hr:r < n) :
    (∑ i ∈ range n,∑ j ∈ range n,(covScaled n r i j)^2) ≤ (2*(n:ℝ)^3)^2 := by
  apply (cov_sq_bound n r hr).trans
  have hsum : (∑ t ∈ range (n-r-1),∑ u ∈ range (n-r-1),(kernelN n (t+1) (u+1))^2) ≤ (n:ℝ)^6 := by
    have h : (∑ t ∈ range (n-r-1),∑ u ∈ range (n-r-1),(kernelN n (t+1) (u+1))^2) ≤ ∑ t ∈ range (n-r-1),∑ u ∈ range (n-r-1),(n:ℝ)^4 := by
      apply sum_le_sum
      intro i hi
      apply sum_le_sum
      intro j hj
      have hi':i < n-r-1:=mem_range.mp hi
      have hj':j < n-r-1:=mem_range.mp hj
      exact kernel_sq_simple (by omega) (by omega)
    simp only [sum_const,card_range,nsmul_eq_mul] at h
    have hs : ((n-r-1:ℕ):ℝ) ≤ n := by exact_mod_cast (by omega : n-r-1 ≤ n)
    have hs0 : (0:ℝ) ≤ ((n-r-1:ℕ):ℝ) := by positivity
    have hn : (0:ℝ) ≤ n := by positivity
    have hh : ((n-r-1:ℕ):ℝ)^2 ≤ (n:ℝ)^2 := by nlinarith [mul_nonneg hs0 (sub_nonneg.mpr hs)]
    nlinarith [mul_le_mul_of_nonneg_right hh (show 0 ≤ (n:ℝ)^4 by positivity)]
  have hn : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hp : (n:ℝ)^4 ≤ (n:ℝ)^6 := by nlinarith [mul_nonneg (show 0 ≤ (n:ℝ)^4 by positivity) (show 0 ≤ (n:ℝ)^2-1 by nlinarith)]
  nlinarith

lemma a_lower_cov (n r:ℕ) (hr:r < n) (B:ℝ) (hB:0 < B)
    (hcov : (∑ i ∈ range n,∑ j ∈ range n,(covScaled n r i j)^2) ≤ B^2)
    (hne:(LRatios n (r+1)).Nonempty) : (n:ℝ)/B ≤ algebraicConnectivity n (r+1) := by
  apply le_csInf hne
  rintro v ⟨x,hx,hxs,rfl⟩
  apply (le_div_iff₀ hx).2
  have hbound := variance_bound n r (inc r (extend x)) B hB.le hcov
  rw [variance_inc,variance,mass_extend,hxs,zero_pow (by decide : 2≠0),sub_zero,normN_extend] at hbound
  have hE := tree_energy_lower n r hr (extend x)
  rw [lN_extend] at hE
  have h := hbound.trans (mul_le_mul_of_nonneg_left hE hB.le)
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ hB).2
  nlinarith

noncomputable def challengerY (N i:ℕ) : ℝ :=
  if 3*N-1 < i then tailP (6*N) (6*N-i) else 0

lemma challengerY_zero {N i:ℕ} (h:i ≤ 3*N-1) : challengerY N i=0 := by simp [challengerY,not_lt_of_ge h]

lemma challenger_norm (N:ℕ) (hN:1 ≤ N) : normN (6*N) (challengerY N)=tailD N := by
  unfold normN
  have h : (∑ i ∈ range (6*N),(challengerY N i)^2) =
      ∑ i ∈ range (6*N),if 3*N-1 < i then (tailP (6*N) (6*N-i))^2 else 0 := by
    apply sum_congr rfl
    intro i hi
    unfold challengerY
    split_ifs <;> simp
  rw [h,tail_reindex (6*N) (3*N-1) (by omega) (fun t=>(tailP (6*N) t)^2)]
  rw [show 6*N-(3*N-1)-1=3*N by omega,challenger_tail_D]

lemma challenger_variance (N:ℕ) (hN:1 ≤ N) :
    variance (6*N) (lift (6*N) (3*N-1) (challengerY N))=tailV N := by
  rw [variance_lift]
  have h : (∑ i ∈ range (6*N),∑ j ∈ range (6*N),
        covScaled (6*N) (3*N-1) i j * challengerY N i * challengerY N j) =
      ∑ i ∈ range (6*N),∑ j ∈ range (6*N),if 3*N-1 < i ∧ 3*N-1 < j then
        kernelN (6*N) (6*N-i) (6*N-j)*tailP (6*N) (6*N-i)*tailP (6*N) (6*N-j) else 0 := by
    apply sum_congr rfl
    intro i hi
    apply sum_congr rfl
    intro j hj
    by_cases hi':3*N-1 < i
    · by_cases hj':3*N-1 < j
      · simp [hi',hj',challengerY,cov_tail (mem_range.mp hi) (mem_range.mp hj) hi' hj']
      · simp [hi',hj',challengerY]
    · simp [hi',challengerY]
  rw [h,tail_double_reindex (6*N) (3*N-1) (by omega) (fun t u=>kernelN (6*N) t u*tailP (6*N) t*tailP (6*N) u)]
  rw [show 6*N-(3*N-1)-1=3*N by omega,challenger_tail_V]

lemma tailD_pos (N:ℕ) (hN:1 ≤ N) : 0 < tailD N := by
  rw [←challenger_tail_D]
  have h : 0 ∈ range (3*N) := mem_range.mpr (by omega)
  have hp : 0 < tailP (6*N) 1 := by
    unfold tailP
    have hn : (1:ℝ) < (6*N:ℕ) := by exact_mod_cast (by omega : 1 < 6*N)
    push_cast at hn
    norm_num; linarith
  have hb := single_le_sum (f:=fun t=>(tailP (6*N) (t+1))^2)
    (fun _ _=>sq_nonneg _) h
  norm_num at hb
  exact lt_of_lt_of_le (by positivity) hb

noncomputable def challengerLift (N:ℕ) : ℕ→ℝ :=
  lift (6*N) (3*N-1) (challengerY N)

noncomputable def challengerX (N:ℕ) : ℕ→ℝ :=
  fun i=>challengerLift N i - mass (6*N) (challengerLift N)/(6*(N:ℝ))

lemma challenger_centered (N:ℕ) (hN:1 ≤ N) : mass (6*N) (challengerX N)=0 := by
  have hNp : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hn : (6*(N:ℝ))≠0 := by positivity
  unfold challengerX mass
  rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]
  field_simp
  ring

lemma challenger_x_norm (N:ℕ) (hN:1 ≤ N) :
    (6*(N:ℝ))*normN (6*N) (challengerX N)=tailV N := by
  have h := variance_shift (6*N) (challengerLift N)
    (-mass (6*N) (challengerLift N)/(6*(N:ℝ)))
  have heq : (fun i=>challengerLift N i+ (-mass (6*N) (challengerLift N)/(6*(N:ℝ))))=challengerX N := by
    funext i
    unfold challengerX
    ring
  rw [heq,variance,challenger_centered N hN,zero_pow (by decide:2≠0),sub_zero] at h
  rw [Nat.cast_mul,Nat.cast_ofNat] at h
  rw [h]
  exact challenger_variance N hN

lemma challenger_x_energy (N:ℕ) (hN:1 ≤ N) :
    lN (6*N) (3*N) (challengerX N)=tailD N := by
  unfold challengerX
  simp_rw [sub_eq_add_neg]
  rw [lN_shift]
  unfold challengerLift
  have h := lift_energy (6*N) (3*N-1) (challengerY N) (fun i hi=>challengerY_zero hi)
  rw [show 3*N-1+1=3*N by omega,challenger_norm N hN] at h
  exact h

lemma challenger_x_pos (N:ℕ) (hN:1 ≤ N):0 < normN (6*N) (challengerX N) := by
  have hNp : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hV := tailV_bound N hN
  have hD := tailD_pos N hN
  have hn : 0 < (6*(N:ℝ)) := by positivity
  have hv : 0 < tailV N := lt_of_lt_of_le (by positivity) hV
  rw [←challenger_x_norm N hN] at hv
  exact pos_of_mul_pos_right hv hn.le

lemma lr_nonempty_N (N k:ℕ) (hN:1 ≤ N) : (LRatios (6*N) k).Nonempty := by
  refine ⟨_,(fun i:Fin (6*N)=>challengerX N i.val),?_,?_,rfl⟩
  · rw [normN_restrict]; exact challenger_x_pos N hN
  · rw [mass_restrict]; exact challenger_centered N hN

lemma a_orig_lower (N:ℕ) (hN:100 ≤ N) :
    1/((88/1000:ℝ)*(6*(N:ℝ))^2) ≤ algebraicConnectivity (6*N) (2*N+1) := by
  have hNp : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hb:=a_lower_cov (6*N) (2*N) (by omega) ((88/1000:ℝ)*(6*(N:ℝ))^3) (by positivity)
    (cov_orig N hN) (lr_nonempty_N N (2*N+1) (by omega))
  rw [Nat.cast_mul,Nat.cast_ofNat] at hb
  convert hb using 1; field_simp

lemma a_challenger_pos (N:ℕ) (hN:1 ≤ N) :
    0 < algebraicConnectivity (6*N) (3*N) := by
  have hNp : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hb:=a_lower_cov (6*N) (3*N-1) (by omega) (2*((6*N:ℕ):ℝ)^3) (by positivity)
    (cov_crude (6*N) (3*N-1) (by omega)) (lr_nonempty_N N (3*N-1+1) hN)
  rw [show 3*N-1+1=3*N by omega] at hb
  exact lt_of_lt_of_le (by positivity) hb

lemma a_challenger_upper (N:ℕ) (hN:1 ≤ N) :
    algebraicConnectivity (6*N) (3*N) ≤ 1/((3/50:ℝ)*(6*(N:ℝ))^2) := by
  have hNp : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  let x : Fin (6*N)→ℝ := fun i=>challengerX N i.val
  have hxp : 0 < normSq x := by dsimp [x]; rw [normN_restrict]; exact challenger_x_pos N hN
  have hxs : (∑ i,x i)=0 := by dsimp [x]; rw [mass_restrict]; exact challenger_centered N hN
  have hle : algebraicConnectivity (6*N) (3*N) ≤ Lform (3*N) x / normSq x := by
    apply csInf_le
    · refine ⟨0,?_⟩
      rintro v ⟨z,hz,_,rfl⟩
      exact div_nonneg (by unfold Lform; exact sum_nonneg fun i _=>sum_nonneg fun j _=>by split_ifs <;> positivity) hz.le
    · exact ⟨x,hxp,hxs,rfl⟩
  apply hle.trans
  dsimp [x]
  rw [lN_restrict,normN_restrict,challenger_x_energy N hN]
  have hx := challenger_x_pos N hN
  apply (div_le_iff₀ hx).2
  have hb:=tailV_bound N hN
  rw [←challenger_x_norm N hN] at hb
  have hn : 0 < (6*(N:ℝ)) := by positivity
  have hden : 0 < (3/50:ℝ)*(6*(N:ℝ))^2 := by positivity
  rw [div_mul_eq_mul_div,one_mul]
  apply (le_div_iff₀ hden).2
  apply (le_of_mul_le_mul_left ?_ hn)
  calc
    _ = (3/50:ℝ)*(6*(N:ℝ))^3*tailD N := by ring
    _ ≤ _ := hb

theorem infinite_ratio_counterexamples (N:ℕ) (hN:100 ≤ N) :
    0 < algebraicConnectivity (6*N) ((6*N)/3+1) ∧
    0 < algebraicConnectivity (6*N) (3*N) ∧
    qIndex (6*N) ((6*N)/3+1) / algebraicConnectivity (6*N) ((6*N)/3+1) <
      qIndex (6*N) (3*N) / algebraicConnectivity (6*N) (3*N) := by
  have hNp : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hpow : 0 < (6*(N:ℝ))^2 := by positivity
  rw [show 6*N/3+1=2*N+1 by omega]
  have ho:=a_orig_lower N hN
  have hc:=a_challenger_upper N (by omega)
  have hop : 0 < algebraicConnectivity (6*N) (2*N+1) := lt_of_lt_of_le (by positivity) ho
  have hcp:=a_challenger_pos N (by omega)
  refine ⟨hop,hcp,?_⟩
  have hq1:=qIndex_upper_of (6*N) (2*N+1) (by omega) (by omega)
  have hq2:=qIndex_lower_of (6*N) (3*N) (by omega) (by omega)
  push_cast at hq1 hq2
  let b : ℝ := (88/1000:ℝ)*(6*(N:ℝ))^2
  let c : ℝ := (3/50:ℝ)*(6*(N:ℝ))^2
  have hb : 0 < b := by dsimp [b]; positivity
  have hc0 : 0 < c := by dsimp [c]; positivity
  have hu : qIndex (6*N) (2*N+1)/algebraicConnectivity (6*N) (2*N+1) ≤ 2*(2*(N:ℝ)+1)*b := by
    apply (div_le_iff₀ hop).2
    have hh : 1 ≤ b*algebraicConnectivity (6*N) (2*N+1) := by
      have h := (div_le_iff₀ hb).1 ho
      linarith
    calc
      _ ≤ 2*(2*(N:ℝ)+1) := by exact hq1
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hh (show 0 ≤ 2*(2*(N:ℝ)+1) by positivity)]
  have hl : 2*(3*(N:ℝ)-1)*c ≤ qIndex (6*N) (3*N)/algebraicConnectivity (6*N) (3*N) := by
    apply (le_div_iff₀ hcp).2
    have hh : c*algebraicConnectivity (6*N) (3*N) ≤ 1 := by
      have h := (le_div_iff₀ hc0).1 hc
      linarith
    have hn : (1:ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
    calc
      _ ≤ 2*(3*(N:ℝ)-1) := by nlinarith [mul_le_mul_of_nonneg_left hh (show 0 ≤ 2*(3*(N:ℝ)-1) by linarith)]
      _ ≤ _ := hq2
  apply hu.trans_lt (lt_of_lt_of_le ?_ hl)
  have hn : (100:ℝ) ≤ N := by exact_mod_cast hN
  dsimp [b,c]
  have hs : 2*(2*(N:ℝ)+1)*(88/1000:ℝ) < 2*(3*(N:ℝ)-1)*(3/50:ℝ) := by linarith
  exact (by nlinarith [mul_lt_mul_of_pos_right hs hpow])
#print axioms infinite_ratio_counterexamples
end HL
