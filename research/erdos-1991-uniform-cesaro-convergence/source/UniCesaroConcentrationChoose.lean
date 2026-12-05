module
public import UniCesaroConcentrationPoint

@[expose] public section
noncomputable section
namespace Erdos1991Cesaro.Uniform
open Finset Polynomial Set Real
open scoped BigOperators Classical
set_option maxHeartbeats 400000

/-- Simultaneous net bounds for every pool atom and every partial endpoint.
This is a single finite product law, not an infinite probability argument. -/
theorem discrepancy_net_choice {N M : ℕ} (hN:0<N)
    (hM : (M:ℝ)≤2*(N:ℝ)^(9/8:ℝ))
    (hbig : 8*(100:ℝ)^200 < (N:ℝ))
    {Ω : Fin N→Type*} [∀ i,Fintype (Ω i)]
    (w : ∀ i,Ω i→ℝ) (c : ∀ i,Ω i→Fin M→ℝ[X])
    (hw : ∀ i a,0≤w i a) (hs : ∀ i,∑ a,w i a=1)
    {C : ℝ} (hC:0<C)
    (hc : ∀ i a b θ,0<w i a → θ∈Set.Icc 0 Real.pi →
        |(c i a b).eval (Real.cos θ)|≤coefficientEnvelope C N θ b) :
    ∃ ω : ∀ i,Ω i, (∀i,0<w i (ω i)) ∧
      ∀ (T : Fin (N+1)) (j : Fin (N^6+1)) (b : Fin M),
        |(partialDiscrepancy w c ω T.val b).eval (Real.cos (angleNet N j))| ≤
          (N:ℝ)^(9/16:ℝ)*centeredEnvelope C N (angleNet N j) b := by
  classical
  have hn : 0<(N:ℝ) := by exact_mod_cast hN
  have hn1 : 1≤(N:ℝ) := by exact_mod_cast Nat.succ_le_of_lt hN
  have hM2 : (M:ℝ)≤2*(N:ℝ)^2 := hM.trans (mul_le_mul_of_nonneg_left
    (by rw [←Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)) (by norm_num))
  let J := Fin (N+1) × Fin (N^6+1) × Fin M
  let bad : J → (∀ i,Ω i) → Prop := fun v ω =>
    (N:ℝ)^(9/16:ℝ)*centeredEnvelope C N (angleNet N v.2.1) v.2.2 <
      |(partialDiscrepancy w c ω v.1.val v.2.2).eval (Real.cos (angleNet N v.2.1))|
  have hbad (v:J) : eventMass (productLaw w) (bad v)≤(100:ℝ)^200/(N:ℝ)^12 :=
    discrepancy_point_tail hN w c hw hs hC (angleNet N v.2.1) v.2.2 v.1.val
      (fun i a ha=>hc i a _ _ ha (angleNet_mem hN _))
  have hcard1 : ((N+1:ℕ):ℝ)≤2*(N:ℝ) := by push_cast; linarith
  have hcard6 : ((N^6+1:ℕ):ℝ)≤2*(N:ℝ)^6 := by
    push_cast
    linarith [one_le_pow₀ hn1 (n:=6)]
  have hcard : (Fintype.card J:ℝ)≤8*(N:ℝ)^9 := by
    have he : (Fintype.card J:ℝ)=(N+1:ℝ)*((N:ℝ)^6+1)*(M:ℝ) := by simp [J,mul_assoc]
    rw [he]
    have h1 : (N:ℝ)+1≤2*(N:ℝ) := by linarith
    have h6 : (N:ℝ)^6+1≤2*(N:ℝ)^6 := by exact_mod_cast hcard6
    calc
      _ ≤ (2*(N:ℝ))*(2*(N:ℝ)^6)*(2*(N:ℝ)^2) :=
        mul_le_mul (mul_le_mul h1 h6 (by positivity) (by positivity)) hM2 (by positivity) (by positivity)
      _ = _ := by ring
  have hlim : 8*(100:ℝ)^200 < (N:ℝ)^3 := by
    have ht : (N:ℝ)≤(N:ℝ)^3 := by
      simpa using pow_le_pow_right₀ hn1 (show (1:ℕ)≤3 by norm_num)
    exact hbig.trans_le ht
  have hprob : eventMass (productLaw w) (fun ω=>∃v,bad v ω)<1 := by
    calc
      _ ≤ ∑ v:J,eventMass (productLaw w) (bad v) :=
        eventMass_union _ (productLaw_nonneg w hw) bad
      _ ≤ ∑ _v:J,(100:ℝ)^200/(N:ℝ)^12 := Finset.sum_le_sum (fun v _=>hbad v)
      _ = (Fintype.card J:ℝ)*((100:ℝ)^200/(N:ℝ)^12) := by simp
      _ ≤ 8*(N:ℝ)^9*((100:ℝ)^200/(N:ℝ)^12) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 8*(100:ℝ)^200/(N:ℝ)^3 := by
        rw [show (12:ℕ)=9+3 by norm_num,pow_add]
        field_simp [hn.ne']
      _ < 1 := (div_lt_iff₀ (pow_pos hn _)).2 (by simpa using hlim)
  obtain ⟨ω,hω,hgood⟩ := exists_good_law _ (productLaw_nonneg w hw) (productLaw_total w hs)
    (fun ω=>∃v,bad v ω) hprob
  refine ⟨ω,?_,?_⟩
  · intro i
    by_contra hi
    have hzero : w i (ω i)=0 := le_antisymm (le_of_not_gt hi) (hw i (ω i))
    have he : productLaw w ω=0 := Finset.prod_eq_zero (Finset.mem_univ i) hzero
    linarith
  · intro T j b
    exact le_of_not_gt (fun h=>hgood ⟨(T,j,b),h⟩)

end Erdos1991Cesaro.Uniform
