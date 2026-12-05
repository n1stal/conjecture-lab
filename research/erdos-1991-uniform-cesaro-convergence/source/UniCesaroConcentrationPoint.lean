module
public import UniCesaroConcentrationMoment
public import UniCesaroConcentrationGrid
public import UniCesaroConcentrationNet

@[expose] public section
noncomputable section
namespace Erdos1991Cesaro.Uniform
open Finset Polynomial Set Real
open scoped BigOperators Classical
set_option maxHeartbeats 500000

def expectedCoeff {N M : ℕ} {Ω : Fin N→Type*} [∀ i,Fintype (Ω i)]
    (w : ∀ i,Ω i→ℝ) (c : ∀ i,Ω i→Fin M→ℝ[X])
    (i : Fin N) (b : Fin M) : ℝ[X] :=
  ∑ a, Polynomial.C (w i a)*c i a b

def partialDiscrepancy {N M : ℕ} {Ω : Fin N→Type*} [∀ i,Fintype (Ω i)]
    (w : ∀ i,Ω i→ℝ) (c : ∀ i,Ω i→Fin M→ℝ[X])
    (ω : ∀ i,Ω i) (T : ℕ) (b : Fin M) : ℝ[X] :=
  ∑ i ∈ (Finset.univ : Finset (Fin N)).filter (fun i=>i.val<T),
    (c i (ω i) b-expectedCoeff w c i b)

theorem expectedCoeff_eval {N M : ℕ} {Ω : Fin N→Type*} [∀ i,Fintype (Ω i)]
    (w : ∀ i,Ω i→ℝ) (c : ∀ i,Ω i→Fin M→ℝ[X]) (i : Fin N) (b : Fin M) (x : ℝ) :
    (expectedCoeff w c i b).eval x = lawExpect (w i) (fun a=>(c i a b).eval x) := by
  simp [expectedCoeff,lawExpect,Polynomial.eval_finsetSum,Polynomial.eval_mul]

theorem partialDiscrepancy_eval {N M : ℕ} {Ω : Fin N→Type*} [∀ i,Fintype (Ω i)]
    (w : ∀ i,Ω i→ℝ) (c : ∀ i,Ω i→Fin M→ℝ[X])
    (ω : ∀ i,Ω i) (T : ℕ) (b : Fin M) (x : ℝ) :
    (partialDiscrepancy w c ω T b).eval x =
      ∑ i : Fin N, if i.val<T then
        (c i (ω i) b).eval x-(expectedCoeff w c i b).eval x else 0 := by
  unfold partialDiscrepancy
  rw [Polynomial.eval_finsetSum,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i.val<T
  · simp only [hi,ite_eq_left,Polynomial.eval_sub]
  · simp [hi]

theorem partialDiscrepancy_degree {N M : ℕ} {Ω : Fin N→Type*} [∀ i,Fintype (Ω i)]
    (w : ∀ i,Ω i→ℝ) (c : ∀ i,Ω i→Fin M→ℝ[X])
    (hc : ∀ i a b,(c i a b).natDegree≤2*N)
    (ω : ∀ i,Ω i) (T : ℕ) (b : Fin M) :
    (partialDiscrepancy w c ω T b).natDegree ≤ 2*N := by
  unfold partialDiscrepancy
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i _
  apply (Polynomial.natDegree_sub_le _ _).trans
  apply max_le (hc i (ω i) b)
  unfold expectedCoeff
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro a _
  exact (Polynomial.natDegree_C_mul_le _ _).trans (hc i a b)

def coefficientEnvelope (C : ℝ) (N : ℕ) {M : ℕ} (θ : ℝ) (b : Fin M) : ℝ :=
  C*(N:ℝ)^(1/8:ℝ)*gridKernel N θ b

def centeredEnvelope (C : ℝ) (N : ℕ) {M : ℕ} (θ : ℝ) (b : Fin M) : ℝ :=
  2*coefficientEnvelope C N θ b

theorem centeredEnvelope_pos {C : ℝ} (hC : 0<C) {N M : ℕ} (hN:0<N)
    (θ : ℝ) (b : Fin M) : 0 < centeredEnvelope C N θ b := by
  have hn : 0<(N:ℝ) := by exact_mod_cast hN
  unfold centeredEnvelope coefficientEnvelope
  exact mul_pos (by norm_num) (mul_pos (mul_pos hC (Real.rpow_pos_of_pos hn _)) (gridKernel_pos _ _ _))

theorem centeredCoeff_bound {N M : ℕ} {Ω : Fin N→Type*} [∀ i,Fintype (Ω i)]
    (w : ∀ i,Ω i→ℝ) (c : ∀ i,Ω i→Fin M→ℝ[X])
    (hw : ∀ i a,0≤w i a) (hs : ∀ i,∑ a,w i a = 1)
    {C : ℝ} {θ : ℝ} {b : Fin M}
    (hc : ∀ i a,0<w i a → |(c i a b).eval (Real.cos θ)| ≤ coefficientEnvelope C N θ b)
    (i : Fin N) (a : Ω i) (ha : 0<w i a) :
    |(c i a b).eval (Real.cos θ)-(expectedCoeff w c i b).eval (Real.cos θ)| ≤
      centeredEnvelope C N θ b := by
  have hE : |(expectedCoeff w c i b).eval (Real.cos θ)|≤coefficientEnvelope C N θ b := by
    rw [expectedCoeff_eval]
    exact lawExpect_abs_le _ _ (hw i) (hs i) (hc i)
  exact (abs_sub _ _).trans ((add_le_add (hc i a ha) hE).trans_eq (by unfold centeredEnvelope; ring))

/-- One exact finite-law tail bound for each individual pool coefficient
at each partial endpoint and each fixed observation angle. -/
theorem discrepancy_point_tail {N M : ℕ} (hN:0<N)
    {Ω : Fin N→Type*} [∀ i,Fintype (Ω i)]
    (w : ∀ i,Ω i→ℝ) (c : ∀ i,Ω i→Fin M→ℝ[X])
    (hw : ∀ i a,0≤w i a) (hs : ∀ i,∑ a,w i a = 1)
    {C : ℝ} (hC:0<C) (θ : ℝ) (b : Fin M) (T : ℕ)
    (hc : ∀ i a,0<w i a → |(c i a b).eval (Real.cos θ)| ≤ coefficientEnvelope C N θ b) :
    eventMass (productLaw w) (fun ω =>
      (N:ℝ)^(9/16:ℝ)*centeredEnvelope C N θ b <
        |(partialDiscrepancy w c ω T b).eval (Real.cos θ)|) ≤
      (100:ℝ)^200/(N:ℝ)^12 := by
  classical
  letI : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
  let B := centeredEnvelope C N θ b
  let A := (N:ℝ)^(9/16:ℝ)
  have hn : 0<(N:ℝ) := by exact_mod_cast hN
  have hn1 : 1≤(N:ℝ) := by exact_mod_cast Nat.succ_le_of_lt hN
  have hB : 0<B := centeredEnvelope_pos hC hN θ b
  have hA : 0<A := Real.rpow_pos_of_pos hn _
  let X : ∀ i,Ω i→ℝ := fun i a=>if i.val<T then
    (c i a b).eval (Real.cos θ)-(expectedCoeff w c i b).eval (Real.cos θ) else 0
  have hz (i : Fin N) : lawExpect (w i) (X i)=0 := by
    by_cases hi : i.val<T
    · simp only [X,ite_eq_left hi,expectedCoeff_eval]
      exact lawExpect_center _ _ (hs i)
    · simp only [X,ite_eq_right hi]
      exact lawExpect_const _ (hs i) 0
  have hx (i : Fin N) (a : Ω i) (ha : 0<w i a) : |X i a|≤B := by
    by_cases hi : i.val<T
    · simpa only [X,ite_eq_left hi] using centeredCoeff_bound w c hw hs hc i a ha
    · simp [X,hi,hB.le]
  have he (ω : ∀ i,Ω i) : (partialDiscrepancy w c ω T b).eval (Real.cos θ) =
      ∑ i,X i (ω i) := partialDiscrepancy_eval w c ω T b _
  simp_rw [he]
  change eventMass (productLaw w) (fun ω=>A*B < |∑ i,X i (ω i)|)≤_
  have hm := independent_even_moment w X hw hs hz hB.le hx 100
  have hm' : lawExpect (productLaw w) (fun ω=>|∑ i,X i (ω i)| ^200) ≤
      (N:ℝ)^100*(100:ℝ)^200*B^200 := by simpa using hm
  have hAp : (N:ℝ)^112≤A^200 := by
    have heq : A^200=(N:ℝ)^(225/2:ℝ) := by
      dsimp [A]
      rw [← Real.rpow_natCast,← Real.rpow_mul hn.le]
      norm_num
    rw [heq,←Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  calc
    _ ≤ lawExpect (productLaw w) (fun ω=>|∑ i,X i (ω i)| ^200)/(A*B)^200 :=
      eventMass_power_tail _ _ (productLaw_nonneg w hw) 200 (mul_pos hA hB)
    _ ≤ ((N:ℝ)^100*(100:ℝ)^200*B^200)/(A*B)^200 :=
      div_le_div_of_nonneg_right hm' (by positivity)
    _ = (N:ℝ)^100*(100:ℝ)^200/A^200 := by rw [mul_pow]; field_simp [hB.ne',hA.ne']
    _ ≤ (N:ℝ)^100*(100:ℝ)^200/(N:ℝ)^112 :=
      div_le_div_of_nonneg_left (by positivity) (pow_pos hn _) hAp
    _ = _ := by
      rw [show (112:ℕ)=100+12 by norm_num,pow_add]
      field_simp [hn.ne']

end Erdos1991Cesaro.Uniform
