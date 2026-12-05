module
public import UniCesaroConcentrationChoose
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section
noncomputable section
namespace Erdos1991Cesaro.Uniform
open Finset Polynomial Set Real
open scoped BigOperators Classical
set_option maxHeartbeats 500000

/-- Uniform discrepancy at any observation angle, from the finite simultaneous
net bounds and the elementary cosine-expansion Lipschitz bound. -/
theorem extend_discrepancy_net {N M : ℕ} (hN:0<N) (hNM:N≤M)
    (hM : (M:ℝ)≤2*(N:ℝ)^(9/8:ℝ))
    {Ω : Fin N→Type*} [∀ i,Fintype (Ω i)]
    (w : ∀ i,Ω i→ℝ) (c : ∀ i,Ω i→Fin M→ℝ[X])
    (hw : ∀ i a,0≤w i a) (hs : ∀ i,∑ a,w i a=1)
    {C : ℝ} (hC:0<C)
    (hc : ∀ i a b θ,0<w i a → θ∈Set.Icc 0 Real.pi →
        |(c i a b).eval (Real.cos θ)|≤coefficientEnvelope C N θ b)
    (hdeg : ∀ i a b,(c i a b).natDegree≤2*N)
    (ω : ∀ i,Ω i) (hω : ∀ i,0<w i (ω i))
    (hnet : ∀ (T : Fin (N+1)) (j : Fin (N^6+1)) (b : Fin M),
        |(partialDiscrepancy w c ω T.val b).eval (Real.cos (angleNet N j))| ≤
          (N:ℝ)^(9/16:ℝ)*centeredEnvelope C N (angleNet N j) b)
    (T : ℕ) (hT:T≤N) {θ : ℝ} (hθ:θ∈Set.Icc 0 Real.pi) :
    (∑ b : Fin M, |(partialDiscrepancy w c ω T b).eval (Real.cos θ)|)/(N:ℝ) ≤
      800*C/(N:ℝ)^(1/16:ℝ)+72*Real.pi*C/(N:ℝ) := by
  classical
  have hn : 0<(N:ℝ) := by exact_mod_cast hN
  have hn1 : 1≤(N:ℝ) := by exact_mod_cast Nat.succ_le_of_lt hN
  let t : Fin (N+1) := ⟨T,Nat.lt_succ_of_le hT⟩
  obtain ⟨j,hj⟩:=angleNet_cover hN hθ
  let φ := angleNet N j
  have hφ : φ∈Set.Icc 0 Real.pi := angleNet_mem hN j
  have hN8 : (N:ℝ)^(1/8:ℝ)≤(N:ℝ) := by
    calc
      _ ≤ (N:ℝ)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
      _ = _ := Real.rpow_one _
  have hM2 : (M:ℝ)≤2*(N:ℝ)^2 := hM.trans (mul_le_mul_of_nonneg_left
    (by rw [←Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)) (by norm_num))
  have hsup (b : Fin M) (u : ℝ) (hu : u∈Set.Icc 0 Real.pi) :
      |(partialDiscrepancy w c ω T b).eval (Real.cos u)| ≤ 2*C*(N:ℝ)^2 := by
    rw [partialDiscrepancy_eval]
    calc
      _ ≤ ∑ i : Fin N, |if i.val<T then
          (c i (ω i) b).eval (Real.cos u)-(expectedCoeff w c i b).eval (Real.cos u) else 0| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin N, 2*C*(N:ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        by_cases hi:i.val<T
        · rw [if_pos hi]
          have hh := centeredCoeff_bound w c hw hs (fun k a ha=>hc k a b u ha hu) i (ω i) (hω i)
          apply hh.trans
          unfold centeredEnvelope coefficientEnvelope
          have hg : gridKernel N u b≤1 := by
            unfold gridKernel
            exact (div_le_iff₀ (by positivity : 0<1+(N:ℝ)*|u-chebAngle b|)).2
              (by nlinarith [mul_nonneg hn.le (abs_nonneg (u-chebAngle b))])
          calc
            _ ≤ 2*(C*(N:ℝ)^(1/8:ℝ)*1) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg (by positivity)) (by norm_num)
            _ ≤ _ := by rw [mul_one,←mul_assoc]; exact mul_le_mul_of_nonneg_left hN8 (by positivity)
        · simp [hi]
          positivity
      _ = _ := by simp; ring
  have hoff (b : Fin M) : |(partialDiscrepancy w c ω T b).eval (Real.cos θ)-
      (partialDiscrepancy w c ω T b).eval (Real.cos φ)| ≤
        36*Real.pi*C/(N:ℝ)^2 := by
    have hp : (partialDiscrepancy w c ω T b).natDegree<2*N+1 :=
      Nat.lt_succ_of_le (partialDiscrepancy_degree w c hdeg ω T b)
    have hlip := angular_poly_lipschitz hp (by positivity : 0≤2*C*(N:ℝ)^2) (hsup b) θ φ
    have hd : ((2*N+1:ℕ):ℝ)^2≤9*(N:ℝ)^2 := by
      have h : ((2*N+1:ℕ):ℝ)≤3*(N:ℝ) := by push_cast; linarith
      have hh := pow_le_pow_left₀ (Nat.cast_nonneg _) h 2
      nlinarith
    calc
      _ ≤ 2*(2*C*(N:ℝ)^2)*(((2*N+1:ℕ):ℝ)^2)*|θ-φ| := hlip
      _ ≤ 2*(2*C*(N:ℝ)^2)*(9*(N:ℝ)^2)*(Real.pi/(N:ℝ)^6) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hd (by positivity)) hj (abs_nonneg _) (by positivity)
      _ = _ := by field_simp [hn.ne']; ring
  have hgrid := gridKernel_sum_bound hN hNM hM hφ
  have hnetSum : (∑ b : Fin M, |(partialDiscrepancy w c ω T b).eval (Real.cos φ)|) ≤
      800*C*(N:ℝ)^(15/16:ℝ) := by
    have hpow : (N:ℝ)^(9/16:ℝ)*(N:ℝ)^(1/8:ℝ)*(N:ℝ)^(1/4:ℝ)=(N:ℝ)^(15/16:ℝ) := by
      rw [←Real.rpow_add hn,←Real.rpow_add hn]
      norm_num
    calc
      _ ≤ ∑ b : Fin M, (N:ℝ)^(9/16:ℝ)*centeredEnvelope C N φ b :=
        Finset.sum_le_sum (fun b _=>hnet t j b)
      _ = (2*C*((N:ℝ)^(9/16:ℝ)*(N:ℝ)^(1/8:ℝ)))*(∑ b : Fin M,gridKernel N φ b) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro b _
        unfold centeredEnvelope coefficientEnvelope
        ring
      _ ≤ _ := by
        have hh := mul_le_mul_of_nonneg_left hgrid
          (show 0≤2*C*((N:ℝ)^(9/16:ℝ)*(N:ℝ)^(1/8:ℝ)) by positivity)
        refine hh.trans_eq ?_
        rw [show (2*C*((N:ℝ)^(9/16:ℝ)*(N:ℝ)^(1/8:ℝ)))*(400*(N:ℝ)^(1/4:ℝ)) =
          800*C*((N:ℝ)^(9/16:ℝ)*(N:ℝ)^(1/8:ℝ)*(N:ℝ)^(1/4:ℝ)) by ring,hpow]
  have htot : (∑ b : Fin M, |(partialDiscrepancy w c ω T b).eval (Real.cos θ)|) ≤
      800*C*(N:ℝ)^(15/16:ℝ)+72*Real.pi*C := by
    calc
      _ ≤ ∑ b : Fin M, (|(partialDiscrepancy w c ω T b).eval (Real.cos φ)|+
          36*Real.pi*C/(N:ℝ)^2) := by
        apply Finset.sum_le_sum
        intro b _
        calc
          _ = |((partialDiscrepancy w c ω T b).eval (Real.cos θ)-
                (partialDiscrepancy w c ω T b).eval (Real.cos φ))+
                (partialDiscrepancy w c ω T b).eval (Real.cos φ)| := by congr 1 <;> ring
          _ ≤ _ := (abs_add_le _ _).trans (by linarith [hoff b])
      _ = (∑ b : Fin M, |(partialDiscrepancy w c ω T b).eval (Real.cos φ)|)+
          (M:ℝ)*(36*Real.pi*C/(N:ℝ)^2) := by simp [Finset.sum_add_distrib]
      _ ≤ _ := add_le_add hnetSum
        ((mul_le_mul_of_nonneg_right hM2 (by positivity)).trans_eq (by field_simp [hn.ne']; ring))
  apply (div_le_iff₀ hn).2
  refine htot.trans_eq ?_
  have he : (N:ℝ)^(15/16:ℝ)*(N:ℝ)^(1/16:ℝ)=(N:ℝ) := by
    rw [←Real.rpow_add hn,show (15/16:ℝ)+1/16=1 by norm_num,Real.rpow_one]
  have hp : 0<(N:ℝ)^(1/16:ℝ) := Real.rpow_pos_of_pos hn _
  rw [add_mul,div_mul_cancel₀ _ hn.ne']
  have hfirst : (800*C/(N:ℝ)^(1/16:ℝ))*(N:ℝ)=800*C*(N:ℝ)^(15/16:ℝ) := by
    calc
      _ = (800*C/(N:ℝ)^(1/16:ℝ))*((N:ℝ)^(15/16:ℝ)*(N:ℝ)^(1/16:ℝ)) :=
        congrArg (fun z:ℝ => (800*C/(N:ℝ)^(1/16:ℝ))*z) he.symm
      _ = _ := by field_simp [hp.ne']; try ring
  rw [hfirst]

/-- Actual finite deterministic selection with uniform TV discrepancy ≤1
for every partial endpoint and every observation angle in the full interval. -/
theorem exists_concentrated_block (C : ℝ) (hC:0<C) :
    ∃ N₀ : ℕ, ∀ N≥N₀, ∀ M : ℕ, N≤M →
      (M:ℝ)≤2*(N:ℝ)^(9/8:ℝ) →
      ∀ {Ω : Fin N→Type*} [∀ i,Fintype (Ω i)]
        (w : ∀ i,Ω i→ℝ) (c : ∀ i,Ω i→Fin M→ℝ[X]),
        (∀ i a,0≤w i a) → (∀ i,∑ a,w i a=1) →
        (∀ i a b θ,0<w i a → θ∈Set.Icc 0 Real.pi →
          |(c i a b).eval (Real.cos θ)|≤C*(N:ℝ)^(1/8:ℝ)/(1+(N:ℝ)*|θ-chebAngle b|)) →
        (∀ i a b,(c i a b).natDegree≤2*N) →
        ∃ ω : ∀ i,Ω i, (∀i,0<w i (ω i)) ∧
          ∀ T : ℕ,T≤N → ∀θ∈Set.Icc 0 Real.pi,
            (∑ b : Fin M, |(partialDiscrepancy w c ω T b).eval (Real.cos θ)|)/(N:ℝ)≤1 := by
  let K : ℝ := 2+8*(100:ℝ)^200+(1600*C+1)^16+144*Real.pi*C
  obtain ⟨N₀,hN₀⟩:=exists_nat_gt K
  refine ⟨N₀,?_⟩
  intro N hN M hNM hM Ω _ w c hw hs hc hdeg
  have hKN : K<(N:ℝ) := hN₀.trans_le (by exact_mod_cast hN)
  have hp : 0<(N:ℝ) := (show 0<K by dsimp [K]; positivity).trans hKN
  have hn : 0<N := by exact_mod_cast hp
  have hbig : 8*(100:ℝ)^200<(N:ℝ) := by
    dsimp [K] at hKN
    linarith [pow_nonneg (show 0≤1600*C+1 by positivity) 16,Real.pi_pos,
      mul_nonneg Real.pi_pos.le hC.le]
  have hc' : ∀ i a b θ, 0<w i a → θ∈Set.Icc 0 Real.pi →
      |(c i a b).eval (Real.cos θ)|≤coefficientEnvelope C N θ b := by
    intro i a b θ ha hθ
    simpa [coefficientEnvelope,gridKernel,div_eq_mul_inv] using hc i a b θ ha hθ
  obtain ⟨ω,hω,hnet⟩:=discrepancy_net_choice hn hM hbig w c hw hs hC hc'
  refine ⟨ω,hω,?_⟩
  intro T hT θ hθ
  apply (extend_discrepancy_net hn hNM hM w c hw hs hC hc' hdeg ω hω hnet T hT hθ).trans
  have hpow : (1600*C+1)^16<(N:ℝ) := by
    dsimp [K] at hKN
    linarith [show 0≤8*(100:ℝ)^200 by positivity,
      show 0≤144*Real.pi*C by positivity]
  have hsmall : 1600*C < (N:ℝ)^(1/16:ℝ) := by
    have hh := Real.rpow_lt_rpow (show 0≤(1600*C+1)^16 by positivity) hpow (by norm_num : (0:ℝ)<1/16)
    rw [←Real.rpow_natCast,←Real.rpow_mul (show 0≤1600*C+1 by positivity)] at hh
    norm_num at hh
    linarith
  have hlin : 144*Real.pi*C<(N:ℝ) := by
    dsimp [K] at hKN
    linarith [show 0≤8*(100:ℝ)^200 by positivity,
      show 0≤(1600*C+1)^16 by positivity]
  have h₁ : 800*C/(N:ℝ)^(1/16:ℝ)≤1/2 :=
    (div_le_iff₀ (Real.rpow_pos_of_pos hp _)).2 (by linarith)
  have h₂ : 72*Real.pi*C/(N:ℝ)≤1/2 :=
    (div_le_iff₀ hp).2 (by linarith)
  linarith

#print axioms independent_even_moment
#print axioms discrepancy_net_choice
#print axioms exists_concentrated_block
end Erdos1991Cesaro.Uniform
