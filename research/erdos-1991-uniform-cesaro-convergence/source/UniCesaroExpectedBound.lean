module
public import UniCesaroKernelDCT
public import UniCesaroAbel
public import Mathlib.Data.Fin.Embedding

@[expose] public section
noncomputable section
namespace Erdos1991Cesaro.Uniform
open Finset Set Real Polynomial Filter
open scoped BigOperators Classical Topology Polynomial

theorem specialized_aliasRow_norm_le {a:ℝ}(w:SmoothBump a)(L:ℤ→ℝ)
    (hL:∀ℓ,0≤L ℓ)
    (hb:∀ℓ u,|u|≤1→‖aliasCoeff w ℓ u‖≤L ℓ)
    {n:ℕ}(hn:0<n)(ℓ:ℤ)(θ φ:ℝ) :
    ‖aliasRow n ℓ (aliasCoeff w ℓ) θ φ‖≤(2*(n:ℝ))*L ℓ := by
  unfold aliasRow aliasKernel
  rw [norm_mul,circlePhase_norm,one_mul]
  refine (norm_sum_le _ _).trans ?_
  calc
    _≤∑k∈Finset.Ioo (-(n:ℤ)) (n:ℤ),L ℓ := by
      apply Finset.sum_le_sum
      intro k hk
      rw [norm_mul,circlePhase_norm,mul_one]
      exact hb ℓ _ (int_freq_abs_le hn hk)
    _=((Finset.Ioo (-(n:ℤ)) (n:ℤ)).card:ℝ)*L ℓ := by simp
    _≤_ := by
      apply mul_le_mul_of_nonneg_right _ (hL ℓ)
      have hc : (Finset.Ioo (-(n:ℤ)) (n:ℤ)).card≤2*n := by
        rw [Int.card_Ioo]
        omega
      exact_mod_cast hc

theorem summedAlias_summable {a:ℝ}(w:SmoothBump a)(L:ℤ→ℝ)
    (hL:∀ℓ,0≤L ℓ)(hSum:Summable L)
    (hb:∀ℓ u,|u|≤1→‖aliasCoeff w ℓ u‖≤L ℓ)
    {n:ℕ}(hn:0<n)(θ φ:ℝ) :
    Summable (fun ℓ:ℤ=>aliasRow n ℓ (aliasCoeff w ℓ) θ φ) := by
  exact (hSum.mul_left (2*(n:ℝ))).of_norm_bounded
    (fun ℓ=>specialized_aliasRow_norm_le w L hL hb hn ℓ θ φ)

def aliasPartial {a:ℝ}(w:SmoothBump a)(N T:ℕ)(ℓ:ℤ)(θ φ:ℝ):ℂ :=
  (1/(N:ℂ))*∑ n∈Finset.Icc N T,aliasRow n ℓ (aliasCoeff w ℓ) θ φ

theorem aliasPartial_norm {a:ℝ}(w:SmoothBump a)(L:ℤ→ℝ)
    (hL:∀ℓ,0≤L ℓ)
    (hb:∀ℓ u,|u|≤1→‖aliasCoeff w ℓ u‖≤L ℓ)
    {N T:ℕ}(hN:2≤N)(hT:N≤T)(hT2:T<2*N)(ℓ:ℤ)(θ φ:ℝ) :
    ‖aliasPartial w N T ℓ θ φ‖≤4*(N:ℝ)*L ℓ := by
  have hNR : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  unfold aliasPartial
  rw [norm_mul,norm_div,norm_one,Complex.norm_natCast]
  have hsum : ‖∑ n∈Finset.Icc N T,aliasRow n ℓ (aliasCoeff w ℓ) θ φ‖
       ≤(N:ℝ)*(4*(N:ℝ)*L ℓ) := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _≤∑n∈Finset.Icc N T,4*(N:ℝ)*L ℓ := by
        apply Finset.sum_le_sum
        intro n hn
        have hnp := Finset.mem_Icc.mp hn
        have hn0:0<n := by omega
        refine (specialized_aliasRow_norm_le w L hL hb hn0 ℓ θ φ).trans ?_
        have hcast : (n:ℝ)≤2*(N:ℝ) := by exact_mod_cast (show n≤2*N by omega)
        have hh := mul_le_mul_of_nonneg_left hcast (by norm_num:0≤(2:ℝ))
        exact mul_le_mul_of_nonneg_right (by linarith only [hh]) (hL ℓ)
      _≤_ := by
        simp only [Finset.sum_const,nsmul_eq_mul]
        have hc : (Finset.Icc N T).card≤N := by rw [Nat.card_Icc]; omega
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc)
          (mul_nonneg (by positivity) (hL ℓ))
  have hd : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  calc
    _≤ (1/(N:ℝ))*((N:ℝ)*(4*(N:ℝ)*L ℓ)) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _=_ := by field_simp [hd.ne'] <;> ring

theorem aliasPartial_norm_summable {a:ℝ}(w:SmoothBump a)(L:ℤ→ℝ)
    (hL:∀ℓ,0≤L ℓ)(hSum:Summable L)
    (hb:∀ℓ u,|u|≤1→‖aliasCoeff w ℓ u‖≤L ℓ)
    {N T:ℕ}(hN:2≤N)(hT:N≤T)(hT2:T<2*N)(θ φ:ℝ) :
    Summable (fun ℓ:ℤ=>‖aliasPartial w N T ℓ θ φ‖) := by
  apply (hSum.mul_left (4*(N:ℝ))).of_norm_bounded
  intro ℓ
  rw [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
  exact aliasPartial_norm w L hL hb hN hT hT2 ℓ θ φ

theorem localPartial_eq {a:ℝ}(w:SmoothBump a)(ha:a<1/4)
    (L:ℤ→ℝ)(hL:∀ℓ,0≤L ℓ)(hSum:Summable L)
    (hb:∀ℓ u,|u|≤1→‖aliasCoeff w ℓ u‖≤L ℓ)
    {N T:ℕ}(hN:2≤N)(θ:ℝ){φ:ℝ}(hφ:φ∈Set.Icc 0 Real.pi) :
    (1/(N:ℂ))*∑n∈Finset.Icc N T,localKernel w n θ φ =
    ∑'ℓ:ℤ,aliasPartial w N T ℓ θ φ := by
  unfold aliasPartial
  rw [tsum_mul_left,Summable.tsum_finsetSum]
  · apply congrArg (fun z:ℂ=>(1/(N:ℂ))*z)
    apply Finset.sum_congr rfl
    intro n hn
    have hn0:0<n := by have := (Finset.mem_Icc.mp hn).1; omega
    exact localKernel_eq_alias w ha L hSum hb hn0 θ hφ
  · intro n hn
    have hn0:0<n := by have := (Finset.mem_Icc.mp hn).1; omega
    exact summedAlias_summable w L hL hSum hb hn0 θ φ

theorem positive_pool_le_full {M:ℕ}(F:ℝ→ℝ)(hF:∀x,0≤F x) :
    ∑b:Fin M,F (chebAngle b)≤∑b:Fin (2*M),F (circleAngle b) := by
  let e : Fin M↪Fin (2*M) := Fin.castLEEmb (by omega)
  have he : ∀b:Fin M,circleAngle (e b)=chebAngle b := by intro b; rfl
  simp_rw [←he]
  calc
    _=∑ b∈(Finset.univ:Finset (Fin M)).map e,F (circleAngle b) := by
      rw [Finset.sum_map]
    _≤_ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _=>hF _)

/-- A bound for the sum of true local kernels over the actual shared
positive-half-circle pool, for every partial endpoint. -/
theorem local_kernel_block_bound {a:ℝ}(w:SmoothBump a)(ha:0<a)(ha':a<1/4) :
    ∃ K:ℝ,0<K ∧ ∀ {N M T:ℕ},2≤N→N≤M→N≤T→T<2*N→∀ θ:ℝ,
     (1/(M:ℝ))*∑b:Fin M,
       ‖(1/(N:ℂ))*∑n∈Finset.Icc N T,localKernel w n θ (chebAngle b)‖≤K := by
  obtain ⟨L,hL,hW,hNorm,hLip,hSec⟩ := alias_bounds w ha ha'
  let W : ℤ→ℝ := fun ℓ=>L ℓ*(1+(ℓ.natAbs:ℝ))^2
  have hSum : Summable L := by
    apply hW.of_norm_bounded
    intro ℓ
    rw [Real.norm_eq_abs,abs_of_nonneg (hL ℓ)]
    change L ℓ≤L ℓ*(1+(ℓ.natAbs:ℝ))^2
    nlinarith [hL ℓ, mul_nonneg (hL ℓ) (show 0≤(ℓ.natAbs:ℝ) by positivity),
      mul_nonneg (hL ℓ) (sq_nonneg (ℓ.natAbs:ℝ))]
  obtain ⟨C,hC,hphase⟩:=partial_alias_bound
  have hsumW : 0≤∑'ℓ:ℤ,W ℓ := tsum_nonneg fun ℓ=>mul_nonneg (hL ℓ) (sq_nonneg _)
  refine ⟨1+(C/Real.pi)*(∑'ℓ:ℤ,W ℓ),by positivity,?_⟩
  intro N M T hN hM hT hT2 θ
  have hMR : 0<(M:ℝ) := by exact_mod_cast (show 0<M by omega)
  let U : ℤ→Fin (2*M)→ℝ := fun ℓ b=>‖aliasPartial w N T ℓ θ (circleAngle b)‖
  have hU : ∀b:Fin (2*M),Summable (fun ℓ=>U ℓ b) := by
    intro b
    exact aliasPartial_norm_summable w L hL hSum hNorm hN hT hT2 θ (circleAngle b)
  have hUpos : ∀b:Fin M,Summable (fun ℓ=>‖aliasPartial w N T ℓ θ (chebAngle b)‖) :=
    fun b=>aliasPartial_norm_summable w L hL hSum hNorm hN hT hT2 θ (chebAngle b)
  have hfull : ∀ℓ:ℤ,
      (1/(M:ℝ))*∑b:Fin (2*M),U ℓ b≤(C/Real.pi)*W ℓ := by
    intro ℓ
    have hh := hphase hN hM hT hT2 θ ℓ (aliasCoeff w ℓ) (L ℓ)
      (hL ℓ) (hNorm ℓ) (hLip ℓ) (hSec ℓ)
    have hh' : (Real.pi/(M:ℝ))*∑b:Fin (2*M),U ℓ b≤C*W ℓ := by
      simpa [U,aliasPartial,W,mul_assoc] using hh
    apply (mul_le_mul_iff_right₀ Real.pi_pos).mp
    convert hh' using 1 <;> field_simp [Real.pi_ne_zero,hMR.ne'] <;> ring
  have hpos : ∀ℓ:ℤ,
      (1/(M:ℝ))*∑b:Fin M,‖aliasPartial w N T ℓ θ (chebAngle b)‖≤(C/Real.pi)*W ℓ := by
    intro ℓ
    exact (mul_le_mul_of_nonneg_left (positive_pool_le_full
      (fun φ=>‖aliasPartial w N T ℓ θ φ‖) (fun _=>norm_nonneg _)) (by positivity)).trans (hfull ℓ)
  have hsumS : ∀s:Finset (Fin M),Summable (fun ℓ:ℤ=>∑b∈s,‖aliasPartial w N T ℓ θ (chebAngle b)‖) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert b s hb ih =>
      simpa only [Finset.sum_insert hb] using (hUpos b).add ih
  have hseries : Summable (fun ℓ:ℤ=>(1/(M:ℝ))*∑b:Fin M,
        ‖aliasPartial w N T ℓ θ (chebAngle b)‖) := (hsumS Finset.univ).mul_left _
  calc
    _≤(1/(M:ℝ))*∑b:Fin M,∑'ℓ:ℤ,‖aliasPartial w N T ℓ θ (chebAngle b)‖ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum
      intro b _
      rw [localPartial_eq w ha' L hL hSum hNorm hN θ
        ⟨(chebAngle_pos b).le,(chebAngle_lt_pi b).le⟩]
      exact norm_tsum_le_tsum_norm (hUpos b)
    _=∑'ℓ:ℤ,(1/(M:ℝ))*∑b:Fin M,‖aliasPartial w N T ℓ θ (chebAngle b)‖ := by
      rw [tsum_mul_left,Summable.tsum_finsetSum (fun b _=>hUpos b)]
    _≤∑'ℓ:ℤ,(C/Real.pi)*W ℓ := hseries.tsum_le_tsum hpos (hW.mul_left _)
    _=(C/Real.pi)*(∑'ℓ:ℤ,W ℓ) := tsum_mul_left
    _≤_ := by linarith

/-- Uniform expected ideal partial block bound, on finite arbitrary real
pool data. -/
theorem ideal_block_bound {a:ℝ}(w:SmoothBump a)(ha:0<a)(ha':a<1/4) :
    ∃ K:ℝ,0<K ∧ ∀ {N M T:ℕ},2≤N→N≤M→N≤T→T<2*N→
       ∀ (f:Fin M→ℝ)(B:ℝ),0≤B→(∀b,|f b|≤B)→∀ θ:ℝ,
       |(∑n∈Finset.Icc N T,idealEval w (bumpQ w n M) f θ)/(N:ℝ)|≤K*B := by
  obtain ⟨K,hK,hbound⟩:=local_kernel_block_bound w ha ha'
  refine ⟨K,hK,?_⟩
  intro N M T hN hM hT hT2 f B hB hf θ
  have hM0:0<M := by omega
  have hN0:0<N := by omega
  have hMR : 0<(M:ℝ) := by exact_mod_cast hM0
  have hNR : 0<(N:ℝ) := by exact_mod_cast hN0
  have he : (∑n∈Finset.Icc N T,idealEval w (bumpQ w n M) f θ)/(N:ℝ) =
       (1/(2*(M:ℝ)))*∑b:Fin M,f b*
       (((1/(N:ℂ))*∑n∈Finset.Icc N T,localKernel w n θ (chebAngle b)).re+
        ((1/(N:ℂ))*∑n∈Finset.Icc N T,localKernel w n (-θ) (chebAngle b)).re) := by
    have hj : ∀ n∈Finset.Icc N T,0<n := by
      intro n hn
      have := (Finset.mem_Icc.mp hn).1
      omega
    let F : ℕ→Fin M→ℝ := fun n b=>f b*
      ((localKernel w n θ (chebAngle b)).re+(localKernel w n (-θ) (chebAngle b)).re)
    have hleft :
        (∑n∈Finset.Icc N T,idealEval w (bumpQ w n M) f θ)/(N:ℝ) =
        ((1/(2*(M:ℝ)))/(N:ℝ))*∑b:Fin M,∑n∈Finset.Icc N T,F n b := by
      have hh : ∀ n∈Finset.Icc N T,
          idealEval w (bumpQ w n M) f θ =
            (1/(2*(M:ℝ)))*∑b:Fin M,F n b := by
        intro n hn
        rw [idealEval_localKernel w (hj n hn) hM0]
        simp [F,Complex.add_re]
      rw [Finset.sum_congr rfl hh,←Finset.mul_sum,Finset.sum_comm]
      ring
    have hre (η φ:ℝ) :
        ((1/(N:ℂ))*∑n∈Finset.Icc N T,localKernel w n η φ).re =
          (1/(N:ℝ))*∑n∈Finset.Icc N T,(localKernel w n η φ).re := by
      let r : ℝ := 1/(N:ℝ)
      have hcast : (1/(N:ℂ))=(r:ℂ) := by simp [r]
      rw [hcast,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.re_sum]
    rw [hleft]
    simp_rw [hre,←mul_add,←Finset.sum_add_distrib]
    rw [Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    unfold F
    rw [←Finset.mul_sum]
    ring
  rw [he,abs_mul,abs_of_nonneg (by positivity:0≤1/(2*(M:ℝ)))]
  have hg : |∑b:Fin M,f b*
       (((1/(N:ℂ))*∑n∈Finset.Icc N T,localKernel w n θ (chebAngle b)).re+
        ((1/(N:ℂ))*∑n∈Finset.Icc N T,localKernel w n (-θ) (chebAngle b)).re)|
      ≤ B*(∑b:Fin M,‖(1/(N:ℂ))*∑n∈Finset.Icc N T,localKernel w n θ (chebAngle b)‖+
       ∑b:Fin M,‖(1/(N:ℂ))*∑n∈Finset.Icc N T,localKernel w n (-θ) (chebAngle b)‖) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [←Finset.sum_add_distrib,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro b _
    rw [abs_mul]
    apply mul_le_mul (hf b) _ (abs_nonneg _) hB
    exact (abs_add_le _ _).trans (add_le_add (Complex.abs_re_le_norm _) (Complex.abs_re_le_norm _))
  have hp := hbound hN hM hT hT2 θ
  have hm := hbound hN hM hT hT2 (-θ)
  have hp' : ∑b:Fin M,‖(1/(N:ℂ))*∑n∈Finset.Icc N T,localKernel w n θ (chebAngle b)‖≤K*(M:ℝ) := by
    apply (div_le_iff₀ hMR).mp
    simpa [div_eq_inv_mul] using hp
  have hm' : ∑b:Fin M,‖(1/(N:ℂ))*∑n∈Finset.Icc N T,localKernel w n (-θ) (chebAngle b)‖≤K*(M:ℝ) := by
    apply (div_le_iff₀ hMR).mp
    simpa [div_eq_inv_mul] using hm
  refine (mul_le_mul_of_nonneg_left hg (by positivity)).trans ?_
  have hsum := mul_le_mul_of_nonneg_left (add_le_add hp' hm') hB
  calc
    _≤(1/(2*(M:ℝ)))*(B*(K*(M:ℝ)+K*(M:ℝ))) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _=_ := by field_simp [hMR.ne'] <;> ring

#print axioms local_kernel_block_bound
#print axioms ideal_block_bound
end Erdos1991Cesaro.Uniform
