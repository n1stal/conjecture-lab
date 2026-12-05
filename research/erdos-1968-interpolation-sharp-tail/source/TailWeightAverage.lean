module
public import TailPSD
public import TailWeightLocal
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section
noncomputable section
namespace Erdos1968Tail
open Set Filter MeasureTheory Finset
open scoped Classical BigOperators ENNReal Topology

theorem scaleK_height_pos {Δ:ℝ}(hΔ:0<Δ){j k:ℕ}(hk:k<j){h:ℝ}
    (hhη:h<scaleEta Δ j) : 0<scaleEta Δ (k+1)-h :=
  sub_pos.mpr (hhη.trans_le (scaleEta_antitone hΔ.le (by omega)))

theorem scaleK_facts {Δ:ℝ}(hΔ:0<Δ){j:ℕ}(hj:0<j){h:ℝ}
    (hhη:h<scaleEta Δ j) : TailKernelFacts (scaleKernel Δ j h) := by
  have hp (k:ℕ)(hk:k∈range j):0<scaleEta Δ (k+1)-h :=
    scaleK_height_pos hΔ (mem_range.mp hk) hhη
  have hjr : (0:ℝ)<j:=by exact_mod_cast hj
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · unfold scaleKernel
    exact continuous_const.mul (continuous_finsetSum _ fun k hk=>pk_continuous (hp k hk))
  · intro x
    unfold scaleKernel
    exact mul_nonneg (inv_nonneg.mpr hjr.le) (sum_nonneg fun k hk=>pk_nonneg (hp k hk) x)
  · intro x
    unfold scaleKernel
    simp_rw [pk_even]
  · refine ⟨(j:ℝ)⁻¹*∑ k∈range j,1/(Real.pi*(scaleEta Δ (k+1)-h)),?_⟩
    intro x
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun k hk=>pk_le (hp k hk) x) (inv_nonneg.mpr hjr.le)
  · exact (integrable_finsetSum (range j) fun k hk=>poisson_integrable (hp k hk)).const_mul (j:ℝ)⁻¹
  · unfold scaleKernel
    rw [integral_const_mul,integral_finsetSum _ fun k hk=>poisson_integrable (hp k hk)]
    have hs : (∑ k∈range j,∫ x:ℝ,poissonKernel (scaleEta Δ (k+1)-h) x) = ∑ k∈range j,(1:ℝ) :=
      Finset.sum_congr rfl fun k hk=>poisson_mass (hp k hk)
    rw [hs]
    simp [hjr.ne']

theorem scaleK_pos {Δ:ℝ}(hΔ:0<Δ){j:ℕ}(hj:0<j){h:ℝ}
    (hhη:h<scaleEta Δ j)(x:ℝ) : 0<scaleKernel Δ j h x := by
  unfold scaleKernel
  apply mul_pos (inv_pos.mpr (by exact_mod_cast hj))
  exact sum_pos (fun k hk=>pk_pos (scaleK_height_pos hΔ (mem_range.mp hk) hhη) x)
    ⟨0,mem_range.mpr hj⟩

theorem scaleK_conv_sum {Δ:ℝ}(hΔ:0<Δ){j:ℕ}(hj:0<j){h:ℝ}(hhη:h<scaleEta Δ j)
    {f:ℝ→ℝ}(hf:Integrable f)(x:ℝ) :
    conv (scaleKernel Δ j h) f x =
      (j:ℝ)⁻¹*∑ k∈range j,conv (poissonKernel (scaleEta Δ (k+1)-h)) f x := by
  unfold conv scaleKernel
  simp_rw [mul_assoc,Finset.sum_mul]
  rw [integral_const_mul,integral_finsetSum _]
  intro k hk
  exact conv_integrand (poisson_facts (scaleK_height_pos hΔ (mem_range.mp hk) hhη)) hf x

theorem scaleK_PSD {Δ:ℝ}(hΔ:0<Δ){j:ℕ}(hj:0<j){h:ℝ}(hhη:h<scaleEta Δ j)
    (f:ℝ→ℝ)(hf:Integrable f) : 0≤ innerConv (scaleKernel Δ j h) f f := by
  unfold innerConv
  simp_rw [scaleK_conv_sum hΔ hj hhη hf, mul_assoc,Finset.sum_mul]
  rw [integral_const_mul,integral_finsetSum _]
  · exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg j))
      (sum_nonneg fun k hk=>poisson_PSD (scaleK_height_pos hΔ (mem_range.mp hk) hhη) hf)
  · intro k hk
    exact innerConv_integrable (poisson_facts (scaleK_height_pos hΔ (mem_range.mp hk) hhη)) hf hf

theorem rowGamma_eq_poisson {n:ℕ}(R:Row n){b:ℝ}(hb:0<b)(x:ℝ) :
    rowGamma R b x=∑ i, (Real.pi*rowWeight R i)*poissonKernel b (x-node R i) := by
  unfold rowGamma
  apply Finset.sum_congr rfl
  intro i _
  unfold poissonKernel
  field_simp [Real.pi_ne_zero,show b^2+(x-node R i)^2≠0 by positivity] <;> ring

theorem rowGamma_integrable {n:ℕ}(R:Row n){b:ℝ}(hb:0<b) :
    Integrable (rowGamma R b) := by
  have he : rowGamma R b=fun x=>∑ i,(Real.pi*rowWeight R i)*poissonKernel b (x-node R i) :=
    funext (rowGamma_eq_poisson R hb)
  rw [he]
  apply integrable_finsetSum
  intro i _
  have hi := poisson_shift_integrable hb (node R i)
  have he' : (fun y=>poissonKernel b (y-node R i))=(fun y=>poissonKernel b (node R i-y)) := by
    funext y; rw [←pk_even b (node R i-y),neg_sub]
  have hi' : Integrable (fun y=>poissonKernel b (y-node R i)) := by rw [he']; exact hi
  exact hi'.const_mul _

theorem poisson_conv_gamma {n:ℕ}(R:Row n){a b:ℝ}(ha:0<a)(hb:0<b)(x:ℝ) :
    conv (poissonKernel a) (rowGamma R b) x=rowGamma R (a+b) x := by
  unfold conv
  simp_rw [rowGamma_eq_poisson R hb,rowGamma_eq_poisson R (add_pos ha hb),Finset.mul_sum]
  rw [integral_finsetSum _]
  · apply Finset.sum_congr rfl
    intro i _
    simp_rw [show ∀y,poissonKernel a (x-y)*(Real.pi*rowWeight R i*poissonKernel b (y-node R i))=
      (Real.pi*rowWeight R i)*(poissonKernel a (x-y)*poissonKernel b (y-node R i)) from fun _=>by ring,
      integral_const_mul]
    change (Real.pi*rowWeight R i)*conv (poissonKernel a) (fun y=>poissonKernel b (y-node R i)) x = _
    rw [poisson_semigroup_translate a b x (node R i) ha hb]
  · intro i _
    apply conv_integrand (poisson_facts ha)
    have hh := poisson_shift_integrable hb (node R i)
    have he : (fun y=>poissonKernel b (y-node R i))=(fun y=>poissonKernel b (node R i-y)) := by
      funext y; rw [←pk_even b (node R i-y),neg_sub]
    have hh' : Integrable (fun y=>poissonKernel b (y-node R i)) := by rw [he]; exact hh
    exact hh'.const_mul _

private theorem scaleK_gamma_general {n:ℕ}(R:Row n){Δ:ℝ}(hΔ:0<Δ){j:ℕ}(hj:0<j){h b:ℝ}
    (hhη:h<scaleEta Δ j)(hb:0<b)(x:ℝ) :
    conv (scaleKernel Δ j h) (rowGamma R b) x=
    (j:ℝ)⁻¹*∑ k∈range j,rowGamma R (scaleEta Δ (k+1)-h+b) x := by
  rw [scaleK_conv_sum hΔ hj hhη (rowGamma_integrable R hb)]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  exact poisson_conv_gamma R (scaleK_height_pos hΔ (mem_range.mp hk) hhη) hb x

theorem scaleK_gamma_eq {n:ℕ}(R:Row n)(hn:0<n){Δ:ℝ}(hΔ:0<Δ){j:ℕ}(hj:0<j){h:ℝ}
    (hh:0<h)(hhη:h<scaleEta Δ j/2)(x:ℝ) :
    conv (scaleKernel Δ j h) (rowGamma R h) x=scaleR Δ/scaleL Δ j*scaleJ R Δ j x := by
  have hhη' : h<scaleEta Δ j:=by linarith [scaleEta_pos Δ j]
  rw [scaleK_gamma_general R hΔ hj hhη' hh]
  simp_rw [sub_add_cancel]
  unfold scaleJ scaleL
  have hjr : (j:ℝ)≠0:=by exact_mod_cast hj.ne'
  field_simp [hjr,hΔ.ne',show scaleR Δ≠0 from (Real.exp_pos _).ne'] <;> ring

theorem scaleK_gamma_offset_zero {n:ℕ}(R:Row n){Δ:ℝ}(hΔ:0<Δ){j:ℕ}(hj:0<j)(x:ℝ) :
    conv (scaleKernel Δ j 0) (rowGamma R (scaleEta Δ j)) x=
      (j:ℝ)⁻¹*∑ k∈range j,rowGamma R (scaleEta Δ (k+1)+scaleEta Δ j) x := by
  rw [scaleK_gamma_general R hΔ hj (scaleEta_pos _ _) (scaleEta_pos _ _)]
  simp only [sub_zero]

theorem rowGamma_larger_le {n:ℕ}(R:Row n){a b:ℝ}(ha:0<a)(hab:a≤b)(hb2:b≤2*a)(x:ℝ) :
    rowGamma R b x≤2*rowGamma R a x := by
  have hb:=ha.trans_le hab
  unfold rowGamma
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hden : a^2+(x-node R i)^2 ≤ b^2+(x-node R i)^2 :=by nlinarith
  calc
    _ ≤ rowWeight R i*b/(a^2+(x-node R i)^2) :=
      div_le_div_of_nonneg_left (mul_nonneg (rowWeight_pos R i).le hb.le) (by positivity) hden
    _ ≤ 2*(rowWeight R i*a/(a^2+(x-node R i)^2)) := by
      rw [←mul_div_assoc]
      apply div_le_div_of_nonneg_right _ (by positivity)
      have h:=mul_le_mul_of_nonneg_left hb2 (rowWeight_pos R i).le
      linarith only [h]

theorem scaleK_gamma_offset_zero_le {n:ℕ}(R:Row n){Δ:ℝ}(hΔ:0<Δ){j:ℕ}(hj:0<j)(x:ℝ) :
    conv (scaleKernel Δ j 0) (rowGamma R (scaleEta Δ j)) x≤
      (2*scaleR Δ/scaleL Δ j)*scaleJ R Δ j x := by
  rw [scaleK_gamma_offset_zero R hΔ hj]
  have hh : (j:ℝ)≠0:=by exact_mod_cast hj.ne'
  calc
    _ ≤ (j:ℝ)⁻¹*∑ k∈range j,2*rowGamma R (scaleEta Δ (k+1)) x := by
      apply mul_le_mul_of_nonneg_left (sum_le_sum ?_) (inv_nonneg.mpr (Nat.cast_nonneg j))
      intro k hk
      have he := scaleEta_antitone hΔ.le (Nat.succ_le_of_lt (mem_range.mp hk))
      exact rowGamma_larger_le R (scaleEta_pos _ _) (by linarith [scaleEta_pos Δ j]) (by linarith) x
    _ = _ := by
      rw [←Finset.mul_sum]
      unfold scaleJ scaleL
      field_simp [hh,hΔ.ne',show scaleR Δ≠0 from (Real.exp_pos _).ne'] <;> ring

theorem scaleK_conv_gamma_pos {n:ℕ}(R:Row n)(hn:0<n){Δ:ℝ}(hΔ:0<Δ){j:ℕ}(hj:0<j)
    {h b:ℝ}(hhη:h<scaleEta Δ j)(hb:0<b)(x:ℝ) :
    0<conv (scaleKernel Δ j h) (rowGamma R b) x := by
  rw [scaleK_gamma_general R hΔ hj hhη hb]
  apply mul_pos (inv_pos.mpr (by exact_mod_cast hj))
  exact sum_pos (fun k hk=>rowGamma_pos R hn (add_pos (scaleK_height_pos hΔ (mem_range.mp hk) hhη) hb) x)
    ⟨0,mem_range.mpr hj⟩

theorem continuous_scaleK_conv_gamma {n:ℕ}(R:Row n){Δ:ℝ}(hΔ:0<Δ){j:ℕ}(hj:0<j)
    {h b:ℝ}(hhη:h<scaleEta Δ j)(hb:0<b) :
    Continuous (conv (scaleKernel Δ j h) (rowGamma R b)) := by
  have he : conv (scaleKernel Δ j h) (rowGamma R b)=
      fun x=>(j:ℝ)⁻¹*∑ k∈range j,rowGamma R (scaleEta Δ (k+1)-h+b) x :=
    funext (scaleK_gamma_general R hΔ hj hhη hb)
  rw [he]
  exact continuous_const.mul (continuous_finsetSum _ fun k hk=>
    continuous_rowGamma R (add_pos (scaleK_height_pos hΔ (mem_range.mp hk) hhη) hb))

end Erdos1968Tail
