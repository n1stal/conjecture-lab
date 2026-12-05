module
public import UniCesaroBumpPoisson

@[expose] public section
noncomputable section
set_option maxHeartbeats 650000
namespace Erdos1991Cesaro.Uniform
open Set Filter MeasureTheory Function Finset
open scoped BigOperators Classical Topology ContDiff FourierTransform SchwartzMap

/-- Exact finite-pool reduction of the translated integer lattice in one actual row cell. -/
theorem bump_finite_pool {a : ℝ} (w : SmoothBump a) (ha' : a<1/4)
    {n M : ℕ} (hn : 0<n) (hM : 0<M) (j : Fin n) (v : ℝ) :
    let h := (n:ℝ)/M
    let s := 1/2-((j.val:ℝ)+1/2)/h
    (∑' b : ℤ, (h:ℂ)*(w.w (h*(s+(b:ℝ))):ℂ)*
      Complex.exp (↑(Real.pi*v*(h*(s+(b:ℝ))))*Complex.I)) =
      ∑ b : Fin M, (h:ℂ)*(w.w ((n:ℝ)*(chebAngle b-chebAngle j)/Real.pi):ℂ)*
        Complex.exp (↑(Real.pi*v*((n:ℝ)*(chebAngle b-chebAngle j)/Real.pi))*Complex.I) := by
  dsimp only
  let h : ℝ := (n:ℝ)/M
  let s : ℝ := 1/2-((j.val:ℝ)+1/2)/h
  have hnR : 0<(n:ℝ) := by exact_mod_cast hn
  have hMR : 0<(M:ℝ) := by exact_mod_cast hM
  have hh : 0<h := div_pos hnR hMR
  have hhn : h*(M:ℝ)=(n:ℝ) := div_mul_cancel₀ _ hMR.ne'
  let g : ℤ → ℂ := fun b => (h:ℂ)*(w.w (h*(s+(b:ℝ))):ℂ)*
    Complex.exp (↑(Real.pi*v*(h*(s+(b:ℝ))))*Complex.I)
  let emb : Fin M ↪ ℤ := ⟨fun b => (b.val:ℤ), by
    intro i k hik
    apply Fin.ext
    change (i.val:ℤ)=(k.val:ℤ) at hik
    exact_mod_cast hik⟩
  have hs (b : ℤ) : h*(s+(b:ℝ)) = h*((b:ℝ)+1/2)-((j.val:ℝ)+1/2) := by
    dsimp [s]
    field_simp [hh.ne'] <;> ring
  have hzero (b : ℤ) (hb : b ∉ (Finset.univ : Finset (Fin M)).map emb) : g b=0 := by
    have hnot : ¬ (0≤b ∧ b<(M:ℤ)) := by
      intro hb'
      have hn' : b.toNat < M := by
        have he : (b.toNat:ℤ)=b := Int.toNat_of_nonneg hb'.1
        omega
      let i : Fin M := ⟨b.toNat,hn'⟩
      apply hb
      apply Finset.mem_map.2
      exact ⟨i,Finset.mem_univ i,Int.toNat_of_nonneg hb'.1⟩
    have ht : a≤|h*(s+(b:ℝ))| := by
      rw [hs]
      by_cases hneg : b<0
      · have hb1 : (b:ℝ)≤ -1 := by exact_mod_cast (show b≤ -1 by omega)
        have hj0 : 0≤(j.val:ℝ) := by positivity
        have hle : h*((b:ℝ)+1/2)-((j.val:ℝ)+1/2) ≤ -(1/2:ℝ) := by
          nlinarith [mul_nonpos_of_nonneg_of_nonpos hh.le
            (show (b:ℝ)+1/2≤0 by linarith)]
        rw [abs_of_nonpos (by linarith)]
        linarith
      · have hge : (M:ℤ)≤b := by
          by_contra hnge
          exact hnot ⟨le_of_not_gt hneg,lt_of_not_ge hnge⟩
        have hgeR : (M:ℝ)≤(b:ℝ) := by exact_mod_cast hge
        have hj : (j.val:ℝ)+1 ≤ (n:ℝ) := by exact_mod_cast j.isLt
        have hle : (1/2:ℝ) ≤ h*((b:ℝ)+1/2)-((j.val:ℝ)+1/2) := by
          nlinarith [mul_le_mul_of_nonneg_left hgeR hh.le]
        rw [abs_of_nonneg (by linarith)]
        linarith
    simp [g,w.outside _ ht]
  change (∑' b : ℤ,g b) = _
  rw [tsum_eq_sum hzero,Finset.sum_map]
  apply Finset.sum_congr rfl
  intro b _
  have he : h*(s+(emb b:ℝ)) =
      (n:ℝ)*(chebAngle b-chebAngle j)/Real.pi := by
    rw [hs]
    change h*((b.val:ℝ)+1/2)-((j.val:ℝ)+1/2) = _
    unfold chebAngle h
    field_simp [hnR.ne',hMR.ne',Real.pi_ne_zero] <;> ring
  simp only [g,he,h,Complex.ofReal_div,Complex.ofReal_natCast]

/-- Literal finite-grid quadrature estimate used for the averaged Chebyshev matrix. -/
theorem bump_quadrature {a : ℝ} (w : SmoothBump a) (ha' : a<1/4) :
    ∃ C : ℝ, 0<C ∧ ∀ n M : ℕ, 2≤n → 2*n≤M →
      ∀ j k : Fin n,
      |(∑ b : Fin M, ((n:ℝ)/M)*w.w ((n:ℝ)*(chebAngle b-chebAngle j)/Real.pi)*
        Real.cos ((k.val:ℝ)*chebAngle b)) -
        Real.cos ((k.val:ℝ)*chebAngle j)*(bumpHat w ((k.val:ℝ)/n)).re| ≤
      C*((n:ℝ)/M)^32 := by
  obtain ⟨C,hC,herr⟩ := bumpPoisson_error w
  refine ⟨C,hC,?_⟩
  intro n M hn hM j k
  have hn' : 0<n := by omega
  have hM' : 0<M := by omega
  have hnR : 0<(n:ℝ) := by exact_mod_cast hn'
  have hMR : 0<(M:ℝ) := by exact_mod_cast hM'
  let h : ℝ := (n:ℝ)/M
  let v : ℝ := (k.val:ℝ)/n
  let s : ℝ := 1/2-((j.val:ℝ)+1/2)/h
  let t : Fin M → ℝ := fun b => (n:ℝ)*(chebAngle b-chebAngle j)/Real.pi
  let A : ℂ := ∑ b : Fin M, (h:ℂ)*(w.w (t b):ℂ)*
    Complex.exp (↑(Real.pi*v*t b)*Complex.I)
  have hh : 0<h := div_pos hnR hMR
  have hh1 : h≤1 := by
    dsimp [h]
    apply (div_le_one hMR).2
    exact_mod_cast (show n≤M by omega)
  have hv : |v|≤1 := by
    dsimp [v]
    rw [abs_of_nonneg (by positivity)]
    apply (div_le_one hnR).2
    exact_mod_cast k.isLt.le
  have hA : ‖A-bumpHat w v‖ ≤ C*h^32 := by
    have H := herr h v s hh hh1 hv
    have hF := bump_finite_pool w ha' hn' hM' j v
    dsimp only at hF
    change (∑' b : ℤ, (h:ℂ)*(w.w (h*(s+(b:ℝ))):ℂ)*
       Complex.exp (↑(Real.pi*v*(h*(s+(b:ℝ))))*Complex.I)) = A at hF
    rwa [hF] at H
  let E := Complex.exp (↑((k.val:ℝ)*chebAngle j)*Complex.I)
  have hE : ‖E*(A-bumpHat w v)‖ ≤ C*h^32 := by
    rw [norm_mul,show ‖E‖=1 from Complex.norm_exp_ofReal_mul_I _,one_mul]
    exact hA
  have hleft : (E*A).re =
      ∑ b : Fin M, h*w.w (t b)*Real.cos ((k.val:ℝ)*chebAngle b) := by
    rw [show E*A = ∑ b : Fin M, E*((h:ℂ)*(w.w (t b):ℂ)*
      Complex.exp (↑(Real.pi*v*t b)*Complex.I)) by exact Finset.mul_sum _ _ _]
    change Complex.reCLM (∑ b : Fin M, E*((h:ℂ)*(w.w (t b):ℂ)*
      Complex.exp (↑(Real.pi*v*t b)*Complex.I))) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro b _
    have harg : (k.val:ℝ)*chebAngle j+Real.pi*v*t b =
        (k.val:ℝ)*chebAngle b := by
      dsimp [v,t]
      field_simp [hnR.ne',Real.pi_ne_zero] <;> ring
    have hprod : E*((h:ℂ)*(w.w (t b):ℂ)*
        Complex.exp (↑(Real.pi*v*t b)*Complex.I)) =
        (h:ℂ)*(w.w (t b):ℂ)*Complex.exp (↑((k.val:ℝ)*chebAngle b)*Complex.I) := by
      dsimp [E]
      calc
        _ = (h:ℂ)*(w.w (t b):ℂ)*
            (Complex.exp (↑((k.val:ℝ)*chebAngle j)*Complex.I)*
              Complex.exp (↑(Real.pi*v*t b)*Complex.I)) := by ring
        _ = _ := by
          rw [← Complex.exp_add]
          congr 2
          rw [← add_mul,← Complex.ofReal_add,harg]
    change (E*((h:ℂ)*(w.w (t b):ℂ)*
      Complex.exp (↑(Real.pi*v*t b)*Complex.I))).re = _
    rw [hprod]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
      Complex.mul_im,mul_zero,add_zero,Complex.exp_ofReal_mul_I_re]
  have hright : (E*bumpHat w v).re =
      Real.cos ((k.val:ℝ)*chebAngle j)*(bumpHat w v).re := by
    simp only [E,Complex.mul_re,bumpHat_im_zero,mul_zero,sub_zero,
      Complex.exp_ofReal_mul_I_re]
  have H := (Complex.abs_re_le_norm (E*(A-bumpHat w v))).trans hE
  rw [mul_sub,Complex.sub_re,hleft,hright] at H
  exact H

#print axioms bump_quadrature
end Erdos1991Cesaro.Uniform
