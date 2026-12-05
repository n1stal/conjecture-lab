module
public import RootSumRegularizers
public import RootSumPairIndex
public import Mathlib.Analysis.Complex.Basic

@[expose] public section
noncomputable section
namespace Erdos1976RootSum
open Real Finset
open scoped BigOperators

/-- Exact matched-product identity, followed by the triangle inequality. -/
theorem matched_norm_le (a b c d : ℂ) :
    ‖c-b‖*‖d-a‖≤‖a-b‖*‖c-d‖+‖c-a‖*‖d-b‖ := by
  have he : (c-b)*(d-a)=(a-b)*(d-c)+(c-a)*(d-b) := by ring
  have h := norm_add_le ((a-b)*(d-c)) ((c-a)*(d-b))
  rw [← he,norm_mul,norm_mul,norm_mul,norm_sub_rev d c] at h
  exact h

/-- Two-dimensional Cauchy, in purely quadratic form. -/
theorem pair_square_bound {X Y A U V : ℝ}
    (hX : 0≤X) (hY : 0≤Y) (hA : 0≤A) (hU : 0≤U) (hV : 0≤V)
    (hAV : A^2≤U*V) :
    (X*Y+A)^2≤(X^2+U)*(Y^2+V) := by
  have hUS := Real.sq_sqrt hU
  have hVS := Real.sq_sqrt hV
  have hB : A≤√U*√V := by
    apply (sq_le_sq₀ hA (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _))).mp
    rw [mul_pow,hUS,hVS]
    exact hAV
  have h1 := sq_nonneg (X*√V-Y*√U)
  have h2 : 2*X*Y*A≤2*X*Y*(√U*√V) :=
    mul_le_mul_of_nonneg_left hB (by positivity)
  have he : (X*√V-Y*√U)^2=X^2*V+Y^2*U-2*X*Y*(√U*√V) := by
    calc
      _ = X^2*(√V)^2+Y^2*(√U)^2-2*X*Y*(√U*√V) := by ring
      _ = _ := by rw [hUS,hVS]
  rw [he] at h1
  nlinarith

/-- Real roots are not assumed.  The only geometric data here are the
actual norm displacements of the complex tuples a,b. -/
theorem pairwise_regularized {n : ℕ} (a b : Fin n→ℂ) (β : Fin n→ℝ) (m : ℝ)
    (hm : 0<m) (hβ : ∀i,0<β i)
    (hdis : ∀i,‖b i-a i‖=distanceFactor (β i)) :
    ∀ i j, (‖b i-a j‖*‖b j-a i‖)^2≤
      (‖a i-a j‖^2+regU (β i) (β j))*
      (‖b i-b j‖^2+regV (β i) (β j) (m*adaptive (β i/m)) (m*adaptive (β j/m))) := by
  intro i j
  have h := matched_norm_le (a i) (a j) (b i) (b j)
  rw [hdis i,hdis j] at h
  have h2 := pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) h 2
  apply h2.trans
  exact pair_square_bound (norm_nonneg _) (norm_nonneg _)
    (mul_nonneg (distanceFactor_pos (hβ i)).le (distanceFactor_pos (hβ j)).le)
      (regU_pos (hβ i) (hβ j)).le (regV_pos hm (hβ i) (hβ j)).le
      (regularizers_product hm (hβ i) (hβ j))

/-- Separating all actual level products into diagonals and unordered
off-diagonal pairs. -/
theorem matched_level_bound {n : ℕ} (a b : Fin n→ℂ) (β : Fin n→ℝ) (m t : ℝ)
    (hm : 0<m) (hβ : ∀i,0<β i)
    (hdis : ∀i,‖b i-a i‖=distanceFactor (β i))
    (hlevel : ∀i,(∏ j,‖b i-a j‖)=t) :
    t^(2*n)≤(∏ i,(distanceFactor (β i))^2)*
      pairProd (fun i j=>‖a i-a j‖^2+regU (β i) (β j))*
      pairProd (fun i j=>‖b i-b j‖^2+
        regV (β i) (β j) (m*adaptive (β i/m)) (m*adaptive (β j/m))) := by
  have hrow : (∏ i,∏ j,‖b i-a j‖^2)=t^(2*n) := by
    simp_rw [Finset.prod_pow,hlevel]
    rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,←pow_mul,Nat.mul_comm n 2]
  have hsplit := prod_all_split (fun i j=>‖b i-a j‖^2)
  have hdiag : (∏ i,‖b i-a i‖^2)=∏ i,(distanceFactor (β i))^2 := by simp [hdis]
  have hp := pairProd_mono
    (fun i j=>‖b i-a j‖^2*‖b j-a i‖^2)
    (fun i j=>(‖a i-a j‖^2+regU (β i) (β j))*
      (‖b i-b j‖^2+regV (β i) (β j) (m*adaptive (β i/m)) (m*adaptive (β j/m))))
    (fun i j _=>by positivity)
    (fun i j _=>by
      rw [←mul_pow]
      exact pairwise_regularized a b β m hm hβ hdis i j)
  rw [pairProd_mul (fun i j=>‖a i-a j‖^2+regU (β i) (β j))
    (fun i j=>‖b i-b j‖^2+regV (β i) (β j) (m*adaptive (β i/m)) (m*adaptive (β j/m)))] at hp
  rw [hrow,hdiag] at hsplit
  rw [hsplit,mul_assoc]
  exact mul_le_mul_of_nonneg_left hp (Finset.prod_nonneg fun _ _=>sq_nonneg _)

/-- Complex radii separate into angular separation and radial variance. -/
theorem scaled_norm_sq (r s : ℝ) (u v : ℂ) (hu : ‖u‖=1) (hv : ‖v‖=1) :
    ‖(r:ℂ)*u-(s:ℂ)*v‖^2=(r-s)^2+r*s*‖u-v‖^2 := by
  have hu' : u.re*u.re+u.im*u.im=1 := by
    rw [←Complex.normSq_apply,Complex.normSq_eq_norm_sq,hu]
    norm_num
  have hv' : v.re*v.re+v.im*v.im=1 := by
    rw [←Complex.normSq_apply,Complex.normSq_eq_norm_sq,hv]
    norm_num
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    add_zero]
  nlinarith [congrArg (fun x:ℝ=>r^2*x) hu',
    congrArg (fun x:ℝ=>s^2*x) hv',
    congrArg (fun x:ℝ=>r*s*x) hu',
    congrArg (fun x:ℝ=>r*s*x) hv']

theorem scaled_regularizer (a b c d : ℝ) (u v : ℂ) (hu : ‖u‖=1) (hv : ‖v‖=1) :
    ‖(radial a:ℂ)*u-(radial b:ℂ)*v‖^2+regV a b c d =
    radial a*radial b*(‖u-v‖^2+regU c d) := by
  rw [scaled_norm_sq _ _ _ _ hu hv]
  unfold regV regU
  ring

end Erdos1976RootSum
