module
public import UniCesaroBumpPoisson
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Inv

@[expose] public section
noncomputable section
set_option maxHeartbeats 850000
namespace Erdos1991Cesaro.Uniform
open Set Filter MeasureTheory Function
open scoped BigOperators Classical Topology ContDiff FourierTransform SchwartzMap

/-- Actual alias coefficient of the smooth bump. -/
def aliasCoeff {a : ℝ} (w : SmoothBump a) (ℓ : ℤ) (u : ℝ) : ℂ :=
  (-1:ℂ)^ℓ * bumpHat w (u+2*(ℓ:ℝ))/bumpHat w u

@[simp] theorem aliasCoeff_zero {a : ℝ} (w : SmoothBump a) (ha : 0<a)
    (ha' : a<1/4) {u : ℝ} (hu : |u|≤1) : aliasCoeff w 0 u=1 := by
  simp [aliasCoeff, bumpHat_nonzero w ha ha' hu]

/-- The real transform and its derivatives are native real Schwartz maps. -/
def realHat {a : ℝ} (w : SmoothBump a) : 𝓢(ℝ,ℝ) :=
  (bumpHatSchwartz w).postcompCLM Complex.reCLM

@[simp] theorem realHat_apply {a : ℝ} (w : SmoothBump a) (u : ℝ) :
    realHat w u=(bumpHat w u).re := by
  simp [realHat]

def hatDeriv {a : ℝ} (w : SmoothBump a) : ℕ → 𝓢(ℝ,ℝ)
  | 0 => realHat w
  | j+1 => SchwartzMap.derivCLM ℝ ℝ (hatDeriv w j)

@[simp] theorem hatDeriv_zero {a : ℝ} (w : SmoothBump a) : hatDeriv w 0=realHat w := rfl

theorem hatDeriv_hasDerivAt {a : ℝ} (w : SmoothBump a) (j : ℕ) (u : ℝ) :
    HasDerivAt (hatDeriv w j) (hatDeriv w (j+1) u) u := by
  simpa [hatDeriv,SchwartzMap.derivCLM_apply] using (hatDeriv w j).hasDerivAt u

private theorem realSchwartz_weight_decay (f : 𝓢(ℝ,ℝ)) (p : ℕ) :
    ∃ C : ℝ,0<C ∧ ∀u,(1+|u|)^p*|f u|≤C := by
  obtain ⟨C,hC,hCd⟩ := f.decay p 0
  obtain ⟨B,hB,hBd⟩ := f.decay 0 0
  simp only [Real.norm_eq_abs,norm_iteratedFDeriv_zero,pow_zero,one_mul] at hCd hBd
  refine ⟨2^p*(C+B),by positivity,?_⟩
  intro u
  by_cases hu : |u|≤1
  · calc
      _≤(2:ℝ)^p*|f u| := by gcongr; linarith
      _≤2^p*(C+B) := by gcongr; exact (hBd u).trans (by linarith)
  · calc
      _≤(2*|u|)^p*|f u| := by gcongr; linarith [lt_of_not_ge hu]
      _=2^p*(|u|^p*|f u|) := by rw [mul_pow]; ring
      _≤2^p*(C+B) := by gcongr; exact (hCd u).trans (by linarith)

/-- Common exponent-six weighted bounds for the transform, first and second derivatives. -/
theorem hatDeriv_decay2 {a : ℝ} (w : SmoothBump a) :
    ∃ B : ℝ, 1≤B ∧ ∀ j≤2,∀ u,(1+|u|)^6*|hatDeriv w j u|≤B := by
  obtain ⟨B0,h0,hB0⟩ := realSchwartz_weight_decay (hatDeriv w 0) 6
  obtain ⟨B1,h1,hB1⟩ := realSchwartz_weight_decay (hatDeriv w 1) 6
  obtain ⟨B2,h2,hB2⟩ := realSchwartz_weight_decay (hatDeriv w 2) 6
  refine ⟨B0+B1+B2+1,by linarith,?_⟩
  intro j hj u
  have H : j=0 ∨ j=1 ∨ j=2 := by omega
  rcases H with hj0|hj1|hj2 <;> subst j
  · exact (hB0 u).trans (by linarith)
  · exact (hB1 u).trans (by linarith)
  · exact (hB2 u).trans (by linarith)

/-- The real quotient underlying the complex alias coefficient. -/
def aliasRatio {a : ℝ} (w : SmoothBump a) (ℓ : ℤ) (u : ℝ) : ℝ :=
  hatDeriv w 0 (u+2*(ℓ:ℝ))/hatDeriv w 0 u

def ratioD1 {a : ℝ} (w : SmoothBump a) (ℓ : ℤ) (u : ℝ) : ℝ :=
  hatDeriv w 1 (u+2*(ℓ:ℝ))/hatDeriv w 0 u -
  hatDeriv w 0 (u+2*(ℓ:ℝ))*hatDeriv w 1 u/(hatDeriv w 0 u)^2

def ratioD2 {a : ℝ} (w : SmoothBump a) (ℓ : ℤ) (u : ℝ) : ℝ :=
  hatDeriv w 2 (u+2*(ℓ:ℝ))/hatDeriv w 0 u -
  2*hatDeriv w 1 (u+2*(ℓ:ℝ))*hatDeriv w 1 u/(hatDeriv w 0 u)^2 -
  hatDeriv w 0 (u+2*(ℓ:ℝ))*hatDeriv w 2 u/(hatDeriv w 0 u)^2 +
  2*hatDeriv w 0 (u+2*(ℓ:ℝ))*(hatDeriv w 1 u)^2/(hatDeriv w 0 u)^3

theorem aliasCoeff_eq_ratio {a : ℝ} (w : SmoothBump a) (ℓ : ℤ) (u : ℝ) :
    aliasCoeff w ℓ u = (-1:ℂ)^ℓ*(aliasRatio w ℓ u:ℂ) := by
  have hreal (v : ℝ) : bumpHat w v = ((bumpHat w v).re:ℂ) := by
    apply Complex.ext <;> simp [bumpHat_im_zero]
  unfold aliasCoeff aliasRatio
  simp only [hatDeriv_zero,realHat_apply,Complex.ofReal_div]
  rw [hreal (u+2*(ℓ:ℝ)),hreal u]
  exact mul_div_assoc _ _ _

private theorem shifted_hat_deriv {a : ℝ} (w : SmoothBump a) (ℓ : ℤ)
    (j : ℕ) (u : ℝ) :
    HasDerivAt (fun v=>hatDeriv w j (v+2*(ℓ:ℝ)))
      (hatDeriv w (j+1) (u+2*(ℓ:ℝ))) u := by
  have h := (hatDeriv_hasDerivAt w j (u+2*(ℓ:ℝ))).comp u
    ((hasDerivAt_id u).add_const (2*(ℓ:ℝ)))
  simpa only [Function.comp_def,id_eq,mul_one] using h

theorem ratio_hasDerivAt {a : ℝ} (w : SmoothBump a) (ℓ : ℤ) (u : ℝ)
    (hD : hatDeriv w 0 u≠0) : HasDerivAt (aliasRatio w ℓ) (ratioD1 w ℓ u) u := by
  have h := (shifted_hat_deriv w ℓ 0 u).div (hatDeriv_hasDerivAt w 0 u) hD
  convert h using 1
  · rfl
  · unfold ratioD1
    field_simp [hD] <;> ring

theorem ratioD1_hasDerivAt {a : ℝ} (w : SmoothBump a) (ℓ : ℤ) (u : ℝ)
    (hD : hatDeriv w 0 u≠0) : HasDerivAt (ratioD1 w ℓ) (ratioD2 w ℓ u) u := by
  have hN0 := shifted_hat_deriv w ℓ 0 u
  have hN1 := shifted_hat_deriv w ℓ 1 u
  have hD0 := hatDeriv_hasDerivAt w 0 u
  have hD1 := hatDeriv_hasDerivAt w 1 u
  have H := (hN1.div hD0 hD).sub
    ((hN0.mul hD1).div (hD0.pow 2) (pow_ne_zero 2 hD))
  convert H using 1
  · rfl
  · simp only [ratioD2,Pi.pow_apply,Pi.mul_apply]
    norm_num
    field_simp [hD] <;> ring

/-- Mean-value estimates for a function and its derivative on an interval. -/
theorem diff_bounds_of_derivs (f g h : ℝ→ℝ) {L : ℝ} (hL : 0≤L)
    (hf : ∀ x, |x|≤1→HasDerivAt f (g x) x)
    (hg : ∀ x, |x|≤1→HasDerivAt g (h x) x)
    (hgb : ∀x, |x|≤1→|g x|≤L)
    (hhb : ∀x, |x|≤1→|h x|≤L) :
    (∀u v, |u|≤1→|v|≤1→|f u-f v|≤L*|u-v|) ∧
    (∀u δ,0≤δ→|u-δ|≤1→|u+δ|≤1→
      |f (u+δ)-2*f u+f (u-δ)|≤L*δ^2) := by
  have hLip (F G : ℝ→ℝ) (hd : ∀x, |x|≤1→HasDerivAt F (G x) x)
      (hb : ∀x, |x|≤1→|G x|≤L) :
      ∀x y,|x|≤1→|y|≤1→|F x-F y|≤L*|x-y| := by
    intro x y hx hy
    have H := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f:=F) (f':=G) (s:=Icc (-1:ℝ) 1)
      (fun z hz => (hd z (abs_le.mpr hz)).hasDerivWithinAt)
      (fun z hz => by simpa [Real.norm_eq_abs] using hb z (abs_le.mpr hz))
      (convex_Icc _ _) (abs_le.mp hy) (abs_le.mp hx)
    simpa [Real.norm_eq_abs] using H
  refine ⟨hLip f g hf hgb,?_⟩
  have hgLip := hLip g h hg hhb
  intro u δ hδ hlo hhi
  have hu : |u|≤1 := abs_le.mpr ⟨by linarith [(abs_le.mp hlo).1],
    by linarith [(abs_le.mp hhi).2]⟩
  let F : ℝ→ℝ := fun x=>f (x+δ)-f x
  let G : ℝ→ℝ := fun x=>g (x+δ)-g x
  have hs (x : ℝ) (hx : x∈Icc (u-δ) u) : |x|≤1 ∧ |x+δ|≤1 := by
    refine ⟨abs_le.mpr ⟨by linarith [hx.1,(abs_le.mp hlo).1],
      by linarith [hx.2,(abs_le.mp hu).2]⟩,
      abs_le.mpr ⟨by linarith [hx.1,(abs_le.mp hlo).1],
      by linarith [hx.2,(abs_le.mp hhi).2]⟩⟩
  have hD (x : ℝ) (hx : x∈Icc (u-δ) u) : HasDerivAt F (G x) x := by
    have H := ((hf (x+δ) (hs x hx).2).comp x ((hasDerivAt_id x).add_const δ)).sub
      (hf x (hs x hx).1)
    have h1 : HasDerivAt (fun y : ℝ => f (y+δ)) (g (x+δ)) x := by
      simpa only [Function.comp_def,id_eq,mul_one] using
        ((hf (x+δ) (hs x hx).2).comp x ((hasDerivAt_id x).add_const δ))
    convert h1.sub (hf x (hs x hx).1) using 1 <;> rfl
  have hB (x : ℝ) (hx : x∈Icc (u-δ) u) : ‖G x‖≤L*δ := by
    have H := hgLip (x+δ) x (hs x hx).2 (hs x hx).1
    simpa [G,Real.norm_eq_abs,show x+δ-x=δ by ring,abs_of_nonneg hδ] using H
  have H := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f:=F) (f':=G) (s:=Icc (u-δ) u)
    (fun x hx=>(hD x hx).hasDerivWithinAt) hB
    (convex_Icc _ _) ⟨le_rfl,by linarith⟩ ⟨by linarith,le_rfl⟩
  have H' : |f (u+δ)-2*f u+f (u-δ)|≤(L*δ)*δ := by
    convert H using 1
    · simp only [Real.norm_eq_abs,F,sub_add_cancel]
      congr 1
      ring
    · rw [Real.norm_eq_abs,show u-(u-δ)=δ by ring,abs_of_nonneg hδ]
  nlinarith [H']

/-- Absolute bounds on shifted numerator and denominator of one actual alias. -/
private theorem ratio_value_deriv_bounds {a : ℝ} (w : SmoothBump a) (ℓ : ℤ)
    {B c K : ℝ} (hB : 0≤B) (hc : 0<c) (hK : 0≤K)
    (hN : ∀j≤2,∀u,|u|≤1→|hatDeriv w j (u+2*(ℓ:ℝ))|≤K)
    (hD : ∀j≤2,∀u,|u|≤1→|hatDeriv w j u|≤B)
    (hpos : ∀u,|u|≤1→c≤hatDeriv w 0 u) :
    let L := K*(1/c+3*B/c^2+2*B^2/c^3)
    (∀u,|u|≤1→|aliasRatio w ℓ u|≤L) ∧
    (∀u,|u|≤1→|ratioD1 w ℓ u|≤L) ∧
    (∀u,|u|≤1→|ratioD2 w ℓ u|≤L) := by
  dsimp only
  have hb1 : 0≤K/c := by positivity
  have hb2 : 0≤K*B/c^2 := by positivity
  have hb3 : 0≤K*B^2/c^3 := by positivity
  have hparts (u : ℝ) (hu : |u|≤1) :
      (∀ j≤2, |hatDeriv w j (u+2*(ℓ:ℝ))/hatDeriv w 0 u|≤K/c) ∧
      (∀ j≤2,∀ k≤2, |hatDeriv w j (u+2*(ℓ:ℝ))*hatDeriv w k u/
          (hatDeriv w 0 u)^2|≤K*B/c^2) ∧
      (∀ j≤2,∀ k≤2, |2*hatDeriv w j (u+2*(ℓ:ℝ))*(hatDeriv w k u)^2/
          (hatDeriv w 0 u)^3|≤2*K*B^2/c^3) := by
    have hp := hpos u hu
    have hdp : 0<hatDeriv w 0 u := hc.trans_le hp
    refine ⟨?_,?_,?_⟩
    · intro j hj
      rw [abs_div,abs_of_pos hdp]
      exact (div_le_div_of_nonneg_right (hN j hj u hu) hdp.le).trans
        (div_le_div_of_nonneg_left hK hc hp)
    · intro j hj k hk
      simp only [abs_div,abs_mul,abs_pow,abs_of_pos hdp]
      have hn := mul_le_mul (hN j hj u hu) (hD k hk u hu) (abs_nonneg _) hK
      exact (div_le_div_of_nonneg_right hn (pow_nonneg hdp.le 2)).trans
        (div_le_div_of_nonneg_left (mul_nonneg hK hB) (pow_pos hc 2) (by gcongr))
    · intro j hj k hk
      simp only [abs_div,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2),
        abs_pow,abs_of_pos hdp]
      have hn : 2*|hatDeriv w j (u+2*(ℓ:ℝ))| * |hatDeriv w k u|^2 ≤
          2*K*B^2 := by gcongr; exact hN j hj u hu; exact hD k hk u hu
      exact (div_le_div_of_nonneg_right hn (pow_nonneg hdp.le 3)).trans
        (div_le_div_of_nonneg_left (by positivity) (pow_pos hc 3) (by gcongr))
  refine ⟨?_,?_,?_⟩
  · intro u hu
    have h := (hparts u hu).1 0 (by norm_num)
    unfold aliasRatio
    calc
      _≤K/c := h
      _≤K*(1/c+3*B/c^2+2*B^2/c^3) := by
        rw [show K*(1/c+3*B/c^2+2*B^2/c^3)=K/c+3*(K*B/c^2)+2*(K*B^2/c^3) by ring]
        linarith [hb2,hb3]
  · intro u hu
    have hp := hparts u hu
    let N := hatDeriv w 1 (u+2*(ℓ:ℝ))/hatDeriv w 0 u
    let T := hatDeriv w 0 (u+2*(ℓ:ℝ))*hatDeriv w 1 u/(hatDeriv w 0 u)^2
    have hN' := hp.1 1 (by norm_num)
    have hT' := hp.2.1 0 (by norm_num) 1 (by norm_num)
    change |N-T|≤_
    calc
      |N-T|≤|N|+|T| := by simpa [Real.norm_eq_abs] using norm_sub_le N T
      _≤K/c+K*B/c^2 := add_le_add hN' hT'
      _≤K*(1/c+3*B/c^2+2*B^2/c^3) := by
        rw [show K*(1/c+3*B/c^2+2*B^2/c^3)=K/c+3*(K*B/c^2)+2*(K*B^2/c^3) by ring]
        linarith [hb2,hb3]
  · intro u hu
    have hp := hparts u hu
    let N := hatDeriv w 2 (u+2*(ℓ:ℝ))/hatDeriv w 0 u
    let T1 := hatDeriv w 1 (u+2*(ℓ:ℝ))*hatDeriv w 1 u/(hatDeriv w 0 u)^2
    let T2 := hatDeriv w 0 (u+2*(ℓ:ℝ))*hatDeriv w 2 u/(hatDeriv w 0 u)^2
    let T3 := 2*hatDeriv w 0 (u+2*(ℓ:ℝ))*(hatDeriv w 1 u)^2/(hatDeriv w 0 u)^3
    have hN' := hp.1 2 (by norm_num)
    have hT1 := hp.2.1 1 (by norm_num) 1 (by norm_num)
    have hT2 := hp.2.1 0 (by norm_num) 2 (by norm_num)
    have hT3 := hp.2.2 0 (by norm_num) 1 (by norm_num)
    have he : ratioD2 w ℓ u=N-2*T1-T2+T3 := by
      unfold ratioD2 N T1 T2 T3
      ring
    rw [he]
    calc
      _≤|N-2*T1-T2|+|T3| := abs_add_le _ _
      _≤|N-2*T1|+|T2|+|T3| := by
        gcongr
        simpa [Real.norm_eq_abs] using norm_sub_le (N-2*T1) T2
      _≤|N|+|2*T1|+|T2|+|T3| := by
        gcongr
        simpa [Real.norm_eq_abs] using norm_sub_le N (2*T1)
      _≤K/c+2*(K*B/c^2)+K*B/c^2+2*K*B^2/c^3 := by
        rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
        gcongr
      _=K*(1/c+3*B/c^2+2*B^2/c^3) := by ring

/-- One summable, uniform norm/first/second finite-difference envelope for every
actual alias. No Diophantine restriction at the endpoints. -/
theorem alias_bounds {a : ℝ} (w : SmoothBump a) (ha : 0<a) (ha' : a<1/4) :
    ∃ L : ℤ→ℝ, (∀ℓ,0≤L ℓ) ∧
      Summable (fun ℓ=>L ℓ*(1+(ℓ.natAbs:ℝ))^2) ∧
      (∀ℓ u, |u|≤1→‖aliasCoeff w ℓ u‖≤L ℓ) ∧
      (∀ℓ u v, |u|≤1→|v|≤1→
        ‖aliasCoeff w ℓ u-aliasCoeff w ℓ v‖≤L ℓ*|u-v|) ∧
      (∀ℓ u δ,0≤δ→|u-δ|≤1→|u+δ|≤1→
        ‖aliasCoeff w ℓ (u+δ)-2*aliasCoeff w ℓ u+aliasCoeff w ℓ (u-δ)‖≤L ℓ*δ^2) := by
  obtain ⟨B,hB,hBd⟩ := hatDeriv_decay2 w
  let c := Real.cos (Real.pi*a)
  have hc : 0<c := by
    dsimp [c]
    apply Real.cos_pos_of_mem_Ioo
    constructor <;> nlinarith [Real.pi_pos,mul_pos Real.pi_pos ha,
      mul_lt_mul_of_pos_left ha' Real.pi_pos]
  let K : ℤ→ℝ := fun ℓ=>B/(1+(ℓ.natAbs:ℝ))^6
  let D := 1/c+3*B/c^2+2*B^2/c^3
  let L : ℤ→ℝ := fun ℓ=>K ℓ*D
  have hK (ℓ : ℤ) : 0≤K ℓ := by dsimp [K]; positivity
  have hL (ℓ : ℤ) : 0≤L ℓ := by dsimp [L,D]; positivity
  have hsum : Summable (fun ℓ=>L ℓ*(1+(ℓ.natAbs:ℝ))^2) := by
    have H := (summable_int_shifted_pow (p:=4) (by norm_num)).mul_left (B*D)
    convert H using 1
    ext ℓ
    dsimp [L,K]
    field_simp <;> ring
  have hN (ℓ : ℤ) (j : ℕ) (hj : j≤2) (u : ℝ) (hu : |u|≤1) :
      |hatDeriv w j (u+2*(ℓ:ℝ))|≤K ℓ := by
    have hiabs : (ℓ.natAbs:ℝ)=|(ℓ:ℝ)| := by simp [Nat.cast_natAbs,Int.cast_abs]
    have hbase : 1+(ℓ.natAbs:ℝ)≤1+|u+2*(ℓ:ℝ)| := by
      by_cases hi : ℓ=0
      · simp [hi]
      have hℓ : (1:ℝ)≤|(ℓ:ℝ)| := by
        rw [← hiabs]
        exact_mod_cast (show 1≤ℓ.natAbs from Int.natAbs_pos.mpr hi)
      have H : |2*(ℓ:ℝ)|≤|u+2*(ℓ:ℝ)|+|u| := by
        have H := norm_sub_le (u+2*(ℓ:ℝ)) u
        simpa [Real.norm_eq_abs,show u+2*(ℓ:ℝ)-u=2*(ℓ:ℝ) by ring] using H
      rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)] at H
      rw [hiabs]
      linarith
    dsimp [K]
    apply (le_div_iff₀ (by positivity : 0<(1+(ℓ.natAbs:ℝ))^6)).2
    rw [mul_comm]
    exact ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hbase 6)
      (abs_nonneg _))).trans (hBd j hj _)
  have hD (j : ℕ) (hj : j≤2) (u : ℝ) (_ : |u|≤1) : |hatDeriv w j u|≤B := by
    calc
      _=1*|hatDeriv w j u| := by ring
      _≤(1+|u|)^6*|hatDeriv w j u| := by
        exact mul_le_mul_of_nonneg_right
          (one_le_pow₀ (by linarith [abs_nonneg u])) (abs_nonneg _)
      _≤B := hBd j hj u
  have hpos (u : ℝ) (hu : |u|≤1) : c≤hatDeriv w 0 u := by
    simpa [c] using bumpHat_re_lower w ha ha' hu
  have hb (ℓ : ℤ) := ratio_value_deriv_bounds w ℓ (by linarith : 0≤B) hc (hK ℓ)
    (hN ℓ) hD hpos
  have hderiv (ℓ : ℤ) (u : ℝ) (hu : |u|≤1) :
      HasDerivAt (aliasRatio w ℓ) (ratioD1 w ℓ u) u :=
    ratio_hasDerivAt w ℓ u (hc.trans_le (hpos u hu)).ne'
  have hderiv2 (ℓ : ℤ) (u : ℝ) (hu : |u|≤1) :
      HasDerivAt (ratioD1 w ℓ) (ratioD2 w ℓ u) u :=
    ratioD1_hasDerivAt w ℓ u (hc.trans_le (hpos u hu)).ne'
  have hdif (ℓ : ℤ) := diff_bounds_of_derivs (aliasRatio w ℓ) (ratioD1 w ℓ)
    (ratioD2 w ℓ) (hL ℓ) (hderiv ℓ) (hderiv2 ℓ) (hb ℓ).2.1 (hb ℓ).2.2
  refine ⟨L,hL,hsum,?_,?_,?_⟩
  · intro ℓ u hu
    rw [aliasCoeff_eq_ratio,norm_mul,norm_zpow]
    simpa only [norm_neg, norm_one, one_zpow, one_mul, Complex.norm_real, Real.norm_eq_abs, L, D] using (hb ℓ).1 u hu
  · intro ℓ u v hu hv
    have he : aliasCoeff w ℓ u-aliasCoeff w ℓ v =
        (-1:ℂ)^ℓ*((aliasRatio w ℓ u-aliasRatio w ℓ v:ℝ):ℂ) := by
      rw [aliasCoeff_eq_ratio,aliasCoeff_eq_ratio,Complex.ofReal_sub,mul_sub]
    rw [he,norm_mul,norm_zpow]
    simpa only [norm_neg,norm_one,one_zpow,one_mul,Complex.norm_real,Real.norm_eq_abs]
      using (hdif ℓ).1 u v hu hv
  · intro ℓ u δ hδ hlo hhi
    have he : aliasCoeff w ℓ (u+δ)-2*aliasCoeff w ℓ u+aliasCoeff w ℓ (u-δ) =
        (-1:ℂ)^ℓ*((aliasRatio w ℓ (u+δ)-2*aliasRatio w ℓ u+
          aliasRatio w ℓ (u-δ):ℝ):ℂ) := by
      simp_rw [aliasCoeff_eq_ratio]
      push_cast
      ring
    rw [he,norm_mul,norm_zpow]
    simpa only [norm_neg,norm_one,one_zpow,one_mul,Complex.norm_real,Real.norm_eq_abs]
      using (hdif ℓ).2 u δ hδ hlo hhi

#print axioms alias_bounds
end Erdos1991Cesaro.Uniform
