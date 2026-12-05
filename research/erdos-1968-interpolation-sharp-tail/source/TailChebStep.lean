module
public import TailBase
public import FixedChebSigned
public import Mathlib.Analysis.Complex.Poisson
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

@[expose] public section
noncomputable section
namespace Erdos1968Tail
open Set Filter Finset Polynomial MeasureTheory Complex
open scoped BigOperators Classical ENNReal Topology Polynomial
open Erdos1991Cesaro
open Erdos1991Cesaro.FixedCheb

def chebH (n : ℕ) : ℝ := Real.pi/(n:ℝ)
def chebGrid (n i : ℕ) : ℝ := (i:ℝ)*chebH n
def chebMid (n i : ℕ) : ℝ := ((i:ℝ)+1/2)*chebH n
def chebCell (n i : ℕ) : Set ℝ := Set.Ioc (chebGrid n i) (chebGrid n (i+1))

theorem chebH_pos {n : ℕ} (hn : 0<n) : 0<chebH n := by unfold chebH; positivity

theorem chebH_small {n : ℕ} (hn : 7≤n) : 0<chebH n ∧ chebH n≤1/2 := by
  have hn' : 0<n := by omega
  have hnr : (7:ℝ)≤n := by exact_mod_cast hn
  refine ⟨chebH_pos hn',?_⟩
  unfold chebH
  apply (div_le_iff₀ (by positivity : 0<(n:ℝ))).2
  linarith [Real.pi_lt_d4]

theorem chebGrid_end {n : ℕ} (hn : 0<n) : chebGrid n (n+n)=2*Real.pi := by
  have h : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  unfold chebGrid chebH
  push_cast
  field_simp [h] <;> ring

theorem chebGrid_zero (n : ℕ) : chebGrid n 0=0 := by simp [chebGrid]

theorem chebGrid_succ (n i : ℕ) : chebGrid n (i+1)=chebGrid n i+chebH n := by
  unfold chebGrid
  push_cast
  ring

theorem chebMid_eq (n i : ℕ) : chebMid n i=chebGrid n i+chebH n/2 := by
  unfold chebMid chebGrid
  ring

theorem chebCell_subset_circle {n : ℕ} (hn : 0<n) (i : Fin (n+n)) :
    chebCell n i.val⊆Set.Ioc 0 (2*Real.pi) := by
  intro x hx
  have hpos := chebH_pos hn
  have hi : ((i.val+1:ℕ):ℝ)≤((n+n:ℕ):ℝ) := by exact_mod_cast i.isLt
  exact ⟨lt_of_le_of_lt (by unfold chebGrid; positivity) hx.1,
    hx.2.trans (by rw [←chebGrid_end hn]; exact mul_le_mul_of_nonneg_right hi hpos.le)⟩

theorem chebCell_unique {n : ℕ} (hn : 0<n) {i j : Fin (n+n)} {θ : ℝ}
    (hi : θ∈chebCell n i.val) (hj : θ∈chebCell n j.val) : i=j := by
  by_contra hne
  have hne' : i.val≠j.val := fun he=>hne (Fin.ext he)
  rcases lt_or_gt_of_ne hne' with hlt|hgt
  · have hcast : ((i.val+1:ℕ):ℝ)≤ j.val := by exact_mod_cast hlt
    have he : chebGrid n (i.val+1)≤chebGrid n j.val :=
      mul_le_mul_of_nonneg_right hcast (chebH_pos hn).le
    exact (not_lt_of_ge (hi.2.trans he)) hj.1
  · have hcast : ((j.val+1:ℕ):ℝ)≤ i.val := by exact_mod_cast hgt
    have he : chebGrid n (j.val+1)≤chebGrid n i.val :=
      mul_le_mul_of_nonneg_right hcast (chebH_pos hn).le
    exact (not_lt_of_ge (hj.2.trans he)) hi.1

/-- Genuine finite angular step data on disjoint half-open cells. -/
def chebStep (n : ℕ) (q : Fin (n+n)→ℝ) (θ : ℝ) : ℝ :=
  ∑ i, (chebCell n i.val).indicator (fun _=>q i) θ

theorem chebStep_eq {n : ℕ} (hn : 0<n) (q : Fin (n+n)→ℝ)
    (i : Fin (n+n)) {θ : ℝ} (hi : θ∈chebCell n i.val) : chebStep n q θ=q i := by
  unfold chebStep
  rw [Finset.sum_eq_single i]
  · exact Set.indicator_of_mem hi _
  · intro j _ hj
    exact Set.indicator_of_notMem (fun h=>hj (chebCell_unique hn h hi)) _
  · simp

theorem chebStep_abs {n : ℕ} (hn : 0<n) (q : Fin (n+n)→ℝ)
    (hq : ∀ i, |q i|≤1) (θ : ℝ) : |chebStep n q θ|≤1 := by
  by_cases he : ∃i:Fin (n+n), θ∈chebCell n i.val
  · obtain ⟨i,hi⟩ := he
    rw [chebStep_eq hn q i hi]
    exact hq i
  · unfold chebStep
    have hz : ∀i:Fin (n+n), (chebCell n i.val).indicator (fun _=>q i) θ=0 := fun i =>
      Set.indicator_of_notMem (fun hi=>he ⟨i,hi⟩) _
    simp [hz]

theorem chebStep_measurable (n : ℕ) (q : Fin (n+n)→ℝ) : Measurable (chebStep n q) := by
  unfold chebStep
  exact Finset.measurable_sum _ fun i _=>measurable_const.indicator measurableSet_Ioc

/-- Recover the angle in (0,2π] from the genuine complex argument. -/
def chebWrap (z : ℂ) : ℝ := if 0<z.arg then z.arg else z.arg+2*Real.pi

theorem chebWrap_measurable : Measurable chebWrap := by
  unfold chebWrap
  exact Measurable.ite (measurableSet_lt measurable_const Complex.measurable_arg)
    Complex.measurable_arg (Complex.measurable_arg.add_const _)

theorem chebWrap_circle (θ : ℝ) (hθ : θ∈Set.Ioc (0:ℝ) (2*Real.pi)) :
    chebWrap (circleMap 0 1 θ)=θ := by
  unfold chebWrap
  by_cases hp : θ≤Real.pi
  · have ha : (circleMap (0:ℂ) 1 θ).arg=θ := by
      have hform : circleMap (0:ℂ) 1 θ=(Real.cos θ:ℂ)+(Real.sin θ:ℂ)*I := by
        apply Complex.ext <;> simp only [circleMap_zero_re,circleMap_zero_im,one_mul,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,mul_one,add_zero,zero_add,sub_zero]
      rw [hform]
      simpa only [←Complex.ofReal_cos,←Complex.ofReal_sin] using (Complex.arg_cos_add_sin_mul_I (θ:=θ) ⟨by linarith [hθ.1,Real.pi_pos],hp⟩)
    rw [ha,if_pos hθ.1]
  · have hform : circleMap (0:ℂ) 1 θ=(Real.cos (θ-2*Real.pi):ℂ)+(Real.sin (θ-2*Real.pi):ℂ)*I := by
      apply Complex.ext <;> simp only [circleMap_zero_re,circleMap_zero_im,one_mul,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,mul_one,add_zero,zero_add,sub_zero,Real.cos_sub_two_pi,Real.sin_sub_two_pi]
    have ha : (circleMap (0:ℂ) 1 θ).arg=θ-2*Real.pi := by
      rw [hform]
      simpa only [←Complex.ofReal_cos,←Complex.ofReal_sin] using (Complex.arg_cos_add_sin_mul_I (θ:=θ-2*Real.pi) ⟨by linarith [lt_of_not_ge hp],by linarith [hθ.2,Real.pi_pos]⟩)
    rw [ha,if_neg (by linarith [hθ.2])]
    ring

def chebBoundary (n : ℕ) (q : Fin (n+n)→ℝ) (z : ℂ) : ℂ :=
  (chebStep n q (chebWrap z):ℂ)

theorem chebBoundary_measurable (n : ℕ) (q : Fin (n+n)→ℝ) : Measurable (chebBoundary n q) :=
  Complex.measurable_ofReal.comp ((chebStep_measurable n q).comp chebWrap_measurable)

theorem chebBoundary_norm {n : ℕ} (hn : 0<n) (q : Fin (n+n)→ℝ)
    (hq:∀ i, |q i|≤1) (z : ℂ) : ‖chebBoundary n q z‖≤1 := by
  simpa [chebBoundary,Complex.norm_real,Real.norm_eq_abs] using chebStep_abs hn q hq (chebWrap z)

theorem chebBoundary_integrable {n : ℕ} (hn : 0<n) (q : Fin (n+n)→ℝ)
    (hq:∀ i, |q i|≤1) : CircleIntegrable (chebBoundary n q) 0 1 := by
  rw [circleIntegrable_def,intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity : (0:ℝ)≤2*Real.pi)]
  change Integrable (fun θ=>chebBoundary n q (circleMap 0 1 θ)) (volume.restrict (Set.Ioc 0 (2*Real.pi)))
  exact (integrable_const (1:ℝ)).mono'
    ((chebBoundary_measurable n q).comp (continuous_circleMap 0 1).measurable).aestronglyMeasurable
    (Eventually.of_forall fun θ=>chebBoundary_norm hn q hq _)

def chebSignedData {n : ℕ} (p : ℝ[X]) (i : Fin n) : ℝ :=
  Real.sin ((n:ℝ)*chebAngle i)*p.eval (node (chebRow n) i)

def chebReflectData {n : ℕ} (p : ℝ[X]) (i : Fin (n+n)) : ℝ :=
  if hi : i.val<n then chebSignedData (n:=n) p ⟨i.val,hi⟩
  else -chebSignedData (n:=n) p ⟨n+n-1-i.val,by omega⟩

theorem chebReflectData_abs {n : ℕ} {p : ℝ[X]} (hp:admissibleTail (chebRow n) p) (i:Fin (n+n)) :
    |chebReflectData p i|≤1 := by
  unfold chebReflectData
  split <;> simp only [abs_neg,chebSignedData,abs_mul,chebAngle_sin_abs_one,one_mul] <;> apply hp.2

/-- The cotangent kernel in a form convenient for exact algebra and the pole buffer. -/
def tailCot (s:ℝ) : ℝ := Real.sin s/(1-Real.cos s)

theorem tailCot_periodic : Function.Periodic tailCot (2*Real.pi) := by
  intro s
  simp [tailCot,Real.sin_add_two_pi,Real.cos_add_two_pi]

theorem tailCot_neg (s : ℝ) : tailCot (-s)=-tailCot s := by simp [tailCot,Real.sin_neg,Real.cos_neg,neg_div]

theorem tailCot_pair (φ θ : ℝ) (hne:Real.cos θ≠Real.cos φ) :
    Real.sin φ/(Real.cos θ-Real.cos φ)=(tailCot (φ-θ)+tailCot (φ+θ))/2 := by
  have hφ:=Real.sin_sq_add_cos_sq φ
  have hθ:=Real.sin_sq_add_cos_sq θ
  have hd : (1-Real.cos (φ-θ))*(1-Real.cos (φ+θ))=(Real.cos θ-Real.cos φ)^2 := by
    rw [Real.cos_sub,Real.cos_add]
    calc
      _ = (1-Real.cos φ*Real.cos θ)^2-Real.sin φ^2*Real.sin θ^2 := by ring
      _ = (1-Real.cos φ*Real.cos θ)^2-(1-Real.cos φ^2)*(1-Real.cos θ^2) := by
        rw [show Real.sin φ^2=1-Real.cos φ^2 by linarith,show Real.sin θ^2=1-Real.cos θ^2 by linarith]
      _ = _ := by ring
  have hd0 : (1-Real.cos (φ-θ))*(1-Real.cos (φ+θ))≠0 := by rw [hd]; exact pow_ne_zero _ (sub_ne_zero.mpr hne)
  have ha := (mul_ne_zero_iff.mp hd0).1
  have hb := (mul_ne_zero_iff.mp hd0).2
  unfold tailCot
  have he : Real.sin (φ-θ)*(1-Real.cos (φ+θ))+Real.sin (φ+θ)*(1-Real.cos (φ-θ))=
      2*Real.sin φ*(Real.cos θ-Real.cos φ) := by
    rw [Real.sin_sub,Real.sin_add,Real.cos_sub,Real.cos_add]
    calc
      _ = 2*Real.sin φ*Real.cos θ-2*Real.sin φ*Real.cos φ*(Real.sin θ^2+Real.cos θ^2) := by ring
      _ = _ := by rw [hθ]; ring
  rw [div_add_div _ _ ha hb,hd,mul_comm (1-Real.cos (φ-θ)) (Real.sin (φ+θ)),he]
  field_simp [sub_ne_zero.mpr hne] <;> ring

theorem chebDerivWeight_signed {n : ℕ} (i : Fin n) :
    derivWeight i=Real.sin (chebAngle i)*Real.sin ((n:ℝ)*chebAngle i)/(n:ℝ) := by
  have hn : (0:ℝ)<n := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  have hu := Polynomial.Chebyshev.U_real_cos (chebAngle i) ((n:ℤ)-1)
  simp only [Int.cast_sub,Int.cast_natCast,Int.cast_one,sub_add_cancel] at hu
  have hd : (chebPoly n).derivative.eval (node (chebRow n) i)*Real.sin (chebAngle i)=
      (n:ℝ)*Real.sin ((n:ℝ)*chebAngle i) := by
    unfold chebPoly
    rw [show node (chebRow n) i=Real.cos (chebAngle i) from chebRow_node i,Polynomial.Chebyshev.T_derivative_eq_U,Polynomial.eval_mul,
      Polynomial.eval_intCast,Int.cast_natCast,mul_assoc,hu]
  have hs : Real.sin ((n:ℝ)*chebAngle i)^2=1 := by
    rw [←sq_abs,chebAngle_sin_abs_one]; norm_num
  unfold derivWeight
  apply (eq_div_iff hn.ne').2
  apply (mul_left_cancel₀ (chebPoly_deriv_node_ne i))
  field_simp [chebPoly_deriv_node_ne i]
  nlinarith [congrArg (fun x:ℝ=>x*Real.sin ((n:ℝ)*chebAngle i)) hd]

theorem chebSum_pair_formula {n : ℕ} (hn:0<n) (p:ℝ[X]) (hp:p.natDegree<n) (θ:ℝ)
    (hne:∀i:Fin n, Real.cos θ≠node (chebRow n) i) :
    p.eval (Real.cos θ)=Real.cos ((n:ℝ)*θ) * ((2*(n:ℝ))⁻¹ *
      ∑ i:Fin n, chebSignedData p i*(tailCot (chebAngle i-θ)+tailCot (chebAngle i+θ))) := by
  let x:Domain:=⟨Real.cos θ,Real.cos_mem_Icc θ⟩
  have he := interpEval_exact (chebRow n) p hp x
  change (∑ i:Fin n, p.eval (node (chebRow n) i)*(cardPoly (chebRow n) i).eval (Real.cos θ))=p.eval (Real.cos θ) at he
  rw [←he]
  have hn0 : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hpairs := tailCot_pair (chebAngle i) θ (by simpa only [chebRow_node] using hne i)
  have hpair' : tailCot (chebAngle i-θ)+tailCot (chebAngle i+θ)=
      2*(Real.sin (chebAngle i)/(Real.cos θ-Real.cos (chebAngle i))) := by linarith
  rw [signed_cardinal i (hne i),chebDerivWeight_signed,chebRow_node,chebSignedData,hpair']
  field_simp [hn0,sub_ne_zero.mpr (by simpa only [chebRow_node] using hne i)] <;> ring

end Erdos1968Tail
