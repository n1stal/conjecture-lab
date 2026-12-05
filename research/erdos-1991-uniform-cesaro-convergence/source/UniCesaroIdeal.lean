module
public import UniCesaroDCT
public import UniCesaroDeterminant
public import UniCesaroBumpBase
public import Mathlib.Data.Finset.Max

@[expose] public section
noncomputable section
namespace Erdos1991Cesaro.Uniform
open Polynomial Finset Set Real Filter
open scoped BigOperators Polynomial Classical Topology

def bumpQ {a : ℝ} (w : SmoothBump a) (n M : ℕ)
    (j : Fin n) (b : Fin M) : ℝ :=
  (n:ℝ)/(M:ℝ)*w.w ((n:ℝ)*(chebAngle b-chebAngle j)/Real.pi)

def hatReal {a : ℝ} (w : SmoothBump a) {n : ℕ} (k : Fin n) : ℝ :=
  (bumpHat w ((k.val:ℝ)/(n:ℝ))).re

def momentData {n M : ℕ} (q : Fin n→Fin M→ℝ) (f : Fin M→ℝ)
    (j : Fin n) : ℝ := ∑ b,q j b*f b

def idealCoeff {a : ℝ} {n M : ℕ} (w : SmoothBump a)
    (q : Fin n→Fin M→ℝ) (f : Fin M→ℝ) (k : Fin n) : ℝ :=
  dctCoeff (momentData q f) k / hatReal w k

def idealEval {a : ℝ} {n M : ℕ} (w : SmoothBump a)
    (q : Fin n→Fin M→ℝ) (f : Fin M→ℝ) (θ : ℝ) : ℝ :=
  ∑ k:Fin n,idealCoeff w q f k * Real.cos ((k.val:ℝ)*θ)

theorem bumpQ_nonneg {a : ℝ} (w : SmoothBump a) {n M : ℕ}
    (j : Fin n) (b : Fin M) : 0≤bumpQ w n M j b := by
  unfold bumpQ
  exact mul_nonneg (by positivity) (w.nonneg _)

theorem bumpQ_near {a : ℝ} (w : SmoothBump a) {n M : ℕ}
    (j : Fin n) (b : Fin M) (h : 0<bumpQ w n M j b) :
    |chebAngle b-chebAngle j| ≤ a*Real.pi/(n:ℝ) := by
  have hn : 0<(n:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt j.isLt)
  have harg : |(n:ℝ)*(chebAngle b-chebAngle j)/Real.pi| < a := by
    by_contra hnarg
    have hz := w.outside _ (le_of_not_gt hnarg)
    simp [bumpQ,hz] at h
  rw [abs_div,abs_mul,abs_of_pos hn,abs_of_pos Real.pi_pos] at harg
  have hh := (div_lt_iff₀ Real.pi_pos).mp harg
  apply le_of_lt
  apply (lt_div_iff₀ hn).2
  simpa [mul_comm] using hh

theorem hatReal_lower {a : ℝ} (w : SmoothBump a) (ha : 0<a) (ha' : a<1/4)
    {n : ℕ} (k : Fin n) : Real.cos (Real.pi*a) ≤ hatReal w k := by
  have hn : 0<(n:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt k.isLt)
  have hk : (k.val:ℝ)≤(n:ℝ) := by exact_mod_cast k.isLt.le
  apply bumpHat_re_lower w ha ha'
  rw [abs_of_nonneg (by positivity)]
  exact (div_le_one hn).2 hk

theorem ideal_row_identity {a : ℝ} {n M : ℕ} (w : SmoothBump a)
    (ha : 0<a) (ha' : a<1/4) (hn:0<n)
    (q : Fin n→Fin M→ℝ) (f : Fin M→ℝ) (j : Fin n) :
    ∑ k:Fin n,(idealCoeff w q f k*hatReal w k)*dctEntry j k=momentData q f j := by
  have h0 : 0<Real.cos (Real.pi*a) := by
    apply Real.cos_pos_of_mem_Ioo
    constructor <;> nlinarith [Real.pi_pos,mul_pos Real.pi_pos ha,
      mul_lt_mul_of_pos_left ha' Real.pi_pos]
  calc
    _=∑k:Fin n,dctCoeff (momentData q f) k*dctEntry j k := by
      apply Finset.sum_congr rfl
      intro k _
      have hk := h0.trans_le (hatReal_lower w ha ha' k)
      simp [idealCoeff,div_mul_cancel₀ _ hk.ne']
    _=_ := dct_reconstruct hn (momentData q f) j

/-- Finite row-law coefficient perturbation, with no matrix inverse
continuity or limiting selection assumption. -/
theorem law_ideal_close {a : ℝ} {n M : ℕ} (w : SmoothBump a)
    (ha : 0<a) (ha' : a<1/4) (hn:0<n)
    (q : Fin n→Fin M→ℝ) (law : RowLaw a n M)
    (δ : ℝ) (hδ : 0≤δ) (hδ1 : δ≤1)
    (hq : ∀ j b,0≤q j b)
    (hm : ∀ j k:Fin n, |(∑ b,q j b*Real.cos ((k.val:ℝ)*chebAngle b))
      -dctEntry j k*hatReal w k|≤δ)
    (hsmall : 4*(n:ℝ)*δ≤Real.cos (Real.pi*a))
    (hsmall2 : 16*(n:ℝ)^2*δ≤(Real.cos (Real.pi*a))^2)
    (hLaw : ∀ f:Fin M→ℝ,∃ c:Fin n→ℝ,
      (∀ x:ℝ,lawEval law f x=∑k,c k*(chebPoly k.val).eval x) ∧
      (∀j,∑k,(∑b,q j b*Real.cos ((k.val:ℝ)*chebAngle b))*c k=momentData q f j))
    (f : Fin M→ℝ) (B : ℝ) (hB : 0≤B) (hf : ∀b,|f b|≤B) (θ : ℝ) :
    |lawEval law f (Real.cos θ)-idealEval w q f θ|≤B := by
  let H := Real.cos (Real.pi*a)
  have hH : 0<H := by
    dsimp [H]
    apply Real.cos_pos_of_mem_Ioo
    constructor <;> nlinarith [Real.pi_pos,mul_pos Real.pi_pos ha,
      mul_lt_mul_of_pos_left ha' Real.pi_pos]
  have hnR : 0<(n:ℝ) := by exact_mod_cast hn
  let k₀ : Fin n := ⟨0,hn⟩
  have hrow : ∀j:Fin n,∑ b,q j b≤2 := by
    intro j
    have h := hm j k₀
    have h0 : (∑ b,q j b*Real.cos ((k₀.val:ℝ)*chebAngle b))
        -dctEntry j k₀*hatReal w k₀=(∑b,q j b)-1 := by
      simp [k₀,dctEntry,hatReal,bumpHat_zero]
    rw [h0] at h
    linarith [(abs_le.mp h).2]
  have hb : ∀j:Fin n,|momentData q f j|≤2*B := by
    intro j
    unfold momentData
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _≤∑b,q j b*B := by
        apply Finset.sum_le_sum
        intro b _
        rw [abs_mul,abs_of_nonneg (hq j b)]
        exact mul_le_mul_of_nonneg_left (hf b) (hq j b)
      _=(∑b,q j b)*B := (Finset.sum_mul _ _ _).symm
      _≤2*B := mul_le_mul_of_nonneg_right (hrow j) hB
  obtain ⟨c,hc,heq⟩:=hLaw f
  obtain ⟨r,_,hr⟩:=Finset.exists_max_image (Finset.univ:Finset (Fin n))
      (fun k=>|c k|) ⟨k₀,Finset.mem_univ _⟩
  let A:=|c r|
  have hA : 0≤A := abs_nonneg _
  have hmax : ∀k:Fin n,|c k|≤A := fun k=>hr k (Finset.mem_univ _)
  have hres : ∀j:Fin n,|(∑ k:Fin n,(c k*hatReal w k)*dctEntry j k)-momentData q f j|
       ≤(n:ℝ)*δ*A := by
    intro j
    rw [←heq j,←Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _≤∑k:Fin n,δ*A := by
        apply Finset.sum_le_sum
        intro k _
        have hident : c k*hatReal w k*dctEntry j k -
          (∑ b : Fin M,q j b*Real.cos ((k.val:ℝ)*chebAngle b))*c k =
          -((∑ b : Fin M,q j b*Real.cos ((k.val:ℝ)*chebAngle b))-
              dctEntry j k*hatReal w k)*c k := by ring
        rw [hident,abs_mul,abs_neg]
        exact mul_le_mul (hm j k) (hmax k) (abs_nonneg _) hδ
      _=_ := by simp [mul_assoc]
  have hsample : ∀j:Fin n,|∑ k:Fin n,(c k*hatReal w k)*dctEntry j k|
     ≤2*B+(n:ℝ)*δ*A := by
    intro j
    have hh := abs_add_le ((∑ k:Fin n,(c k*hatReal w k)*dctEntry j k)-momentData q f j)
        (momentData q f j)
    rw [sub_add_cancel] at hh
    exact hh.trans (by linarith [hres j,hb j])
  have hcoeff := dct_coeff_bound (fun k=>c k*hatReal w k) r
    (show 0≤2*B+(n:ℝ)*δ*A by positivity) hsample
  rw [abs_mul,abs_of_nonneg (hH.trans_le (hatReal_lower w ha ha' r)).le] at hcoeff
  have hAn : A*H≤4*B+2*(n:ℝ)*δ*A := by
    have hh := mul_le_mul_of_nonneg_left (hatReal_lower w ha ha' r) hA
    linarith [hcoeff]
  have hAstrong : A*H≤8*B := by
    have hs := mul_le_mul_of_nonneg_right hsmall hA
    linarith
  have hAd : A≤8*B/H := (le_div_iff₀ hH).2 hAstrong
  let d : Fin n→ℝ := fun k=>(c k-idealCoeff w q f k)*hatReal w k
  have hdsample : ∀j:Fin n,|∑k:Fin n,d k*dctEntry j k|≤(n:ℝ)*δ*A := by
    intro j
    have hh : (∑k:Fin n,d k*dctEntry j k)=
        (∑k:Fin n,(c k*hatReal w k)*dctEntry j k)-momentData q f j := by
      unfold d
      simp only [sub_mul,Finset.sum_sub_distrib]
      rw [ideal_row_identity w ha ha' hn q f j]
    rw [hh]
    exact hres j
  have hdiff : ∀k:Fin n,|c k-idealCoeff w q f k|≤16*(n:ℝ)*δ*B/H^2 := by
    intro k
    have hd := dct_coeff_bound d k (show 0≤(n:ℝ)*δ*A by positivity) hdsample
    have hkpos := hH.trans_le (hatReal_lower w ha ha' k)
    change |(c k-idealCoeff w q f k)*hatReal w k|≤_ at hd
    rw [abs_mul,abs_of_pos hkpos] at hd
    have hstep : |c k-idealCoeff w q f k| *H≤2*((n:ℝ)*δ*A) :=
      (mul_le_mul_of_nonneg_left (hatReal_lower w ha ha' k) (abs_nonneg _)).trans hd
    have hs := mul_le_mul_of_nonneg_left hAd (show 0≤2*(n:ℝ)*δ by positivity)
    have hm' := mul_le_mul_of_nonneg_right hstep hH.le
    apply (le_div_iff₀ (sq_pos_of_pos hH)).2
    calc
      _=(|c k-idealCoeff w q f k| *H)*H := by ring
      _≤(2*((n:ℝ)*δ*A))*H := hm'
      _≤(2*((n:ℝ)*δ*(8*B/H)))*H := mul_le_mul_of_nonneg_right (by linarith [hs]) hH.le
      _=_ := by field_simp [hH.ne']; ring
  rw [hc]
  simp_rw [chebPoly_eval_cos]
  unfold idealEval
  rw [←Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _≤∑k:Fin n,16*(n:ℝ)*δ*B/H^2 := by
      apply Finset.sum_le_sum
      intro k _
      rw [←sub_mul,abs_mul]
      have hbound : 0≤16*(n:ℝ)*δ*B/H^2 := by positivity
      refine (mul_le_mul (hdiff k) (Real.abs_cos_le_one _) (abs_nonneg _) hbound).trans_eq ?_
      ring
    _=16*(n:ℝ)^2*δ*B/H^2 := by simp; ring
    _≤B := by
      apply (div_le_iff₀ (sq_pos_of_pos hH)).2
      simpa only [H,mul_comm ((Real.cos (Real.pi*a))^2) B] using mul_le_mul_of_nonneg_right hsmall2 hB

#print axioms law_ideal_close
end Erdos1991Cesaro.Uniform
