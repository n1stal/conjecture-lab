module
public import UniCesaroPerturbHarmonic

@[expose] public section
noncomputable section
set_option maxHeartbeats 400000
namespace Erdos1991Cesaro.Uniform
open Polynomial Finset Real
open scoped BigOperators Classical

theorem cheb_scaled_angle {n : ℕ} (i : Fin n) :
    (n:ℝ)*chebAngle i = ((i.val:ℝ)+1/2)*Real.pi := by
  rw [chebAngle_mul]
  ring

theorem cheb_angle_edges {n : ℕ} (i : Fin n) :
    Real.pi/(2*(n:ℝ)) ≤ chebAngle i ∧
    Real.pi/(2*(n:ℝ)) ≤ Real.pi-chebAngle i := by
  have hn : 0<(n:ℝ) := by exact_mod_cast (show 0<n from Nat.zero_lt_of_lt i.isLt)
  have hi : (i.val:ℝ)+1≤n := by exact_mod_cast i.isLt
  have he:=cheb_scaled_angle i
  have h0 : 0≤(i.val:ℝ):=by positivity
  constructor
  · apply (div_le_iff₀ (by positivity : 0<2*(n:ℝ))).2
    calc
      _ ≤ 2*(((i.val:ℝ)+1/2)*Real.pi) := by
        nlinarith [mul_nonneg h0 Real.pi_pos.le]
      _ = _ := by rw [←he]; ring
  · apply (div_le_iff₀ (by positivity : 0<2*(n:ℝ))).2
    calc
      _ ≤ 2*((n:ℝ)*Real.pi-((i.val:ℝ)+1/2)*Real.pi) := by
        have hh:=mul_le_mul_of_nonneg_right hi Real.pi_pos.le
        linarith
      _ = _ := by rw [←he]; ring

theorem sin_lower_left_right {t : ℝ} (ht0 : 0≤t) (htπ : t≤Real.pi) :
    (2/Real.pi)*min t (Real.pi-t) ≤ Real.sin t := by
  by_cases h : t≤Real.pi/2
  · rw [min_eq_left (by linarith)]
    have hh:= Real.mul_abs_le_abs_sin (x:=t) (by rwa [abs_of_nonneg ht0])
    rwa [abs_of_nonneg ht0,abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi ht0 htπ)] at hh
  · rw [min_eq_right (by linarith),←Real.sin_pi_sub t]
    have h0 : 0≤Real.pi-t := sub_nonneg.mpr htπ
    have h1 : Real.pi-t≤Real.pi/2 := by linarith
    have hh:= Real.mul_abs_le_abs_sin (x:=Real.pi-t) (by rwa [abs_of_nonneg h0])
    rwa [abs_of_nonneg h0,abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith))] at hh

theorem cheb_sin_ge_inv {n : ℕ} (i : Fin n) :
    1/(n:ℝ) ≤ Real.sin (chebAngle i) := by
  have hn : 0<(n:ℝ) := by exact_mod_cast (show 0<n from Nat.zero_lt_of_lt i.isLt)
  have he:=cheb_angle_edges i
  have hm:Real.pi/(2*(n:ℝ))≤min (chebAngle i) (Real.pi-chebAngle i) :=
    le_min he.1 he.2
  have hh:=mul_le_mul_of_nonneg_left hm (show 0≤2/Real.pi by positivity)
  have hcalc : (2/Real.pi)*(Real.pi/(2*(n:ℝ)))=1/(n:ℝ):=by
    field_simp [hn.ne',Real.pi_ne_zero]
  rw [hcalc] at hh
  exact hh.trans (sin_lower_left_right (chebAngle_pos i).le (chebAngle_lt_pi i).le)

theorem perturb_angle_range {n : ℕ} {a x : ℝ} (i : Fin n)
    (ha : a≤1/4) (hx : |x-chebAngle i|≤a*Real.pi/(n:ℝ)) :
    0<x ∧ x<Real.pi := by
  have hn : 0<(n:ℝ) := by exact_mod_cast (show 0<n from Nat.zero_lt_of_lt i.isLt)
  have hb : a*Real.pi/(n:ℝ) < Real.pi/(2*(n:ℝ)) := by
    have h : a*Real.pi < Real.pi/2 := by
      have hh:=mul_le_mul_of_nonneg_right ha Real.pi_pos.le
      linarith [Real.pi_pos]
    have heq : Real.pi/(2*(n:ℝ)) = (Real.pi/2)/(n:ℝ) := by ring
    rw [heq]
    exact (div_lt_div_iff_of_pos_right hn).mpr h
  have hd:=abs_le.mp hx
  have he:=cheb_angle_edges i
  constructor <;> linarith

theorem exists_cheb_near {n : ℕ} (hn : 0<n) {θ : ℝ}
    (hθ : θ∈Set.Icc (0:ℝ) Real.pi) :
    ∃ i : Fin n, |θ-chebAngle i|≤Real.pi/(2*(n:ℝ)) := by
  have hr : 0<(n:ℝ) := by exact_mod_cast hn
  let w : ℝ := (n:ℝ)*θ/Real.pi
  have hw0 : 0≤w:=div_nonneg (mul_nonneg hr.le hθ.1) Real.pi_pos.le
  have hwn : w≤n:=by
    dsimp [w]
    apply (div_le_iff₀ Real.pi_pos).2
    exact mul_le_mul_of_nonneg_left hθ.2 hr.le
  let f : ℕ := ⌊w⌋₊
  have hfL : (f:ℝ)≤w:=Nat.floor_le hw0
  have hfU : w<(f:ℝ)+1:=Nat.lt_floor_add_one w
  have hx : (n:ℝ)*θ=w*Real.pi:=by dsimp [w]; field_simp [Real.pi_ne_zero]
  have hmake : ∀ (i:Fin n), |w-((i.val:ℝ)+1/2)|≤1/2 →
      |θ-chebAngle i|≤Real.pi/(2*(n:ℝ)) := by
    intro i hi
    have he : (n:ℝ)*(θ-chebAngle i)=(w-((i.val:ℝ)+1/2))*Real.pi:=by
      rw [mul_sub,hx,cheb_scaled_angle]; ring
    have hab:=congrArg abs he
    rw [abs_mul,abs_mul,abs_of_pos hr,abs_of_pos Real.pi_pos] at hab
    have hmul:=mul_le_mul_of_nonneg_right hi Real.pi_pos.le
    apply (le_div_iff₀ (by positivity : 0<2*(n:ℝ))).2
    nlinarith
  by_cases hfn : f<n
  · refine ⟨⟨f,hfn⟩,hmake _ ?_⟩
    change |w-((f:ℝ)+1/2)|≤1/2
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · let i : Fin n := ⟨n-1,by omega⟩
    have hf : n≤f:=Nat.le_of_not_gt hfn
    have hc : (n:ℝ)≤f:=by exact_mod_cast hf
    have hw : w=n:=le_antisymm hwn (hc.trans hfL)
    refine ⟨i,hmake i ?_⟩
    have hi : (i.val:ℝ)+1=n := by
      exact_mod_cast (show i.val+1=n by dsimp [i]; omega)
    rw [hw]
    exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem exists_cheb_nearest {n : ℕ} (hn : 0<n) {θ : ℝ}
    (hθ : θ∈Set.Icc (0:ℝ) Real.pi) :
    ∃ i : Fin n, |θ-chebAngle i|≤Real.pi/(2*(n:ℝ)) ∧
      ∀ k : Fin n, |θ-chebAngle i|≤|θ-chebAngle k| := by
  obtain ⟨j,hj⟩:=exists_cheb_near hn hθ
  obtain ⟨i,hi,hmin⟩:=
    Finset.exists_min_image (Finset.univ : Finset (Fin n))
      (fun k => |θ-chebAngle k|) ⟨j,Finset.mem_univ _⟩
  exact ⟨i,(hmin j (Finset.mem_univ _)).trans hj,
    fun k => hmin k (Finset.mem_univ _)⟩

theorem nearest_other_distance {n : ℕ} {θ : ℝ} {i k:Fin n}
    (hmin : ∀ k : Fin n,|θ-chebAngle i|≤|θ-chebAngle k|) :
    Real.pi*perturbDist i k/(2*(n:ℝ))≤|θ-chebAngle k| := by
  have hn : 0<(n:ℝ):=by exact_mod_cast (show 0<n from Nat.zero_lt_of_lt i.isLt)
  have hh:=abs_sub_le (chebAngle i) θ (chebAngle k)
  rw [abs_sub_comm (chebAngle i) θ,chebAngle_abs_difference] at hh
  have h : Real.pi*perturbDist i k/(n:ℝ)≤2*|θ-chebAngle k| := by
    unfold perturbDist
    linarith [hmin k]
  apply (div_le_iff₀ (by positivity : 0<2*(n:ℝ))).2
  have h':= (div_le_iff₀ hn).mp h
  nlinarith

theorem abs_sin_half_diff_lower {s t : ℝ} (hs : s∈Set.Icc (0:ℝ) Real.pi)
    (ht : t∈Set.Icc (0:ℝ) Real.pi) :
    |s-t|/Real.pi≤|Real.sin ((s-t)/2)| := by
  have hab : |(s-t)/2|≤Real.pi/2 := by
    rw [abs_div]
    norm_num
    apply (div_le_div_iff_of_pos_right (by norm_num : (0:ℝ)<2)).2
    exact abs_le.mpr ⟨by linarith [hs.1,ht.2],by linarith [hs.2,ht.1]⟩
  have h:=Real.mul_abs_le_abs_sin hab
  have he : (2/Real.pi)*|(s-t)/2|=|s-t|/Real.pi:=by
    rw [abs_div]; norm_num
  rwa [he] at h

theorem sin_half_sum_ge_edges {n : ℕ} {θ : ℝ} (hθ : θ∈Set.Icc (0:ℝ) Real.pi)
    (k : Fin n) :
    1/(2*(n:ℝ)) * min ((k.val:ℝ)+1) ((n:ℝ)-(k.val:ℝ))
      ≤ Real.sin ((θ+chebAngle k)/2) := by
  have hn : 0<(n:ℝ) := by exact_mod_cast (show 0<n from Nat.zero_lt_of_lt k.isLt)
  have hk : (k.val:ℝ)+1≤n:=by exact_mod_cast k.isLt
  let u:=min ((k.val:ℝ)+1) ((n:ℝ)-(k.val:ℝ))
  have hu0 : 0≤u:=le_min (by positivity) (by linarith)
  have he:=cheb_scaled_angle k
  have hA : Real.pi*u/(2*(n:ℝ))≤chebAngle k := by
    apply (div_le_iff₀ (by positivity : 0<2*(n:ℝ))).2
    have hu:=min_le_left ((k.val:ℝ)+1) ((n:ℝ)-(k.val:ℝ))
    have hmul:=mul_le_mul_of_nonneg_right hu Real.pi_pos.le
    nlinarith [mul_nonneg (show 0≤(k.val:ℝ) by positivity) Real.pi_pos.le]
  have hB : Real.pi*u/(2*(n:ℝ))≤Real.pi-chebAngle k := by
    apply (div_le_iff₀ (by positivity : 0<2*(n:ℝ))).2
    have hu:=min_le_right ((k.val:ℝ)+1) ((n:ℝ)-(k.val:ℝ))
    have hmul:=mul_le_mul_of_nonneg_right hu Real.pi_pos.le
    have hh:=mul_le_mul_of_nonneg_right hk Real.pi_pos.le
    nlinarith
  have hm : Real.pi*u/(4*(n:ℝ))≤
      min ((θ+chebAngle k)/2) (Real.pi-(θ+chebAngle k)/2) := by
    apply le_min
    · have heq : Real.pi*u/(4*(n:ℝ))=(Real.pi*u/(2*(n:ℝ)))/2:=by ring
      rw [heq]; linarith [hθ.1]
    · have heq : Real.pi*u/(4*(n:ℝ))=(Real.pi*u/(2*(n:ℝ)))/2:=by ring
      rw [heq]; linarith [hθ.2]
  refine le_trans ?_ (sin_lower_left_right
    (by linarith [hθ.1,chebAngle_pos k])
    (by linarith [hθ.2,chebAngle_lt_pi k]))
  have hh:=mul_le_mul_of_nonneg_left hm (show 0≤2/Real.pi by positivity)
  have heq : (2/Real.pi)*(Real.pi*u/(4*(n:ℝ)))=1/(2*(n:ℝ))*u:=by
    field_simp [Real.pi_ne_zero,hn.ne'] <;> ring
  rwa [heq] at hh

theorem perturbEdge_min_mul_ge {n : ℕ} (k : Fin n) :
    1 ≤ min ((k.val:ℝ)+1) ((n:ℝ)-(k.val:ℝ))*perturbEdge k := by
  have hk : (k.val:ℝ)+1≤(n:ℝ):=by exact_mod_cast k.isLt
  have hA : 0<(k.val:ℝ)+1:=by positivity
  have hB : 0<(n:ℝ)-(k.val:ℝ):=by linarith
  unfold perturbEdge
  by_cases h : (k.val:ℝ)+1≤(n:ℝ)-(k.val:ℝ)
  · rw [min_eq_left h,mul_add]
    have hEq : ((k.val:ℝ)+1)*(1/((k.val:ℝ)+1))=1:= by field_simp
    rw [hEq]
    linarith [mul_nonneg hA.le (div_nonneg zero_le_one hB.le)]
  · rw [min_eq_right (le_of_not_ge h),mul_add]
    have hEq : ((n:ℝ)-(k.val:ℝ))*(1/((n:ℝ)-(k.val:ℝ)))=1:=by field_simp
    rw [hEq]
    linarith [mul_nonneg hB.le (div_nonneg zero_le_one hA.le)]

theorem nearest_perturbed_chord {n : ℕ} {θ ξ : ℝ} {i : Fin n}
    (hθ : θ∈Set.Icc (0:ℝ) Real.pi)
    (hξ : ξ∈Set.Icc (0:ℝ) Real.pi)
    (hT : |θ-chebAngle i|≤Real.pi/(2*(n:ℝ)))
    (hX : |ξ-chebAngle i|≤Real.pi/(4*(n:ℝ))) :
    |Real.cos θ-Real.cos ξ| ≤ 12*Real.sin (chebAngle i)/(n:ℝ) := by
  have hn : 0<(n:ℝ) := by exact_mod_cast (show 0<n from Nat.zero_lt_of_lt i.isLt)
  have hsum : |θ-ξ|≤Real.pi/(n:ℝ) := by
    have hh:=abs_sub_le θ (chebAngle i) ξ
    rw [abs_sub_comm (chebAngle i) ξ] at hh
    have hA : Real.pi/(2*(n:ℝ))=Real.pi/(n:ℝ)/2:=by ring
    have hB : Real.pi/(4*(n:ℝ))=Real.pi/(n:ℝ)/4:=by ring
    rw [hA] at hT; rw [hB] at hX
    linarith [show 0≤Real.pi/(n:ℝ) by positivity]
  have hm : |(θ+ξ)/2-chebAngle i|≤Real.pi/(2*(n:ℝ)) := by
    have he : (θ+ξ)/2-chebAngle i=((θ-chebAngle i)+(ξ-chebAngle i))/2:=by ring
    rw [he,abs_div]
    norm_num
    have hA : Real.pi/(4*(n:ℝ))=Real.pi/(2*(n:ℝ))/2:=by ring
    rw [hA] at hX
    have hh:=abs_add_le (θ-chebAngle i) (ξ-chebAngle i)
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).2
    linarith [show 0≤Real.pi/(2*(n:ℝ)) by positivity]
  have hsin := Real.abs_sin_sub_sin_le ((θ+ξ)/2) (chebAngle i)
  have hbound : Real.sin ((θ+ξ)/2)≤3*Real.sin (chebAngle i) := by
    have hInv:=cheb_sin_ge_inv i
    have hPi : Real.pi/(2*(n:ℝ))≤2*((n:ℝ)⁻¹) := by
      apply (div_le_iff₀ (by positivity : 0<2*(n:ℝ))).2
      have hEq : (2*((n:ℝ)⁻¹))*(2*(n:ℝ))=4:=by field_simp [hn.ne'] <;> ring
      rw [hEq]
      exact Real.pi_le_four
    have hS:=le_abs_self (Real.sin ((θ+ξ)/2)-Real.sin (chebAngle i))
    rw [one_div] at hInv
    linarith
  have hS0 : 0≤Real.sin ((θ+ξ)/2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.1,hξ.1]) (by linarith [hθ.2,hξ.2])
  have hd : |Real.sin ((θ-ξ)/2)|≤Real.pi/(2*(n:ℝ)) := by
    refine Real.abs_sin_le_abs.trans ?_
    rw [abs_div]
    norm_num
    have he : Real.pi/(2*(n:ℝ))=Real.pi/(n:ℝ)/2:=by ring
    rw [he]
    exact div_le_div_of_nonneg_right hsum (by norm_num)
  rw [Real.cos_sub_cos,abs_mul,abs_mul,abs_of_nonneg hS0]
  norm_num
  have hm1:=mul_le_mul hbound hd (abs_nonneg _) (mul_nonneg (by norm_num : (0:ℝ)≤3) (chebAngle_sin_pos i).le)
  have hpi:=mul_le_mul_of_nonneg_right Real.pi_le_four
    (div_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤3) (chebAngle_sin_pos i).le) hn.le)
  calc
    2*Real.sin ((θ+ξ)/2)*|Real.sin ((θ-ξ)/2)| ≤
        2*(3*Real.sin (chebAngle i)* (Real.pi/(2*(n:ℝ)))) := by nlinarith
    _ = Real.pi*(3*Real.sin (chebAngle i)/(n:ℝ)):=by ring
    _ ≤ 4*(3*Real.sin (chebAngle i)/(n:ℝ)) := hpi
    _ = _ := by ring

end Erdos1991Cesaro.Uniform
