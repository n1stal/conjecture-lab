module
public import UniCesaroPerturbGeometry

@[expose] public section
noncomputable section
set_option maxHeartbeats 400000
namespace Erdos1991Cesaro.Uniform
open Polynomial Finset Real
open scoped BigOperators Classical

theorem abs_cos_chord {x y : ℝ} (hx : x∈Set.Icc (0:ℝ) Real.pi)
    (hy : y∈Set.Icc (0:ℝ) Real.pi) :
    |Real.cos x-Real.cos y|=2*Real.sin ((x+y)/2)* |Real.sin ((x-y)/2)| := by
  have h : 0≤Real.sin ((x+y)/2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hx.1,hy.1])
      (by linarith [hx.2,hy.2])
  rw [Real.cos_sub_cos,abs_mul,abs_mul,abs_of_nonneg h]
  norm_num

theorem exp_neg_twice_le_one_sub {e : ℝ} (h0 : 0≤e) (h1 : e≤1/2) :
    Real.exp (-2*e)≤1-e := by
  have hp : 0<1-e:=by linarith
  have hh := Real.one_sub_inv_le_log_of_pos hp
  have hx : -2*e≤1-(1-e)⁻¹:=by
    have he : 1-(1-e)⁻¹ = -e/(1-e):=by field_simp [hp.ne']; ring
    rw [he]
    apply (le_div_iff₀ hp).2
    nlinarith
  rw [←Real.exp_log hp]
  exact Real.exp_le_exp.mpr (hx.trans hh)

theorem factor_perturb_upper {v w e : ℝ} (hv : 0≤v) (hw : |w-v|≤e*v) :
    w≤v*Real.exp e := by
  have hh:= (le_abs_self (w-v)).trans hw
  have hexp:=Real.add_one_le_exp e
  have hmul:=mul_le_mul_of_nonneg_left hexp hv
  linarith

theorem factor_perturb_lower {v w e : ℝ} (hv : 0≤v) (he0 : 0≤e) (he1 : e≤1/2)
    (hw : |w-v|≤e*v) :
    v*Real.exp (-2*e)≤w := by
  have hh:= (neg_abs_le (w-v))
  have hmul:=mul_le_mul_of_nonneg_left (exp_neg_twice_le_one_sub he0 he1) hv
  linarith

theorem perturb_sine_errors {n : ℕ} (k : Fin n) {x x' y' a d : ℝ}
    (ha : 0≤a) (hd : 0<d) (hx : x∈Set.Icc (0:ℝ) Real.pi)
    (hX : |x'-x|≤a*Real.pi/(n:ℝ))
    (hY : |y'-chebAngle k|≤a*Real.pi/(n:ℝ))
    (hD : Real.pi*d/(2*(n:ℝ))≤|x-chebAngle k|) :
    |Real.sin ((x'+y')/2)-Real.sin ((x+chebAngle k)/2)|
      ≤ (8*a*perturbEdge k)*Real.sin ((x+chebAngle k)/2) ∧
    abs (|Real.sin ((x'-y')/2)| - |Real.sin ((x-chebAngle k)/2)|) 
      ≤ (8*a*d⁻¹)* |Real.sin ((x-chebAngle k)/2)| := by
  have hn : 0<(n:ℝ):=by exact_mod_cast (show 0<n from Nat.zero_lt_of_lt k.isLt)
  have hdistAdd : |(x'+y')/2-(x+chebAngle k)/2|≤a*Real.pi/(n:ℝ) := by
    have he : (x'+y')/2-(x+chebAngle k)/2=((x'-x)+(y'-chebAngle k))/2:=by ring
    rw [he,abs_div]
    norm_num
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).2
    linarith [abs_add_le (x'-x) (y'-chebAngle k)]
  have hdistSub : |(x'-y')/2-(x-chebAngle k)/2|≤a*Real.pi/(n:ℝ) := by
    have he : (x'-y')/2-(x-chebAngle k)/2=((x'-x)-(y'-chebAngle k))/2:=by ring
    rw [he,abs_div]
    norm_num
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).2
    have hh := abs_sub_le (x'-x) 0 (y'-chebAngle k)
    rw [sub_zero,zero_sub,abs_neg] at hh
    linarith
  have hsum := (Real.abs_sin_sub_sin_le ((x'+y')/2)
      ((x+chebAngle k)/2)).trans hdistAdd
  have hsub := (abs_abs_sub_abs_le_abs_sub (Real.sin ((x'-y')/2))
    (Real.sin ((x-chebAngle k)/2))).trans
    ((Real.abs_sin_sub_sin_le _ _).trans hdistSub)
  have hsmall := mul_le_mul_of_nonneg_right Real.pi_le_four
    (show 0≤a/(n:ℝ) by positivity)
  have hPi : a*Real.pi/(n:ℝ)≤4*a/(n:ℝ):=by
    calc
      _ = Real.pi*(a/(n:ℝ)):=by ring
      _ ≤ 4*(a/(n:ℝ)):=hsmall
      _ = _:=by ring
  constructor
  · refine hsum.trans (hPi.trans ?_)
    let u:=min ((k.val:ℝ)+1) ((n:ℝ)-(k.val:ℝ))
    have hbase := sin_half_sum_ge_edges hx k
    have hEdge:=perturbEdge_nonneg k
    have hmul:=mul_le_mul_of_nonneg_left hbase
      (show 0≤8*a*perturbEdge k by positivity)
    have haux:=mul_le_mul_of_nonneg_left (perturbEdge_min_mul_ge k)
      (show 0≤4*a/(n:ℝ) by positivity)
    calc
      _ = 4*a/(n:ℝ)*1:=by ring
      _ ≤ 4*a/(n:ℝ)*(u*perturbEdge k):=haux
      _ = (8*a*perturbEdge k)*(1/(2*(n:ℝ))*u):=by ring
      _ ≤ _ := hmul
  · refine hsub.trans (hPi.trans ?_)
    have hb:=abs_sin_half_diff_lower hx
      ⟨(chebAngle_pos k).le,(chebAngle_lt_pi k).le⟩
    have hbase : d/(2*(n:ℝ))≤|Real.sin ((x-chebAngle k)/2)| := by
      refine le_trans ?_ hb
      apply (le_div_iff₀ Real.pi_pos).2
      have he : d/(2*(n:ℝ))*Real.pi=Real.pi*d/(2*(n:ℝ)):=by ring
      rw [he]
      exact hD
    have hh := mul_le_mul_of_nonneg_left hbase (show 0≤8*a*d⁻¹ by positivity)
    have he : (8*a*d⁻¹)*(d/(2*(n:ℝ)))=4*a/(n:ℝ):=by
      field_simp [hn.ne',hd.ne']; ring
    rwa [he] at hh

theorem perturb_chord_upper {n : ℕ} (k : Fin n) {x x' y' a d : ℝ}
    (ha : 0≤a) (hd : 0<d) (hx : x∈Set.Icc (0:ℝ) Real.pi)
    (hx' : x'∈Set.Icc (0:ℝ) Real.pi) (hy' : y'∈Set.Icc (0:ℝ) Real.pi)
    (hX : |x'-x|≤a*Real.pi/(n:ℝ))
    (hY : |y'-chebAngle k|≤a*Real.pi/(n:ℝ))
    (hD : Real.pi*d/(2*(n:ℝ))≤|x-chebAngle k|) :
    |Real.cos x'-Real.cos y'| ≤
      |Real.cos x-Real.cos (chebAngle k)| *Real.exp (8*a*(d⁻¹+perturbEdge k)) := by
  let U:=Real.sin ((x+chebAngle k)/2)
  let V:=|Real.sin ((x-chebAngle k)/2)|
  let U':=Real.sin ((x'+y')/2)
  let V':=|Real.sin ((x'-y')/2)|
  have hU0 : 0≤U := Real.sin_nonneg_of_nonneg_of_le_pi
    (by linarith [hx.1,chebAngle_pos k])
    (by linarith [hx.2,chebAngle_lt_pi k])
  have hV0 : 0≤V := abs_nonneg _
  have hU' : 0≤U' := Real.sin_nonneg_of_nonneg_of_le_pi
    (by linarith [hx'.1,hy'.1]) (by linarith [hx'.2,hy'.2])
  have hV' : 0≤V' := abs_nonneg _
  have herr := perturb_sine_errors k ha hd hx hX hY hD
  have hA : U'≤U*Real.exp (8*a*perturbEdge k):=factor_perturb_upper hU0 herr.1
  have hB : V'≤V*Real.exp (8*a*d⁻¹):=factor_perturb_upper hV0 herr.2
  have hm:=mul_le_mul hA hB hV' (by positivity : 0≤U*Real.exp (8*a*perturbEdge k))
  rw [abs_cos_chord hx' hy',abs_cos_chord hx ⟨(chebAngle_pos k).le,(chebAngle_lt_pi k).le⟩]
  change 2*U'*V'≤2*U*V*Real.exp (8*a*(d⁻¹+perturbEdge k))
  have he : 8*a*(d⁻¹+perturbEdge k)=8*a*perturbEdge k+8*a*d⁻¹:=by ring
  rw [he,Real.exp_add]
  nlinarith

theorem perturb_chord_lower {n : ℕ} (k : Fin n) {x x' y' a d : ℝ}
    (ha : 0≤a) (hd : 0<d) (hE : 8*a*perturbEdge k≤1/2) (hI : 8*a*d⁻¹≤1/2)
    (hx : x∈Set.Icc (0:ℝ) Real.pi)
    (hx' : x'∈Set.Icc (0:ℝ) Real.pi) (hy' : y'∈Set.Icc (0:ℝ) Real.pi)
    (hX : |x'-x|≤a*Real.pi/(n:ℝ))
    (hY : |y'-chebAngle k|≤a*Real.pi/(n:ℝ))
    (hD : Real.pi*d/(2*(n:ℝ))≤|x-chebAngle k|) :
    |Real.cos x-Real.cos (chebAngle k)| *Real.exp (-16*a*(d⁻¹+perturbEdge k))
      ≤ |Real.cos x'-Real.cos y'| := by
  let U:=Real.sin ((x+chebAngle k)/2)
  let V:=|Real.sin ((x-chebAngle k)/2)|
  let U':=Real.sin ((x'+y')/2)
  let V':=|Real.sin ((x'-y')/2)|
  have hU0 : 0≤U := Real.sin_nonneg_of_nonneg_of_le_pi
    (by linarith [hx.1,chebAngle_pos k])
    (by linarith [hx.2,chebAngle_lt_pi k])
  have hV0 : 0≤V := abs_nonneg _
  have hU' : 0≤U' := Real.sin_nonneg_of_nonneg_of_le_pi
    (by linarith [hx'.1,hy'.1]) (by linarith [hx'.2,hy'.2])
  have hV' : 0≤V' := abs_nonneg _
  have herr := perturb_sine_errors k ha hd hx hX hY hD
  have hA : U*Real.exp (-2*(8*a*perturbEdge k))≤U' :=
    factor_perturb_lower hU0
      (mul_nonneg (mul_nonneg (by norm_num) ha) (perturbEdge_nonneg k)) hE herr.1
  have hB : V*Real.exp (-2*(8*a*d⁻¹))≤V' :=
    factor_perturb_lower hV0 (by positivity) hI herr.2
  have hm:=mul_le_mul hA hB
    (by positivity : 0≤V*Real.exp (-2*(8*a*d⁻¹))) hU'
  rw [abs_cos_chord hx' hy',abs_cos_chord hx ⟨(chebAngle_pos k).le,(chebAngle_lt_pi k).le⟩]
  change 2*U*V*Real.exp (-16*a*(d⁻¹+perturbEdge k))≤2*U'*V'
  have he : -16*a*(d⁻¹+perturbEdge k) =
      -2*(8*a*perturbEdge k)+ -2*(8*a*d⁻¹):=by ring
  rw [he,Real.exp_add]
  nlinarith

end Erdos1991Cesaro.Uniform
