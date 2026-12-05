module
public import UniCesaroPhasePacking
public import Mathlib.Algebra.Field.GeomSum
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section
noncomputable section
namespace Erdos1991Cesaro.Uniform
open Finset Set Real
open scoped BigOperators Classical
set_option maxHeartbeats 500000

lemma dyadic_cap_bound {δ d:ℝ}(hδ:0<δ)(j:ℕ)
    (hd:(2:ℝ)^j*δ≤d):distCap δ d≤1/(2:ℝ)^j:=by
  have hp:0<(2:ℝ)^j:=by positivity
  have hp1:1≤(2:ℝ)^j:=one_le_pow₀ (by norm_num)
  have hD:0<d:=lt_of_lt_of_le (mul_pos hp hδ) hd
  unfold distCap
  split_ifs with h
  · have hh: (2:ℝ)^j*δ≤δ:=hd.trans h
    have he: (2:ℝ)^j≤1:=by
      exact le_of_mul_le_mul_right (by simpa only [one_mul] using hh) hδ
    rw [le_div_iff₀ hp,one_mul]
    exact he
  · apply (div_le_div_iff₀ hD hp).mpr
    simpa only [one_mul,mul_one,mul_comm] using hd

lemma capGeom_half (J:ℕ):(∑j∈range J,(1/2:ℝ)^j)≤2:=by
  rw [geom_sum_eq (show (1/2:ℝ)≠1 by norm_num)]
  have hp:0≤(1/2:ℝ)^J:=by positivity
  have he:((1/2:ℝ)^J-1)/(1/2-1)=2-2*(1/2:ℝ)^J:=by ring
  rw [he]
  linarith

lemma capGeom_quarter (J:ℕ):(∑j∈range J,(1/4:ℝ)^j)≤2:=by
  refine (Finset.sum_le_sum (fun j _=>pow_le_pow_left₀ (by norm_num:0≤(1/4:ℝ))
    (by norm_num: (1/4:ℝ)≤1/2) j)).trans (capGeom_half J)

/-- Square-integrable bounded reciprocal cap on a spacing-separated
sample. Dyadic annuli give a uniform bound even when the sample contains
the exact center of a singularity. -/
theorem separated_cap_square_range {ι:Type*}(S:Finset ι)(x:ι→ℝ)
    {h δ c:ℝ}(hh:0<h)(hδ:0<δ)(hs:separatedOn S x h)
    (J:ℕ)(hx:∀i∈S,|x i-c|≤(2:ℝ)^J*δ):
    (∑i∈S,distCap δ |x i-c|^2)≤
      2*δ/h+2+∑j∈range J,(2*(2:ℝ)^(j+1)*δ/h+2)/(2:ℝ)^(2*j):=by
  classical
  induction J generalizing S with
  | zero =>
    have hx':∀i∈S,|x i-c|≤δ:=by simpa using hx
    simp only [range_zero,sum_empty,add_zero]
    calc
      _≤∑i∈S,(1:ℝ):=Finset.sum_le_sum (fun i hi=>by
        have hn:=distCap_nonneg hδ.le (abs_nonneg (x i-c))
        have hm:=distCap_le_one hδ.le (abs_nonneg (x i-c))
        simpa using pow_le_pow_left₀ hn hm 2)
      _=(S.card:ℝ):=by simp
      _≤_:=separated_card_ball S x hh hδ.le hs hx'
  | succ J ih =>
    let A:=S.filter (fun i=>|x i-c|≤(2:ℝ)^J*δ)
    let B:=S.filter (fun i=>¬ |x i-c|≤(2:ℝ)^J*δ)
    have hA:=ih A (separatedOn_subset hs (Finset.filter_subset _ _))
      (fun i hi=>(Finset.mem_filter.mp hi).2)
    have hBcard: (B.card:ℝ)≤2*(2:ℝ)^(J+1)*δ/h+2:=by
      have hc:=separated_card_ball B x hh
        (c:=c) (r:=(2:ℝ)^(J+1)*δ) (by positivity)
        (separatedOn_subset hs (Finset.filter_subset _ _))
        (fun i hi=>hx i (Finset.mem_filter.mp hi).1)
      exact hc.trans_eq (by ring)
    have hB:(∑i∈B,distCap δ |x i-c|^2)≤
        (2*(2:ℝ)^(J+1)*δ/h+2)/(2:ℝ)^(2*J):=by
      calc
        _≤∑i∈B,1/(2:ℝ)^(2*J):=by
          apply Finset.sum_le_sum
          intro i hi
          have he: (2:ℝ)^J*δ≤|x i-c|:=le_of_not_ge (Finset.mem_filter.mp hi).2
          have h:=pow_le_pow_left₀ (distCap_nonneg hδ.le (abs_nonneg _))
            (dyadic_cap_bound hδ J he) 2
          rw [div_pow,one_pow,←pow_mul,mul_comm J] at h
          exact h
        _=(B.card:ℝ)/(2:ℝ)^(2*J):=by simp [div_eq_mul_inv,nsmul_eq_mul]
        _≤_:=div_le_div_of_nonneg_right hBcard (by positivity)
    have he:(∑i∈S,distCap δ |x i-c|^2)=
        (∑i∈A,distCap δ |x i-c|^2)+(∑i∈B,distCap δ |x i-c|^2):=by
      symm
      exact Finset.sum_filter_add_sum_filter_not S _ _
    rw [he,Finset.sum_range_succ]
    linarith

theorem separated_cap_square {ι:Type*}(S:Finset ι)(x:ι→ℝ)
    {h δ c:ℝ}(hh:0<h)(hδ:0<δ)(hs:separatedOn S x h):
    (∑i∈S,distCap δ |x i-c|^2)≤10*δ/h+6:=by
  classical
  obtain ⟨J,hJ⟩:=exists_nat_gt ((∑i∈S,|x i-c|)/δ)
  have hPow:(J:ℝ)≤(2:ℝ)^J:=by
    exact_mod_cast (Nat.lt_two_pow_self (n:=J)).le
  have hx:∀i∈S,|x i-c|≤(2:ℝ)^J*δ:=by
    intro i hi
    have he:=Finset.single_le_sum (fun j _=>abs_nonneg (x j-c)) hi
    exact he.trans (((div_lt_iff₀ hδ).mp hJ).le.trans
      (mul_le_mul_of_nonneg_right hPow hδ.le))
  have hbound:=separated_cap_square_range S x hh hδ hs J hx
  have he:∀j:ℕ,(2*(2:ℝ)^(j+1)*δ/h+2)/(2:ℝ)^(2*j)=
      (4*δ/h)*(1/2:ℝ)^j+2*(1/4:ℝ)^j:=by
    intro j
    have h2:(2:ℝ)^j≠0:=by positivity
    have h4:(4:ℝ)^j=((2:ℝ)^j)^2:=by
      rw [←pow_mul,mul_comm j,pow_mul]
      norm_num
    have hpow:(2:ℝ)^(2*j)=((2:ℝ)^j)^2:=by rw [mul_comm 2 j,pow_mul]
    rw [pow_succ,hpow,div_pow,div_pow,one_pow,h4]
    field_simp [hh.ne',h2] <;> ring
  simp_rw [he] at hbound
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum] at hbound
  have h1:=mul_le_mul_of_nonneg_left (capGeom_half J) (show 0≤4*δ/h by positivity)
  have h2:=mul_le_mul_of_nonneg_left (capGeom_quarter J) (show 0≤(2:ℝ) by norm_num)
  calc
    _≤2*δ/h+2+(4*δ/h*(∑j∈range J,(1/2:ℝ)^j)+
        2*(∑j∈range J,(1/4:ℝ)^j)):=hbound
    _≤2*δ/h+2+(4*δ/h*2+2*2):=add_le_add le_rfl (add_le_add h1 h2)
    _=10*δ/h+6:=by ring

/-- Cauchy-Schwarz yields the linear cap bound on any finite subcell. -/
theorem separated_cap_sum {ι:Type*}(S:Finset ι)(x:ι→ℝ)
    {h δ c:ℝ}(hh:0<h)(hδ:0<δ)(hs:separatedOn S x h):
    (∑i∈S,distCap δ |x i-c|)≤
      Real.sqrt (S.card:ℝ)*Real.sqrt (10*δ/h+6):=by
  have h:=Real.sum_mul_le_sqrt_mul_sqrt S (fun _=>(1:ℝ))
    (fun i=>distCap δ |x i-c|)
  simp only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (separated_cap_square S x hh hδ hs)) (Real.sqrt_nonneg _))

#print axioms separated_cap_square
#print axioms separated_cap_sum
end Erdos1991Cesaro.Uniform
