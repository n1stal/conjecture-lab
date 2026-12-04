import Mathlib.Basic.Real.Basic
import Mathlib.Data.Rat.Cast.CharZero

/-! Exact arithmetic only, with rational decisions and elementary ordered-field lemmas. -/
namespace EcclesDimensionFree.JoinArithmetic
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedTactic false
private theorem rat_lt {a b : ℚ} (h : a<b) : (a:ℝ)<(b:ℝ) := Real.ratCast_lt.mpr h
theorem rootcap_pos : 0<(1/16:ℝ) := by
  exact div_pos one_pos (Nat.cast_pos.mpr (by decide : 0<(16:ℕ)))
theorem rootcap_nonneg : 0≤(1/16:ℝ) := rootcap_pos.le
theorem gap_pos : 0<(1/10000:ℝ) := by
  exact div_pos one_pos (Nat.cast_pos.mpr (by decide : 0<(10000:ℕ)))
private theorem coeffR : (5/12:ℝ)+2*(1/10000)≤417/1000 := le_of_lt (by
  simpa using rat_lt (show (5/12:ℚ)+2*(1/10000)<417/1000 by decide +kernel))
private theorem coeffQ : (1:ℝ)+4*(417/1000)≤3 := le_of_lt (by
  simpa using rat_lt (show (1:ℚ)+4*(417/1000)<3 by decide +kernel))
private theorem coeffBranch : (468/1000:ℝ)+468/1000+(1/16+1/10000)≤1 := le_of_lt (by
  simpa using rat_lt (show (468/1000:ℚ)+468/1000+(1/16+1/10000)<1 by decide +kernel))
private theorem coeffRestricted : (1/20:ℝ)+417/1000≤468/1000 := le_of_lt (by
  simpa using rat_lt (show (1/20:ℚ)+417/1000<468/1000 by decide +kernel))
private theorem coeffContradiction : (3:ℝ)*4*(1/10000)≤(1/20)*(1/20) := le_of_lt (by
  simpa using rat_lt (show (3:ℚ)*4*(1/10000)<(1/20)*(1/20) by decide +kernel))

theorem weight_gap {c w w' m f:ℝ} (hf:0≤f) (h:w+f=w'+m) :
    c-w'≤c+m-w := by
  have hw : w≤w'+m := by rw [←h]; exact le_add_of_nonneg_right hf
  apply le_sub_iff_add_le.mpr
  calc
    c-w'+w≤c-w'+(w'+m) := add_le_add le_rfl hw
    _=c+m := by rw [←add_assoc,sub_add_cancel]

theorem boundR {m δ r:ℝ} (hm:0≤m) (hδ:δ<(1/10000:ℝ)*m)
    (hr:r≤(5/12:ℝ)*m+2*δ) : r≤(417/1000:ℝ)*m := by
  calc
    r≤(5/12:ℝ)*m+2*δ := hr
    _≤(5/12:ℝ)*m+2*((1/10000:ℝ)*m) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_of_lt hδ) zero_le_two)
    _=((5/12:ℝ)+2*(1/10000))*m := by rw [add_mul,mul_assoc]
    _≤(417/1000:ℝ)*m := mul_le_mul_of_nonneg_right coeffR hm

theorem boundQ {m δ q:ℝ} (hm:0≤m) (hδ:δ<(1/10000:ℝ)*m)
    (hq:q≤m+4*((5/12:ℝ)*m+2*δ)) : q≤3*m := by
  calc
    q≤m+4*((5/12:ℝ)*m+2*δ) := hq
    _≤m+4*((417/1000:ℝ)*m) := add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (boundR hm hδ le_rfl) (by exact Nat.cast_nonneg (4:ℕ)))
    _=(1+4*(417/1000:ℝ))*m := by rw [add_mul,one_mul,mul_assoc]
    _≤3*m := mul_le_mul_of_nonneg_right coeffQ hm

theorem branchLower {m δ a b u:ℝ} (hm:0≤m) (hδ:δ<(1/10000:ℝ)*m)
    (hu:u≤δ) (hsum:a+b+u=m) (hdiff:b-a≤(1/16:ℝ)*m) :
    (468/1000:ℝ)*m≤a := by
  have hb : b≤a+(1/16:ℝ)*m := by
    simpa only [add_comm] using sub_le_iff_le_add.mp hdiff
  have hu' := hu.trans (le_of_lt hδ)
  have hbound : m≤a+a+((1/16:ℝ)*m+(1/10000:ℝ)*m) := by
    calc
      m=a+b+u := hsum.symm
      _≤a+(a+(1/16:ℝ)*m)+(1/10000:ℝ)*m := add_le_add (add_le_add le_rfl hb) hu'
      _=a+a+((1/16:ℝ)*m+(1/10000:ℝ)*m) := by simp only [add_assoc]
  have hleft : (468/1000:ℝ)*m+(468/1000:ℝ)*m+((1/16:ℝ)*m+(1/10000:ℝ)*m)≤m := by
    calc
      _=((468/1000:ℝ)+468/1000+(1/16+1/10000))*m := by simp only [add_mul]
      _≤1*m := mul_le_mul_of_nonneg_right coeffBranch hm
      _=m := one_mul _
  have hh : (468/1000:ℝ)*m+(468/1000:ℝ)*m≤a+a :=
    le_of_add_le_add_right (hleft.trans hbound)
  by_contra h
  have hlt : a<(468/1000:ℝ)*m := lt_of_not_ge h
  exact (not_lt_of_ge hh) (add_lt_add hlt hlt)

private theorem twentieth (m:ℝ) : m/20=(1/20:ℝ)*m := by
  rw [div_eq_mul_inv,one_div,mul_comm]

theorem restrictedLower {m a x r:ℝ} (hm:0≤m)
    (ha:(468/1000:ℝ)*m≤a) (hr:r≤(417/1000:ℝ)*m) (h:a≤x+r) :
    m/20≤x := by
  have hh : m/20+r≤(468/1000:ℝ)*m := by
    calc
      _=(1/20:ℝ)*m+r := by rw [twentieth]
      _≤(1/20:ℝ)*m+(417/1000:ℝ)*m := add_le_add le_rfl hr
      _=((1/20:ℝ)+417/1000)*m := by rw [add_mul]
      _≤(468/1000:ℝ)*m := mul_le_mul_of_nonneg_right coeffRestricted hm
  exact le_of_add_le_add_right (hh.trans (ha.trans h))

theorem impossible {m δ x y q o:ℝ} (hm:0<m) (hδ:δ<(1/10000:ℝ)*m)
    (hx:m/20≤x) (hy:m/20≤y) (ho:0≤o)
    (hq:q≤3*m) (hov:o≤4*δ) (hxy:x*y≤q*o) : False := by
  have hd : 0≤m/20 := div_nonneg hm.le (by exact Nat.cast_nonneg (20:ℕ))
  have hx0 := hd.trans hx
  have hlow : (m/20)*(m/20)≤x*y := mul_le_mul hx hy hd hx0
  have h3 : 0<3*m := mul_pos (by exact Nat.cast_pos.mpr (by decide : 0<(3:ℕ))) hm
  have h4 : 0<(4:ℝ) := Nat.cast_pos.mpr (by decide : 0<(4:ℕ))
  have hup : q*o≤(3*m)*(4*δ) :=
    (mul_le_mul_of_nonneg_right hq ho).trans (mul_le_mul_of_nonneg_left hov h3.le)
  have hlt : (3*m)*(4*δ)<(3*m)*(4*((1/10000:ℝ)*m)) :=
    mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hδ h4) h3
  have hlast : (3*m)*(4*((1/10000:ℝ)*m))≤(m/20)*(m/20) := by
    calc
      _=((3:ℝ)*4*(1/10000))*(m*m) := by simp only [mul_assoc,mul_left_comm,mul_comm]
      _≤((1/20:ℝ)*(1/20))*(m*m) :=
        mul_le_mul_of_nonneg_right coeffContradiction (mul_nonneg hm.le hm.le)
      _=(m/20)*(m/20) := by rw [twentieth m]; simp only [one_mul,mul_assoc,mul_left_comm,mul_comm]
  exact (lt_irrefl _) (lt_of_le_of_lt (hlow.trans (hxy.trans hup)) (lt_of_lt_of_le hlt hlast))

theorem finalWeight {w c m:ℝ} (h:(1/10000:ℝ)*m≤c+m-w) :
    w≤c+(1-1/10000:ℝ)*m := by
  have hh : w+(1/10000:ℝ)*m≤c+m := by simpa only [add_comm] using le_sub_iff_add_le.mp h
  calc
    w≤c+m-(1/10000:ℝ)*m := le_sub_iff_add_le.mpr hh
    _=c+(1-1/10000:ℝ)*m := by rw [sub_mul,one_mul,←add_sub_assoc]

#print axioms impossible
#print axioms finalWeight
end EcclesDimensionFree.JoinArithmetic
