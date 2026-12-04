module
public import FPIGlobal
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section
namespace A38FPI
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1000
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
noncomputable section

/-- Endpoint of the connected target path. Its sine and cosine are exact
rational Pythagorean coordinates; this avoids any approximated angle. -/
def alphaStar : ℝ := Real.arccos (928711/1071289:ℝ)
theorem star_cos : Real.cos alphaStar=928711/1071289:=by
  unfold alphaStar
  apply Real.cos_arccos <;> norm_num
theorem star_nonneg : 0≤alphaStar:=Real.arccos_nonneg _
theorem star_le_pi : alphaStar≤Real.pi:=Real.arccos_le_pi _
theorem star_pos : 0<alphaStar:=by
  by_contra! h
  have hzero:alphaStar=0:=le_antisymm h star_nonneg
  have hc:=star_cos
  rw [hzero,Real.cos_zero] at hc
  norm_num at hc
theorem star_lt_pi : alphaStar<Real.pi/6 := by
  have hh:alphaStar≤Real.pi/2:=by
    apply Real.arccos_le_pi_div_two.mpr
    norm_num
  by_contra! h
  have hc:=Real.cos_le_cos_of_nonneg_of_le_pi
    (show 0≤Real.pi/3 by positivity) (show 2*alphaStar≤Real.pi by linarith)
    (show Real.pi/3≤2*alphaStar by linarith)
  rw [Real.cos_pi_div_three,cos_double,star_cos] at hc
  norm_num at hc
theorem star_sin : Real.sin alphaStar=534000/1071289:=by
  have hp:0<Real.sin alphaStar:=
    Real.sin_pos_of_pos_of_lt_pi star_pos (by linarith [star_lt_pi,Real.pi_pos])
  have h:=Real.sin_sq_add_cos_sq alphaStar
  rw [star_cos] at h
  have he:Real.sin alphaStar^2=(534000/1071289:ℝ)^2:=by
    norm_num at h ⊢
    linarith
  have hz:(Real.sin alphaStar-(534000/1071289))*
      (Real.sin alphaStar+(534000/1071289))=0:=by linear_combination he
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (by positivity))

def targetDen : ℤ := 1619371602570492876653104726074972666617929
def anum : ℤ := 1619348730390548739480755322699225025122000
def bnum : ℤ := 685259065779284046900294049669270016748000
def dnum : ℤ := 1364927936752672802751311262703654016748000
theorem targetDen_pos : 0<targetDen:=by decide

theorem A_star : A alphaStar=(anum:ℝ)/(targetDen:ℝ) := by
  unfold A
  rw [Real.sin_three_mul,star_sin]
  norm_num [anum,targetDen]
theorem b_star : b alphaStar=(bnum:ℝ)/(targetDen:ℝ) := by
  rw [b_formula,star_sin,star_cos]
  norm_num [bnum,targetDen]
theorem d_star : d alphaStar=(dnum:ℝ)/(targetDen:ℝ) := by
  rw [d_formula,star_sin,star_cos]
  norm_num [dnum,targetDen]
theorem b_star_pos : 0<b alphaStar:=by rw [b_star];norm_num [bnum,targetDen]

def roundedA : ℤ := anum*Q/targetDen
def roundedB : ℤ := bnum*Q/targetDen
def roundedD : ℤ := dnum*Q/targetDen

theorem target_round_error (n:ℤ) :
    |val (n*Q/targetDen)-(n:ℝ)/(targetDen:ℝ)|≤1/(Q:ℝ) := by
  have h:=val_ediv_error (n*Q) targetDen targetDen_pos
  have he:((n*Q:ℤ):ℝ)/(targetDen:ℝ)/(Q:ℝ)=(n:ℝ)/(targetDen:ℝ):=by
    push_cast
    have hd:(targetDen:ℝ)≠0:=by exact_mod_cast targetDen_pos.ne'
    field_simp [hd,Qr_pos.ne'] <;> ring
  rw [he] at h
  exact h
theorem roundedA_error : |val roundedA-A alphaStar|≤1/(Q:ℝ) := by
  rw [A_star,roundedA]
  exact target_round_error _
theorem roundedB_error : |val roundedB-b alphaStar|≤1/(Q:ℝ) := by
  rw [b_star,roundedB]
  exact target_round_error _
theorem roundedD_error : |val roundedD-d alphaStar|≤1/(Q:ℝ) := by
  rw [d_star,roundedD]
  exact target_round_error _

#print axioms star_lt_pi
#print axioms A_star
#print axioms b_star
#print axioms d_star
end
end A38FPI
