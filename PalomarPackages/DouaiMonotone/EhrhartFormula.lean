module
public import EhrhartPoly

@[expose] public section
namespace DouaiBarycentric
open DouaiStellar DouaiStar Finset Polynomial Classical
variable {D:Type*} [Fintype D] [DecidableEq D]

/-- Exact defining generating-series property of the Ehrhart
numerator of a d-dimensional lattice polytope: its coefficients are
those of (1−X)^(d+1) times the full ordinary lattice count series.
This predicate uses actual lattice counts only and no fan relation. -/
def IsEhrhartNumerator (P:ReflexiveHV D) (H:ℤ[X]) : Prop :=
  ∀ k:ℕ,H.coeff k=((1-X)^(Fintype.card D+1)*dilatePoly P k).coeff k

theorem ehrhartNumerator_unique (P:ReflexiveHV D) {H K:ℤ[X]}
    (hH:IsEhrhartNumerator P H) (hK:IsEhrhartNumerator P K) : H=K := by
  ext k
  rw [hH k,hK k]

theorem ehrhartNumerator_truncation (P:ReflexiveHV D) {H:ℤ[X]}
    (hH:IsEhrhartNumerator P H) (k:ℕ) :
    ∀ j≤k,H.coeff j=((1-X)^(Fintype.card D+1)*dilatePoly P k).coeff j := by
  intro j hj
  rw [hH j]
  apply same_coeff_mul_left
  intro i hi
  rw [dilatePoly_coeff P j i hi,dilatePoly_coeff P k i (by omega)]

theorem ehrhartNumerator_fan_truncation (P:ReflexiveHV D) {H:ℤ[X]}
    (hH:IsEhrhartNumerator P H) (G:MatrixFan D) (hG:RefinesGeneral G P.radialFan)
    (hu:∀ A∈G.cones,A.det.natAbs=1) (k:ℕ) :
    ∀ j≤k,H.coeff j=((1-X)^(Fintype.card D)*fanPolynomial P G k).coeff j := by
  intro j hj
  rw [ehrhartNumerator_truncation P hH k j hj,pow_succ,mul_assoc]
  apply same_coeff_mul_left
  intro i hi
  exact one_sub_mul_dilatePoly P G hG hu k i (by omega)

/-- Exact Ehrhart rational formula, with all denominators cleared:
the input numerator is characterized solely by actual lattice
point enumeration. The fan formula is a theorem, never an axiom. -/
theorem ehrhartNumerator_fan_formula (P:ReflexiveHV D) {H:ℤ[X]}
    (hH:IsEhrhartNumerator P H) (G:MatrixFan D) (hG:RefinesGeneral G P.radialFan)
    (hu:∀ A∈G.cones,A.det.natAbs=1) :
    fanDen P G * H=(1-X)^(Fintype.card D)*fanNum P G := by
  ext k
  calc
    _=(fanDen P G*((1-X)^(Fintype.card D)*fanPolynomial P G k)).coeff k :=
      same_coeff_mul_left _ _ _ k (ehrhartNumerator_fan_truncation P hH G hG hu k)
    _=((1-X)^(Fintype.card D)*(fanDen P G*fanPolynomial P G k)).coeff k := by ring_nf
    _ = _ := same_coeff_mul_left _ _ _ k
      (fun j hj=>coeff_eq_of_Xpow_dvd_sub k j hj (fan_clear_truncation P G k))

/-- Every finite integral reflexive H/V polytope has such a
unimodular fan for the rational identity, which was constructed and
proved rather than presumed. -/
theorem ehrhartNumerator_exists_fan_formula (P:ReflexiveHV D) {H:ℤ[X]}
    (hH:IsEhrhartNumerator P H) :
    ∃ G:MatrixFan D,(∀ A∈G.cones,A.det.natAbs=1) ∧ RefinesGeneral G P.radialFan ∧
      fanDen P G * H=(1-X)^(Fintype.card D)*fanNum P G := by
  obtain ⟨G,hu,hG⟩:=P.exists_smooth_radial_refinement
  exact ⟨G,hu,hG,ehrhartNumerator_fan_formula P hH G hG hu⟩

#print axioms ehrhartNumerator_fan_formula
#print axioms ehrhartNumerator_exists_fan_formula
end DouaiBarycentric


