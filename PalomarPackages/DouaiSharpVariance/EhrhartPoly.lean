module
public import RationalGen

@[expose] public section
namespace DouaiBarycentric
open DouaiStellar DouaiStar Finset Polynomial Classical
variable {D:Type*} [Fintype D] [DecidableEq D]

/-- Ordinary finite lattice point count in kP, expressed as a
coefficient of the shell enumerator times the degree-k geometric sum. -/
theorem ReflexiveHV.dilateCount_poly (P:ReflexiveHV D)
    (G:MatrixFan D) (hG:RefinesGeneral G P.radialFan)
    (hu:∀ A∈G.cones,A.det.natAbs=1) (k:ℕ) :
    (P.dilateCount k:ℤ)=((∑ j∈range (k+1),(X:ℤ[X])^j)*fanPolynomial P G k).coeff k := by
  classical
  rw [P.dilateCount_eq_bounded G hG hu k,fanPolynomial_expand,mul_sum]
  rw [←Polynomial.lcoeff_apply,map_sum]
  simp only [Polynomial.lcoeff_apply]
  have h:∀ c:FinWeights G k,
    ((∑ j∈range (k+1),(X:ℤ[X])^j) *
      (if Admissible G (fun r=>(c r:ℕ)) then X^(weightedHeight P G (fun r=>(c r:ℕ))) else 0)).coeff k
      = if Admissible G (fun r=>(c r:ℕ)) ∧ weightedHeight P G (fun r=>(c r:ℕ))≤k then (1:ℤ) else 0 := by
    intro c
    by_cases hc:Admissible G (fun r=>(c r:ℕ))
    · let m:=weightedHeight P G (fun r=>(c r:ℕ))
      rw [ite_eq_left hc]
      change ((∑ j∈range (k+1),(X:ℤ[X])^j)*X^m).coeff k=if Admissible G (fun r=>(c r:ℕ)) ∧ m≤k then 1 else 0
      simp only [hc,true_and]
      rw [sum_mul,←Polynomial.lcoeff_apply,map_sum]
      simp only [Polynomial.lcoeff_apply,←pow_add,coeff_X_pow]
      change (∑ j∈range (k+1),if k=j+m then (1:ℤ) else 0)=if m≤k then 1 else 0
      by_cases hm:m≤k
      · rw [ite_eq_left hm,sum_eq_single (k-m)]
        · simp [Nat.sub_add_cancel hm]
        · intro j _ hj
          apply ite_eq_right
          omega
        · intro hn
          have hh:k-m∈range (k+1):=mem_range.mpr (by omega)
          exact (hn hh).elim
      · rw [ite_eq_right hm]
        apply sum_eq_zero
        intro j hj
        apply ite_eq_right
        omega
    · simp [hc]
  simp_rw [h]
  rw [sum_boole,Nat.card_eq_fintype_card,Fintype.card_subtype]

/-- Ordinary finite generating polynomial of actual lattice counts,
truncated after k. -/
noncomputable def dilatePoly (P:ReflexiveHV D) (k:ℕ) : ℤ[X] :=
  ∑ j∈range (k+1),C (P.dilateCount j:ℤ)*X^j

noncomputable def shellPoly (P:ReflexiveHV D) (k:ℕ) : ℤ[X] :=
  ∑ j∈range (k+1),C (P.heightCount j:ℤ)*X^j

theorem dilatePoly_coeff (P:ReflexiveHV D) (k j:ℕ) (hj:j≤k) :
    (dilatePoly P k).coeff j=(P.dilateCount j:ℤ) := by
  unfold dilatePoly
  rw [←Polynomial.lcoeff_apply,map_sum]
  simp only [Polynomial.lcoeff_apply,coeff_C_mul,coeff_X_pow]
  rw [sum_eq_single j]
  · simp
  · intro i hi hne
    simp [Ne.symm hne]
  · intro hn
    exact (hn (mem_range.mpr (by omega))).elim

theorem shellPoly_coeff (P:ReflexiveHV D) (k j:ℕ) (hj:j≤k) :
    (shellPoly P k).coeff j=(P.heightCount j:ℤ) := by
  unfold shellPoly
  rw [←Polynomial.lcoeff_apply,map_sum]
  simp only [Polynomial.lcoeff_apply,coeff_C_mul,coeff_X_pow]
  rw [sum_eq_single j]
  · simp
  · intro i hi hne
    simp [Ne.symm hne]
  · intro hn
    exact (hn (mem_range.mpr (by omega))).elim

theorem same_coeff_mul_left (a b c:ℤ[X]) (k:ℕ)
    (h:∀ j≤k,a.coeff j=b.coeff j) :
    (c*a).coeff k=(c*b).coeff k := by
  rw [Polynomial.coeff_mul,Polynomial.coeff_mul]
  apply sum_congr rfl
  intro ij hij
  have hs:=Finset.mem_antidiagonal.mp hij
  rw [h ij.2 (by omega)]

theorem same_coeff_mul_right (a b c:ℤ[X]) (k:ℕ)
    (h:∀ j≤k,a.coeff j=b.coeff j) :
    (a*c).coeff k=(b*c).coeff k := by
  rw [mul_comm a c,mul_comm b c]
  exact same_coeff_mul_left a b c k h

/-- Truncations at different cutoffs agree in all overlapping
coefficients, proved from genuine lattice height shells. -/
theorem fanPolynomial_agree (P:ReflexiveHV D) (G:MatrixFan D)
    (hG:RefinesGeneral G P.radialFan) (hu:∀ A∈G.cones,A.det.natAbs=1)
    (k m:ℕ) : ∀ j≤min k m,(fanPolynomial P G k).coeff j=(fanPolynomial P G m).coeff j := by
  intro j hj
  rw [←P.heightCount_fanPolynomial_of_le G hG hu k j (by omega),
      ←P.heightCount_fanPolynomial_of_le G hG hu m j (by omega)]

theorem geomPoly_coeff (k j:ℕ) (hj:j≤k) :
    (∑ i∈range (k+1),(X:ℤ[X])^i).coeff j=1 := by
  rw [←Polynomial.lcoeff_apply,map_sum]
  simp only [Polynomial.lcoeff_apply,coeff_X_pow]
  rw [sum_eq_single j]
  · simp
  · intro i hi hne
    simp [Ne.symm hne]
  · intro hn
    exact (hn (mem_range.mpr (by omega))).elim

theorem dilatePoly_agree_fan (P:ReflexiveHV D) (G:MatrixFan D)
    (hG:RefinesGeneral G P.radialFan) (hu:∀ A∈G.cones,A.det.natAbs=1)
    (k:ℕ) : ∀ j≤k,(dilatePoly P k).coeff j=
      ((∑ i∈range (k+1),(X:ℤ[X])^i)*fanPolynomial P G k).coeff j := by
  intro j hj
  rw [dilatePoly_coeff P k j hj,P.dilateCount_poly G hG hu j]
  calc
    _ = ((∑ i∈range (k+1),(X:ℤ[X])^i)*fanPolynomial P G j).coeff j :=
      same_coeff_mul_right _ _ _ j (fun i hi=>by
        rw [geomPoly_coeff j i hi,geomPoly_coeff k i (by omega)])
    _ = _ := same_coeff_mul_left _ _ _ j
      (fun i hi=>fanPolynomial_agree P G hG hu j k i (by omega))

/-- Multiplying the ordinary Ehrhart count truncation by 1−X gives
the height enumerator to every available degree. -/
theorem one_sub_mul_dilatePoly (P:ReflexiveHV D) (G:MatrixFan D)
    (hG:RefinesGeneral G P.radialFan) (hu:∀ A∈G.cones,A.det.natAbs=1)
    (k:ℕ) : ∀ j≤k,((1-X)*dilatePoly P k).coeff j=(fanPolynomial P G k).coeff j := by
  intro j hj
  have he:=same_coeff_mul_left (dilatePoly P k)
    ((∑ i∈range (k+1),(X:ℤ[X])^i)*fanPolynomial P G k) (1-X) j
    (fun i hi=>dilatePoly_agree_fan P G hG hu k i (by omega))
  rw [he,←mul_assoc]
  have hg:=geom_sum_mul_neg (X:ℤ[X]) (k+1)
  rw [mul_comm] at hg
  rw [hg,sub_mul,one_mul,Polynomial.coeff_sub,coeff_X_pow_mul',ite_eq_right (by omega : ¬k+1≤j),sub_zero]

#print axioms ReflexiveHV.dilateCount_poly
#print axioms one_sub_mul_dilatePoly
end DouaiBarycentric


