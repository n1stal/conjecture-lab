module

public import Socle23

@[expose] public section


namespace AbdallahMcDaniel
open MvPolynomial Finset
open scoped BigOperators

lemma symEquiv_monomial (a : Fin 3 →₀ ℕ) (r : ℚ) :
    symEquiv (MvPolynomial.monomial a r) = r • (∏ i, E i^(a i)) := by
  change MvPolynomial.aeval E (MvPolynomial.monomial a r) = _
  rw [MvPolynomial.aeval_monomial,Finsupp.prod_fintype]
  · exact (Algebra.smul_def r _).symm
  · intro i; exact pow_zero _

lemma symEquiv_monomial_hom (a : Fin 3 →₀ ℕ) (r : ℚ) :
    ((symEquiv (MvPolynomial.monomial a r)).1 : Ambient).IsHomogeneous (weight a) := by
  rw [symEquiv_monomial]
  change (r • (∏ i, (E i).1^(a i)) : Ambient).IsHomogeneous (weight a)
  have h : (∏ i, (E i).1^(a i) : Ambient).IsHomogeneous (weight a) := by
    unfold weight
    exact IsHomogeneous.prod _ _ _ (fun i _ => (E_hom i).pow (a i))
  exact (homogeneousSubmodule _ _ _).smul_mem r h

lemma quotient_symEquiv_monomial (a : Fin 3 →₀ ℕ) (r : ℚ) :
    Ideal.Quotient.mk I (symEquiv (MvPolynomial.monomial a r)) = r • elemMon a := by
  rw [symEquiv_monomial]
  change (Ideal.Quotient.mkₐ ℚ I) _=_
  rw [map_smul,map_prod]
  simp [elemMon,e,map_pow]

lemma sourceGrade_le_degreeSpace (k : ℕ) : sourceGrade k≤degreeSpace k := by
  intro z hz
  obtain ⟨p,hp,rfl⟩:=(mem_sourceGrade _ _).mp hz
  let q := symEquiv.symm p
  have hq : p=∑ a∈q.support, symEquiv (MvPolynomial.monomial a (q.coeff a)) := by
    rw [←map_sum,MvPolynomial.support_sum_monomial_coeff]
    exact (symEquiv.apply_symm_apply p).symm
  have hpoly : p.1 = ∑ a∈q.support, if k=weight a then
      (symEquiv (MvPolynomial.monomial a (q.coeff a))).1 else 0 := by
    have h := congrArg Subtype.val hq
    change p.1= (MvPolynomial.symmetricSubalgebra (Fin 3) ℚ).val (∑ a∈q.support,_) at h
    rw [map_sum] at h
    calc
      p.1 = MvPolynomial.homogeneousComponent k p.1 := (MvPolynomial.homogeneousComponent_eq_self hp).symm
      _ = MvPolynomial.homogeneousComponent k (∑ a∈q.support, (symEquiv (MvPolynomial.monomial a (q.coeff a))).1) := congrArg _ h
      _ = ∑ a∈q.support, MvPolynomial.homogeneousComponent k (symEquiv (MvPolynomial.monomial a (q.coeff a))).1 := by rw [map_sum]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro a ha
        exact MvPolynomial.homogeneousComponent_of_mem (symEquiv_monomial_hom a _)
  have hsym : p=∑ a∈q.support, if k=weight a then
      symEquiv (MvPolynomial.monomial a (q.coeff a)) else 0 := by
    apply Subtype.ext
    rw [hpoly]
    change _ = (MvPolynomial.symmetricSubalgebra (Fin 3) ℚ).val (∑ a∈q.support,_)
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro a ha
    split_ifs <;> rfl
  rw [hsym,map_sum]
  apply (degreeSpace k).sum_mem
  intro a ha
  split_ifs with hk
  · rw [quotient_symEquiv_monomial]
    apply (degreeSpace k).smul_mem
    rw [hk]
    exact mon_mem a
  · rw [map_zero]
    exact (degreeSpace k).zero_mem

lemma degreeSpace_le_sourceGrade (k : ℕ) : degreeSpace k≤sourceGrade k := by
  apply Submodule.span_le.mpr
  rintro z ⟨a,ha,rfl⟩
  apply (mem_sourceGrade _ _).mpr
  refine ⟨∏ i, E i^(a i),?_,?_⟩
  · change (∏ i, (E i).1^(a i):Ambient).IsHomogeneous k
    rw [←ha]
    exact IsHomogeneous.prod _ _ _ (fun i _ => (E_hom i).pow (a i))
  · simp [elemMon,e,map_prod,map_pow]

theorem sourceGrade_eq_degreeSpace (k : ℕ) : sourceGrade k=degreeSpace k :=
  le_antisymm (sourceGrade_le_degreeSpace k) (degreeSpace_le_sourceGrade k)

lemma rel3 : (e 2)^2=0 := by
  have h:=gen_zero 2
  simpa [gen,e] using h

lemma e0_four : (e 0)^4=8*e 0*e 2 := by
  calc
    (e 0)^4=((e 0)^2)^2 := by ring
    _=(2*e 1)^2 := by rw [rel1]
    _=4*(e 1)^2 := by ring
    _=8*e 0*e 2 := by rw [rel2]; ring

lemma e0_four_e2 : (e 0)^4*e 2=0 := by
  rw [e0_four]
  calc
    8*e 0*e 2*e 2=8*e 0*(e 2)^2 := by ring
    _=0 := by rw [rel3,mul_zero]

lemma e0_seven : (e 0)^7=0 := by
  calc
    (e 0)^7=(e 0)^3*(e 0)^4 := by ring
    _=8*((e 0)^4*e 2) := by nth_rw 1 [e0_four]; ring
    _=0 := by rw [e0_four_e2,mul_zero]

lemma pow_ge_zero {R : Type*} [MonoidWithZero R] (x : R) {k n : ℕ}
    (h:k≤n) (hz:x^k=0) : x^n=0 := by
  rw [←Nat.add_sub_of_le h,pow_add,hz,zero_mul]

lemma e0_ge4_e2 {n : ℕ} (h:4≤n) : (e 0)^n*e 2=0 := by
  calc
    (e 0)^n*e 2=(e 0)^(n-4)*((e 0)^4*e 2) := by
      rw [←mul_assoc,←pow_add,Nat.sub_add_cancel h]
    _=0 := by rw [e0_four_e2,mul_zero]

lemma e1_expr : e 1=(algebraMap ℚ A23 (1/2))* (e 0)^2 := by
  rw [rel1,←mul_assoc,←map_ofNat (algebraMap ℚ A23) 2,←map_mul]
  norm_num

set_option backward.isDefEq.respectTransparency false in
lemma elemMon_zero_above6 (a : Fin 3→ℕ) (h : 6<weight a) : elemMon a=0 := by
  have hw : 6<a 0+2*a 1+3*a 2 := by
    simpa [weight,Fin.sum_univ_three] using h
  unfold elemMon
  rw [Fin.prod_univ_three]
  have hpow : (e 1)^(a 1)= (algebraMap ℚ A23 (1/2))^(a 1)*(e 0)^(2*a 1) := by
    calc
      _ = ((algebraMap ℚ A23 (1/2))*(e 0)^2)^(a 1) := congrArg (fun x:A23=>x^(a 1)) e1_expr
      _ = (algebraMap ℚ A23 (1/2))^(a 1)*((e 0)^2)^(a 1) := by
        exact mul_pow (algebraMap ℚ A23 (1/2)) ((e 0)^2) (a 1)
      _ = _ := by rw [pow_mul]
  rw [hpow]
  by_cases hc: 2≤a 2
  · rw [pow_ge_zero _ hc rel3]
    simp
  by_cases h0 : a 2=0
  · have hn : 7≤a 0+2*a 1 := by omega
    calc
      _=(algebraMap ℚ A23 (1/2))^(a 1)*(e 0)^(a 0+2*a 1) := by
        rw [h0,pow_zero,mul_one,pow_add]; ring
      _=0 := by rw [pow_ge_zero _ hn e0_seven,mul_zero]
  · have h1:a 2=1 := by omega
    have hn:4≤a 0+2*a 1 := by omega
    calc
      _=(algebraMap ℚ A23 (1/2))^(a 1)*((e 0)^(a 0+2*a 1)*e 2) := by
        rw [h1,pow_one,pow_add]; ring
      _=0 := by rw [e0_ge4_e2 hn,mul_zero]

/-- All actual homogeneous quotient pieces beyond 6 vanish. -/
theorem sourceGrade_zero_above6 (k : ℕ) (hk:6<k) : sourceGrade k=⊥ := by
  rw [sourceGrade_eq_degreeSpace]
  apply le_antisymm ?_ bot_le
  apply Submodule.span_le.mpr
  rintro z ⟨a,ha,rfl⟩
  rw [elemMon_zero_above6 a (by omega)]
  exact Submodule.zero_mem _

theorem actual_top_degree_six :
    sourceGrade 6 ≠ ⊥ ∧ ∀ k:ℕ, 6<k → sourceGrade k=⊥ := by
  refine ⟨?_,sourceGrade_zero_above6⟩
  intro h
  have hh:=source_top_mem
  rw [h,Submodule.mem_bot] at hh
  exact top_nonzero hh

/-- Direct negation of the existence of any complex-HRR orientation and
Lefschetz form at the actual top degree 6. -/
theorem abdallah_mcdaniel_conjecture_1_2_4_counterexample :
    ¬∃ (integral : sourceGrade 6 ≃ₗ[ℚ] ℚ) (ℓ : A23)
       (hℓ : ℓ∈sourceGrade 1), SourceComplexHRR 6 integral ℓ hℓ := by
  rintro ⟨integral,ℓ,hℓ,hHRR⟩
  exact source_complex_HRR_false 6 (by omega) integral ℓ hℓ hHRR

#print axioms sourceGrade_eq_degreeSpace
#print axioms actual_top_degree_six
#print axioms abdallah_mcdaniel_conjecture_1_2_4_counterexample
end AbdallahMcDaniel
