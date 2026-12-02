module

public import GradeSpan

@[expose] public section


namespace AbdallahMcDaniel
open MvPolynomial Finset
open scoped BigOperators

noncomputable def sfSpan (k : ℕ) : Submodule ℚ A23 :=
  Submodule.span ℚ {z | ∃ a : Fin 3→ℕ, weight a=k ∧ (∀ i,a i≤1) ∧ z=elemMon a}

def cost (a : Fin 3→ℕ) := 3*a 0+4*a 1+3*a 2

lemma weight_explicit (a : Fin 3→ℕ) : weight a=a 0+2*a 1+3*a 2 := by
  simp [weight,Fin.sum_univ_three]

set_option backward.isDefEq.respectTransparency false in
lemma elemMon_sfSpan (a : Fin 3→ℕ) : elemMon a∈sfSpan (weight a) := by
  induction hcost : cost a using Nat.strong_induction_on generalizing a with
  | ind t ih =>
    by_cases hc : 2≤a 2
    · have hz : elemMon a=0 := by
        unfold elemMon
        rw [Fin.prod_univ_three,pow_ge_zero _ hc rel3,mul_zero]
      rw [hz]
      exact Submodule.zero_mem _
    by_cases ha : 2≤a 0
    · let b : Fin 3→ℕ := ![a 0-2,a 1+1,a 2]
      have hw : weight b=weight a := by
        simp [weight_explicit,b]; omega
      have hb : cost b<t := by simp [cost,b] at hcost ⊢; omega
      have hmem:=ih (cost b) hb b rfl
      have he : elemMon a=2*elemMon b := by
        unfold elemMon
        rw [Fin.prod_univ_three,Fin.prod_univ_three]
        change (e 0)^(a 0)*(e 1)^(a 1)*(e 2)^(a 2) =
          2*((e 0)^(a 0-2)*(e 1)^(a 1+1)*(e 2)^(a 2))
        calc
          _ = ((e 0)^(a 0-2)*(e 0)^2)*(e 1)^(a 1)*(e 2)^(a 2) := by
            rw [←pow_add,Nat.sub_add_cancel ha]
          _ = _ := by rw [rel1,pow_succ]; ring
      rw [he,←hw]
      have hs := (sfSpan (weight b)).smul_mem (2:ℚ) hmem
      rw [ofNat_smul_eq_nsmul,nsmul_eq_mul] at hs
      exact hs
    by_cases hb : 2≤a 1
    · let b : Fin 3→ℕ := ![a 0+1,a 1-2,a 2+1]
      have hw : weight b=weight a := by simp [weight_explicit,b]; omega
      have hc' : cost b<t := by simp [cost,b] at hcost ⊢; omega
      have hmem:=ih (cost b) hc' b rfl
      have he : elemMon a=2*elemMon b := by
        unfold elemMon
        rw [Fin.prod_univ_three,Fin.prod_univ_three]
        change (e 0)^(a 0)*(e 1)^(a 1)*(e 2)^(a 2) =
          2*((e 0)^(a 0+1)*(e 1)^(a 1-2)*(e 2)^(a 2+1))
        calc
          _ = (e 0)^(a 0)*((e 1)^(a 1-2)*(e 1)^2)*(e 2)^(a 2) := by
            rw [←pow_add,Nat.sub_add_cancel hb]
          _ = _ := by rw [rel2,pow_succ,pow_succ]; ring
      rw [he,←hw]
      have hs := (sfSpan (weight b)).smul_mem (2:ℚ) hmem
      rw [ofNat_smul_eq_nsmul,nsmul_eq_mul] at hs
      exact hs
    have hsf : ∀i:Fin 3,a i≤1 := by
      intro i
      fin_cases i
      · change a 0≤1; omega
      · change a 1≤1; omega
      · change a 2≤1; omega
    exact Submodule.subset_span ⟨a,rfl,hsf,rfl⟩

theorem sourceGrade_eq_sfSpan (k : ℕ) : sourceGrade k=sfSpan k := by
  rw [sourceGrade_eq_degreeSpace]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro z ⟨a,ha,rfl⟩
    rw [←ha]
    exact elemMon_sfSpan a
  · apply Submodule.span_le.mpr
    rintro z ⟨a,ha,hb,rfl⟩
    exact Submodule.subset_span ⟨a,ha,rfl⟩

noncomputable def topElem : A23 := e 0*e 1*e 2

lemma topElem_ne_zero : topElem≠0 := top_nonzero

theorem sourceGrade_top_span : sourceGrade 6 = Submodule.span ℚ {topElem} := by
  rw [sourceGrade_eq_sfSpan]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro z ⟨a,ha,hs,rfl⟩
    have hw : a 0+2*a 1+3*a 2=6 := by simpa [weight_explicit] using ha
    have h0:a 0=1:=by have:=hs 0; have:=hs 1; have:=hs 2; omega
    have h1:a 1=1:=by have:=hs 0; have:=hs 1; have:=hs 2; omega
    have h2:a 2=1:=by have:=hs 0; have:=hs 1; have:=hs 2; omega
    have he:elemMon a=topElem:=by simp [elemMon,topElem,Fin.prod_univ_three,h0,h1,h2]
    rw [he]
    exact Submodule.subset_span (by simp)
  · apply Submodule.span_le.mpr
    intro z hz
    have hz':z=topElem:=by simpa using hz
    subst z
    apply Submodule.subset_span
    refine ⟨![1,1,1],by simp [weight_explicit],?_,by simp [elemMon,topElem,Fin.prod_univ_three]⟩
    intro i; fin_cases i <;> decide

noncomputable def topVector : sourceGrade 6 := ⟨topElem,source_top_mem⟩
lemma topVector_ne_zero : topVector≠0 := by
  intro h
  apply topElem_ne_zero
  exact congrArg Subtype.val h

noncomputable def topMap : ℚ→ₗ[ℚ] sourceGrade 6 :=
  LinearMap.toSpanSingleton ℚ _ topVector

lemma topMap_injective : Function.Injective topMap := by
  intro a b hab
  have hz : topMap (a-b)=0 := by rw [map_sub,hab,sub_self]
  change (a-b) • topVector=0 at hz
  by_contra h
  have hne : a-b≠0 := sub_ne_zero.mpr h
  have hh := congrArg (fun x : sourceGrade 6 => (a-b)⁻¹ • x) hz
  rw [smul_smul, inv_mul_cancel₀ hne,one_smul,smul_zero] at hh
  exact topVector_ne_zero hh

lemma topMap_surjective : Function.Surjective topMap := by
  intro v
  have hv : (v:A23) ∈ Submodule.span ℚ {topElem} :=
    (le_of_eq sourceGrade_top_span) v.property
  obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp hv
  refine ⟨c,?_⟩
  apply Subtype.ext
  exact hc

/-- A genuine (one-dimensional) top-degree orientation exists. -/
noncomputable def sourceOrientation : sourceGrade 6 ≃ₗ[ℚ] ℚ :=
  (LinearEquiv.ofBijective topMap ⟨topMap_injective,topMap_surjective⟩).symm

/-- This counterexample has a genuine orientation; the failure is neither
an empty choice of orientation nor a wrong grading. -/
theorem sourceOrientation_exists_and_fails :
    ∃ integral : sourceGrade 6 ≃ₗ[ℚ] ℚ,
      ∀ ℓ : A23, ∀ hℓ : ℓ∈sourceGrade 1, ¬SourceComplexHRR 6 integral ℓ hℓ := by
  exact ⟨sourceOrientation,fun ℓ hℓ=>source_complex_HRR_false 6 (by omega) _ ℓ hℓ⟩

#print axioms sourceGrade_eq_sfSpan
#print axioms sourceOrientation_exists_and_fails
end AbdallahMcDaniel
