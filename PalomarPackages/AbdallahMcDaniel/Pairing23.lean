module

public import AG23
public import Mathlib.Tactic.IntervalCases

@[expose] public section


namespace AbdallahMcDaniel
open scoped BigOperators

noncomputable def basisMon : ℕ → A23
  | 0 => 1
  | 1 => e 0
  | 2 => e 1
  | 3 => e 0*e 1
  | 4 => e 0*e 2
  | 5 => e 1*e 2
  | 6 => topElem
  | _ => 0

lemma sf_monomial_cases (a : Fin 3→ℕ) (hs:∀i,a i≤1) :
    elemMon a=basisMon (weight a) ∨ (weight a=3 ∧ elemMon a=e 2) := by
  have h0:a 0=0∨a 0=1:=by have:=hs 0; omega
  have h1:a 1=0∨a 1=1:=by have:=hs 1; omega
  have h2:a 2=0∨a 2=1:=by have:=hs 2; omega
  rcases h0 with h0|h0 <;> rcases h1 with h1|h1 <;> rcases h2 with h2|h2 <;>
    simp [elemMon,weight_explicit,Fin.prod_univ_three,basisMon,topElem,h0,h1,h2]

lemma grade_le_one (k : ℕ) (hk:k≠3) : sourceGrade k≤Submodule.span ℚ {basisMon k} := by
  rw [sourceGrade_eq_sfSpan]
  apply Submodule.span_le.mpr
  rintro _ ⟨a,ha,hs,rfl⟩
  rcases sf_monomial_cases a hs with hh|hh
  · rw [hh,ha]
    exact Submodule.subset_span (by simp)
  · exact (hk (ha ▸ hh.1)).elim

lemma grade3_le_two : sourceGrade 3≤Submodule.span ℚ {basisMon 3,e 2} := by
  rw [sourceGrade_eq_sfSpan]
  apply Submodule.span_le.mpr
  rintro _ ⟨a,ha,hs,rfl⟩
  rcases sf_monomial_cases a hs with hh|hh
  · rw [hh,ha]
    exact Submodule.subset_span (by simp)
  · rw [hh.2]
    exact Submodule.subset_span (by simp)

lemma basisMon_mem (k : ℕ) (hk:k≤6) : basisMon k∈sourceGrade k := by
  rw [sourceGrade_eq_sfSpan]
  apply Submodule.subset_span
  interval_cases k
  · exact ⟨![0,0,0],by simp [weight_explicit],by intro i; fin_cases i <;> decide,
      by simp [basisMon,elemMon,Fin.prod_univ_three]⟩
  · exact ⟨![1,0,0],by simp [weight_explicit],by intro i; fin_cases i <;> decide,
      by simp [basisMon,elemMon,Fin.prod_univ_three]⟩
  · exact ⟨![0,1,0],by simp [weight_explicit],by intro i; fin_cases i <;> decide,
      by simp [basisMon,elemMon,Fin.prod_univ_three]⟩
  · exact ⟨![1,1,0],by simp [weight_explicit],by intro i; fin_cases i <;> decide,
      by simp [basisMon,elemMon,Fin.prod_univ_three]⟩
  · exact ⟨![1,0,1],by simp [weight_explicit],by intro i; fin_cases i <;> decide,
      by simp [basisMon,elemMon,Fin.prod_univ_three]⟩
  · exact ⟨![0,1,1],by simp [weight_explicit],by intro i; fin_cases i <;> decide,
      by simp [basisMon,elemMon,Fin.prod_univ_three]⟩
  · exact ⟨![1,1,1],by simp [weight_explicit],by intro i; fin_cases i <;> decide,
      by simp [basisMon,elemMon,topElem,Fin.prod_univ_three]⟩

lemma e2_mem_grade3 : e 2∈sourceGrade 3 := by
  rw [sourceGrade_eq_sfSpan]
  exact Submodule.subset_span ⟨![0,0,1],by simp [weight_explicit],
    by intro i; fin_cases i <;> decide,by simp [elemMon,Fin.prod_univ_three]⟩

lemma basisMon_pair (k : ℕ) (hk:k≤6) (hne:k≠3) :
    basisMon k*basisMon (6-k)=topElem := by
  interval_cases k
  all_goals first | contradiction | (simp [basisMon,topElem] <;> ring)

lemma basisMon3_e2 : basisMon 3*e 2=topElem := rfl
set_option backward.isDefEq.respectTransparency false in
lemma e2_basisMon3 : e 2*basisMon 3=topElem := by
  calc
    e 2 * basisMon 3 = basisMon 3 * e 2 := mul_comm (e 2) (basisMon 3)
    _ = topElem := basisMon3_e2

lemma q_smul_ne_zero (r : ℚ) (hr:r≠0) (x : A23) (hx:x≠0) :
    r • x ≠ 0 := by
  intro hz
  have hh := congrArg (fun y : A23 => r⁻¹ • y) hz
  rw [smul_smul, inv_mul_cancel₀ hr,one_smul,smul_zero] at hh
  exact hx hh

/-- For every nonzero vector in each homogeneous piece there exists a
complementary-degree vector with nonzero product. This proves the actual
intersection pairing nondegeneracy of the original graded AG example. -/
theorem actual_intersection_nondegenerate (k : ℕ) (hk:k≤6) (x : A23)
    (hx:x∈sourceGrade k) (hn:x≠0) :
    ∃ y : A23, y∈sourceGrade (6-k) ∧ x*y≠0 := by
  by_cases h3:k=3
  · subst k
    obtain ⟨r,s,hrs⟩:=Submodule.mem_span_pair.mp (grade3_le_two hx)
    have hrse : x=r • basisMon 3+s • e 2 := hrs.symm
    by_cases hr:r=0
    · have hs:s≠0:=by
        intro h
        apply hn
        simp [hrse,hr,h]
      refine ⟨basisMon 3,basisMon_mem 3 (by omega),?_⟩
      rw [hrse,hr,zero_smul,zero_add,smul_mul_assoc,e2_basisMon3]
      exact q_smul_ne_zero _ hs _ topElem_ne_zero
    · refine ⟨e 2,e2_mem_grade3,?_⟩
      rw [hrse,add_mul,smul_mul_assoc,smul_mul_assoc,basisMon3_e2,←pow_two,rel3,
        smul_zero,add_zero]
      exact q_smul_ne_zero _ hr _ topElem_ne_zero
  · obtain ⟨r,hr⟩:=Submodule.mem_span_singleton.mp (grade_le_one k h3 hx)
    have hr0:r≠0:=by
      intro h
      apply hn
      rw [←hr,h,zero_smul]
    refine ⟨basisMon (6-k),basisMon_mem _ (by omega),?_⟩
    rw [←hr,smul_mul_assoc,basisMon_pair k hk h3]
    exact q_smul_ne_zero _ hr0 _ topElem_ne_zero

/-- Nondegeneracy is also expressed directly via the source orientation. -/
theorem actual_oriented_pairing_nondegenerate (k : ℕ) (hk:k≤6) (x : A23)
    (hx:x∈sourceGrade k) (hn:x≠0) :
    ∃ y : A23, ∃ hy:y∈sourceGrade (6-k),
      sourceOrientation ⟨x*y,by
        have h:=sourceGrade_mul hx hy
        rwa [Nat.add_sub_of_le hk] at h⟩ ≠ 0 := by
  obtain ⟨y,hy,hn'⟩:=actual_intersection_nondegenerate k hk x hx hn
  refine ⟨y,hy,?_⟩
  intro h
  have hh:=sourceOrientation.injective (h.trans sourceOrientation.map_zero.symm)
  exact hn' (congrArg Subtype.val hh)

#print axioms actual_intersection_nondegenerate
#print axioms actual_oriented_pairing_nondegenerate
end AbdallahMcDaniel
