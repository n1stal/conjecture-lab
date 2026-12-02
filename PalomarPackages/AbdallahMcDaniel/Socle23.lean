module

public import SourceHRR
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

@[expose] public section


/-! An explicit nonzero top-degree element in the actual quotient, by a
coefficient functional annihilating the ideal. -/
namespace AbdallahMcDaniel
open MvPolynomial Finset
open scoped BigOperators

noncomputable def ex3 (a b c : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 c

noncomputable def topFunctional : Ambient →ₗ[ℚ] ℚ :=
  (16:ℚ) • MvPolynomial.lcoeff ℚ (ex3 6 0 0) +
  (8:ℚ) • MvPolynomial.lcoeff ℚ (ex3 4 1 0) +
  (4:ℚ) • MvPolynomial.lcoeff ℚ (ex3 2 2 0) +
  (2:ℚ) • MvPolynomial.lcoeff ℚ (ex3 0 3 0) +
  (2:ℚ) • MvPolynomial.lcoeff ℚ (ex3 3 0 1) +
  MvPolynomial.lcoeff ℚ (ex3 1 1 1)

lemma topFunctional_apply (p : Ambient) :
    topFunctional p =
      16*p.coeff (ex3 6 0 0) + 8*p.coeff (ex3 4 1 0) +
      4*p.coeff (ex3 2 2 0) + 2*p.coeff (ex3 0 3 0) +
      2*p.coeff (ex3 3 0 1) + p.coeff (ex3 1 1 1) := by
  simp [topFunctional,smul_eq_mul]

lemma topMon0 (q : Ambient) (r : ℚ) :
    topFunctional (q * MvPolynomial.monomial (ex3 2 0 0) r) = 16*q.coeff (ex3 4 0 0)*r + 8*q.coeff (ex3 2 1 0)*r + 4*q.coeff (ex3 0 2 0)*r + 2*q.coeff (ex3 1 0 1)*r := by
  rw [topFunctional_apply]
  simp only [MvPolynomial.coeff_mul_monomial']
  rw [if_pos (show ex3 2 0 0 ≤ ex3 6 0 0 by intro i; fin_cases i <;> simp [ex3,Finsupp.add_apply,Finsupp.single_apply,Finsupp.tsub_apply]),
      show ex3 6 0 0 - ex3 2 0 0 = ex3 4 0 0 by ext i; fin_cases i <;> simp [ex3,Finsupp.add_apply,Finsupp.single_apply,Finsupp.tsub_apply]]
  rw [if_pos (show ex3 2 0 0 ≤ ex3 4 1 0 by intro i; fin_cases i <;> simp [ex3,Finsupp.add_apply,Finsupp.single_apply,Finsupp.tsub_apply]),
      show ex3 4 1 0 - ex3 2 0 0 = ex3 2 1 0 by ext i; fin_cases i <;> simp [ex3,Finsupp.add_apply,Finsupp.single_apply,Finsupp.tsub_apply]]
  rw [if_pos (show ex3 2 0 0 ≤ ex3 2 2 0 by intro i; fin_cases i <;> simp [ex3,Finsupp.add_apply,Finsupp.single_apply,Finsupp.tsub_apply]),
      show ex3 2 2 0 - ex3 2 0 0 = ex3 0 2 0 by ext i; fin_cases i <;> simp [ex3,Finsupp.add_apply,Finsupp.single_apply,Finsupp.tsub_apply]]
  rw [if_neg (show ¬ ex3 2 0 0 ≤ ex3 0 3 0 by intro h; have hh := h (0:Fin 3); norm_num [ex3,Finsupp.add_apply,Finsupp.single_apply] at hh)]
  rw [if_pos (show ex3 2 0 0 ≤ ex3 3 0 1 by intro i; fin_cases i <;> simp [ex3,Finsupp.add_apply,Finsupp.single_apply,Finsupp.tsub_apply]),
      show ex3 3 0 1 - ex3 2 0 0 = ex3 1 0 1 by ext i; fin_cases i <;> simp [ex3,Finsupp.add_apply,Finsupp.single_apply,Finsupp.tsub_apply]]
  rw [if_neg (show ¬ ex3 2 0 0 ≤ ex3 1 1 1 by intro h; have hh := h (0:Fin 3); norm_num [ex3,Finsupp.add_apply,Finsupp.single_apply] at hh)]
  ring

lemma topMon1 (q : Ambient) (r : ℚ) :
    topFunctional (q * MvPolynomial.monomial (ex3 0 1 0) r) = 8*q.coeff (ex3 4 0 0)*r + 4*q.coeff (ex3 2 1 0)*r + 2*q.coeff (ex3 0 2 0)*r + 1*q.coeff (ex3 1 0 1)*r := by
  rw [topFunctional_apply]
  simp only [MvPolynomial.coeff_mul_monomial']
  rw [if_neg (show ¬ ex3 0 1 0 ≤ ex3 6 0 0 by intro h; have hh := h (1:Fin 3); norm_num [ex3,Finsupp.add_apply,Finsupp.single_apply] at hh)]
  rw [if_pos (show ex3 0 1 0 ≤ ex3 4 1 0 by intro i; fin_cases i <;> simp [ex3,Finsupp.add_apply,Finsupp.single_apply,Finsupp.tsub_apply]),
      show ex3 4 1 0 - ex3 0 1 0 = ex3 4 0 0 by ext i; fin_cases i <;> simp [ex3,Finsupp.add_apply,Finsupp.single_apply,Finsupp.tsub_apply]]
  rw [if_pos (show ex3 0 1 0 ≤ ex3 2 2 0 by intro i; fin_cases i <;> simp [ex3,Finsupp.add_apply,Finsupp.single_apply,Finsupp.tsub_apply]),
      show ex3 2 2 0 - ex3 0 1 0 = ex3 2 1 0 by ext i; fin_cases i <;> simp [ex3,Finsupp.add_apply,Finsupp.single_apply,Finsupp.tsub_apply]]
  rw [if_pos (show ex3 0 1 0 ≤ ex3 0 3 0 by intro i; fin_cases i <;> simp [ex3,Finsupp.add_apply,Finsupp.single_apply,Finsupp.tsub_apply]),
      show ex3 0 3 0 - ex3 0 1 0 = ex3 0 2 0 by ext i; fin_cases i <;> simp [ex3,Finsupp.add_apply,Finsupp.single_apply,Finsupp.tsub_apply]]
  rw [if_neg (show ¬ ex3 0 1 0 ≤ ex3 3 0 1 by intro h; have hh := h (1:Fin 3); norm_num [ex3,Finsupp.add_apply,Finsupp.single_apply] at hh)]
  rw [if_pos (show ex3 0 1 0 ≤ ex3 1 1 1 by intro i; fin_cases i <;> simp [ex3,Finsupp.add_apply,Finsupp.single_apply,Finsupp.tsub_apply]),
      show ex3 1 1 1 - ex3 0 1 0 = ex3 1 0 1 by ext i; fin_cases i <;> simp [ex3,Finsupp.add_apply,Finsupp.single_apply,Finsupp.tsub_apply]]
  ring

lemma topMon2 (q : Ambient) (r : ℚ) :
    topFunctional (q * MvPolynomial.monomial (ex3 0 2 0) r) = 4*q.coeff (ex3 2 0 0)*r + 2*q.coeff (ex3 0 1 0)*r := by
  rw [topFunctional_apply]
  simp only [MvPolynomial.coeff_mul_monomial']
  rw [if_neg (show ¬ ex3 0 2 0 ≤ ex3 6 0 0 by intro h; have hh := h (1:Fin 3); norm_num [ex3,Finsupp.add_apply,Finsupp.single_apply] at hh)]
  rw [if_neg (show ¬ ex3 0 2 0 ≤ ex3 4 1 0 by intro h; have hh := h (1:Fin 3); norm_num [ex3,Finsupp.add_apply,Finsupp.single_apply] at hh)]
  rw [if_pos (show ex3 0 2 0 ≤ ex3 2 2 0 by intro i; fin_cases i <;> simp [ex3,Finsupp.add_apply,Finsupp.single_apply,Finsupp.tsub_apply]),
      show ex3 2 2 0 - ex3 0 2 0 = ex3 2 0 0 by ext i; fin_cases i <;> simp [ex3,Finsupp.add_apply,Finsupp.single_apply,Finsupp.tsub_apply]]
  rw [if_pos (show ex3 0 2 0 ≤ ex3 0 3 0 by intro i; fin_cases i <;> simp [ex3,Finsupp.add_apply,Finsupp.single_apply,Finsupp.tsub_apply]),
      show ex3 0 3 0 - ex3 0 2 0 = ex3 0 1 0 by ext i; fin_cases i <;> simp [ex3,Finsupp.add_apply,Finsupp.single_apply,Finsupp.tsub_apply]]
  rw [if_neg (show ¬ ex3 0 2 0 ≤ ex3 3 0 1 by intro h; have hh := h (1:Fin 3); norm_num [ex3,Finsupp.add_apply,Finsupp.single_apply] at hh)]
  rw [if_neg (show ¬ ex3 0 2 0 ≤ ex3 1 1 1 by intro h; have hh := h (1:Fin 3); norm_num [ex3,Finsupp.add_apply,Finsupp.single_apply] at hh)]
  ring

lemma topMon3 (q : Ambient) (r : ℚ) :
    topFunctional (q * MvPolynomial.monomial (ex3 1 0 1) r) = 2*q.coeff (ex3 2 0 0)*r + 1*q.coeff (ex3 0 1 0)*r := by
  rw [topFunctional_apply]
  simp only [MvPolynomial.coeff_mul_monomial']
  rw [if_neg (show ¬ ex3 1 0 1 ≤ ex3 6 0 0 by intro h; have hh := h (2:Fin 3); norm_num [ex3,Finsupp.add_apply,Finsupp.single_apply] at hh)]
  rw [if_neg (show ¬ ex3 1 0 1 ≤ ex3 4 1 0 by intro h; have hh := h (2:Fin 3); norm_num [ex3,Finsupp.add_apply,Finsupp.single_apply] at hh)]
  rw [if_neg (show ¬ ex3 1 0 1 ≤ ex3 2 2 0 by intro h; have hh := h (2:Fin 3); norm_num [ex3,Finsupp.add_apply,Finsupp.single_apply] at hh)]
  rw [if_neg (show ¬ ex3 1 0 1 ≤ ex3 0 3 0 by intro h; have hh := h (0:Fin 3); norm_num [ex3,Finsupp.add_apply,Finsupp.single_apply] at hh)]
  rw [if_pos (show ex3 1 0 1 ≤ ex3 3 0 1 by intro i; fin_cases i <;> simp [ex3,Finsupp.add_apply,Finsupp.single_apply,Finsupp.tsub_apply]),
      show ex3 3 0 1 - ex3 1 0 1 = ex3 2 0 0 by ext i; fin_cases i <;> simp [ex3,Finsupp.add_apply,Finsupp.single_apply,Finsupp.tsub_apply]]
  rw [if_pos (show ex3 1 0 1 ≤ ex3 1 1 1 by intro i; fin_cases i <;> simp [ex3,Finsupp.add_apply,Finsupp.single_apply,Finsupp.tsub_apply]),
      show ex3 1 1 1 - ex3 1 0 1 = ex3 0 1 0 by ext i; fin_cases i <;> simp [ex3,Finsupp.add_apply,Finsupp.single_apply,Finsupp.tsub_apply]]
  ring

lemma topMon4 (q : Ambient) (r : ℚ) :
    topFunctional (q * MvPolynomial.monomial (ex3 0 0 2) r) = 0 := by
  rw [topFunctional_apply]
  simp only [MvPolynomial.coeff_mul_monomial']
  rw [if_neg (show ¬ ex3 0 0 2 ≤ ex3 6 0 0 by intro h; have hh := h (2:Fin 3); norm_num [ex3,Finsupp.add_apply,Finsupp.single_apply] at hh)]
  rw [if_neg (show ¬ ex3 0 0 2 ≤ ex3 4 1 0 by intro h; have hh := h (2:Fin 3); norm_num [ex3,Finsupp.add_apply,Finsupp.single_apply] at hh)]
  rw [if_neg (show ¬ ex3 0 0 2 ≤ ex3 2 2 0 by intro h; have hh := h (2:Fin 3); norm_num [ex3,Finsupp.add_apply,Finsupp.single_apply] at hh)]
  rw [if_neg (show ¬ ex3 0 0 2 ≤ ex3 0 3 0 by intro h; have hh := h (2:Fin 3); norm_num [ex3,Finsupp.add_apply,Finsupp.single_apply] at hh)]
  rw [if_neg (show ¬ ex3 0 0 2 ≤ ex3 3 0 1 by intro h; have hh := h (2:Fin 3); norm_num [ex3,Finsupp.add_apply,Finsupp.single_apply] at hh)]
  rw [if_neg (show ¬ ex3 0 0 2 ≤ ex3 1 1 1 by intro h; have hh := h (2:Fin 3); norm_num [ex3,Finsupp.add_apply,Finsupp.single_apply] at hh)]
  ring

lemma symEquiv_symm_E (i : Fin 3) : symEquiv.symm (E i) = MvPolynomial.X i := by
  simp [symEquiv,E,MvPolynomial.esymmAlgEquiv_symm_apply]

lemma x_square_monomial (i : Fin 3) (a b c : ℕ)
    (h : Finsupp.single i 2 = ex3 a b c) :
    ((MvPolynomial.X i : Ambient)^2)=MvPolynomial.monomial (ex3 a b c) 1 := by
  rw [MvPolynomial.X_pow_eq_monomial,h]

lemma symEquiv_gen0 :
    symEquiv.symm (gen 0) =
      MvPolynomial.monomial (ex3 2 0 0) 1 -
      MvPolynomial.monomial (ex3 0 1 0) 2 := by
  simp only [gen,Matrix.cons_val_zero,map_sub,map_pow,map_mul,map_ofNat,symEquiv_symm_E]
  rw [x_square_monomial 0 2 0 0 (by ext i; fin_cases i <;> simp [ex3,Finsupp.single_apply])]
  rw [← map_ofNat (MvPolynomial.C : ℚ →+* Ambient) 2,MvPolynomial.C_mul_X_eq_monomial]
  have h : Finsupp.single (1:Fin 3) 1 = ex3 0 1 0 := by ext i; fin_cases i <;> simp [ex3,Finsupp.single_apply]
  rw [h]

lemma symEquiv_gen1 :
    symEquiv.symm (gen 1) =
      MvPolynomial.monomial (ex3 0 2 0) 1 -
      MvPolynomial.monomial (ex3 1 0 1) 2 := by
  simp [gen,symEquiv_symm_E,map_ofNat]
  rw [x_square_monomial 1 0 2 0 (by ext i; fin_cases i <;> simp [ex3,Finsupp.single_apply])]
  rw [mul_assoc, ←map_ofNat (MvPolynomial.C : ℚ →+* Ambient) 2]
  change _ - MvPolynomial.C 2 * (MvPolynomial.monomial (Finsupp.single (0:Fin 3) 1) 1 *
    MvPolynomial.monomial (Finsupp.single (2:Fin 3) 1) 1) = _
  rw [MvPolynomial.monomial_mul_monomial,MvPolynomial.C_mul_monomial]
  have h : Finsupp.single (0:Fin 3) 1 + Finsupp.single 2 1 = ex3 1 0 1 := by
    ext i; fin_cases i <;> simp [ex3,Finsupp.single_apply]
  rw [h]
  norm_num

lemma symEquiv_gen2 :
    symEquiv.symm (gen 2) = MvPolynomial.monomial (ex3 0 0 2) 1 := by
  simp [gen,symEquiv_symm_E]
  exact x_square_monomial 2 0 0 2 (by ext i; fin_cases i <;> simp [ex3,Finsupp.single_apply])

lemma topFunctional_gen (p : Ambient) (i : Fin 3) :
    topFunctional (p * symEquiv.symm (gen i))=0 := by
  fin_cases i
  · change topFunctional (p * symEquiv.symm (gen 0))=0
    rw [symEquiv_gen0,mul_sub,map_sub,topMon0,topMon1]
    ring
  · change topFunctional (p * symEquiv.symm (gen 1))=0
    rw [symEquiv_gen1,mul_sub,map_sub,topMon2,topMon3]
    ring
  · change topFunctional (p * symEquiv.symm (gen 2))=0
    rw [symEquiv_gen2,topMon4]

noncomputable def topSym : Sym →ₗ[ℚ] ℚ :=
  topFunctional.comp symEquiv.symm.toLinearMap

lemma topSym_gen (q : Sym) (i : Fin 3) : topSym (q*gen i)=0 := by
  unfold topSym
  change topFunctional (symEquiv.symm (q*gen i))=0
  rw [map_mul]
  exact topFunctional_gen _ i

lemma topSym_all_of_mem_I (x : Sym) (hx : x∈I) : ∀ q : Sym, topSym (q*x)=0 := by
  refine Submodule.span_induction (p:=fun x _ => ∀ q : Sym, topSym (q*x)=0) ?_ ?_ ?_ ?_ hx
  · intro z hz q
    obtain ⟨i,rfl⟩:=hz
    exact topSym_gen q i
  · simp
  · intro z w hz hw hzih hwih q
    rw [mul_add,map_add,hzih q,hwih q,add_zero]
  · intro c z hz hzih q
    change topSym (q*(c*z))=0
    rw [←mul_assoc]
    exact hzih (q*c)

lemma topSym_of_mem_I (x : Sym) (hx : x∈I) : topSym x=0 := by
  simpa using topSym_all_of_mem_I x hx 1

lemma topSym_top : topSym (E 0*E 1*E 2)=1 := by
  unfold topSym
  change topFunctional (symEquiv.symm (E 0*E 1*E 2))=1
  simp only [map_mul,symEquiv_symm_E]
  change topFunctional ((MvPolynomial.monomial (Finsupp.single (0:Fin 3) 1) 1 *
    MvPolynomial.monomial (Finsupp.single (1:Fin 3) 1) 1) *
    MvPolynomial.monomial (Finsupp.single (2:Fin 3) 1) 1)=1
  rw [MvPolynomial.monomial_mul_monomial,MvPolynomial.monomial_mul_monomial]
  have he : (Finsupp.single (0:Fin 3) 1+Finsupp.single 1 1+Finsupp.single 2 1)=ex3 1 1 1 := rfl
  rw [he,topFunctional_apply]
  simp only [MvPolynomial.coeff_monomial]
  have h0 : ex3 6 0 0 ≠ ex3 1 1 1 := by
    intro h; have hh:=congrArg (fun x : Fin 3 →₀ ℕ => x (0:Fin 3)) h
    norm_num [ex3,Finsupp.add_apply,Finsupp.single_apply] at hh
  have h1 : ex3 4 1 0 ≠ ex3 1 1 1 := by
    intro h; have hh:=congrArg (fun x : Fin 3 →₀ ℕ => x (0:Fin 3)) h
    norm_num [ex3,Finsupp.add_apply,Finsupp.single_apply] at hh
  have h2 : ex3 2 2 0 ≠ ex3 1 1 1 := by
    intro h; have hh:=congrArg (fun x : Fin 3 →₀ ℕ => x (0:Fin 3)) h
    norm_num [ex3,Finsupp.add_apply,Finsupp.single_apply] at hh
  have h3 : ex3 0 3 0 ≠ ex3 1 1 1 := by
    intro h; have hh:=congrArg (fun x : Fin 3 →₀ ℕ => x (0:Fin 3)) h
    norm_num [ex3,Finsupp.add_apply,Finsupp.single_apply] at hh
  have h4 : ex3 3 0 1 ≠ ex3 1 1 1 := by
    intro h; have hh:=congrArg (fun x : Fin 3 →₀ ℕ => x (0:Fin 3)) h
    norm_num [ex3,Finsupp.add_apply,Finsupp.single_apply] at hh
  norm_num [h0,h1,h2,h3,h4,Ne.symm h0,Ne.symm h1,Ne.symm h2,Ne.symm h3,Ne.symm h4]

/-- The exact quotient really has nonzero elements at degree six. -/
theorem top_nonzero : e 0*e 1*e 2 ≠ (0:A23) := by
  intro h
  have hz : Ideal.Quotient.mk I (E 0*E 1*E 2)=0 := by simpa [e] using h
  have hm := Ideal.Quotient.eq_zero_iff_mem.mp hz
  have hf:=topSym_of_mem_I _ hm
  rw [topSym_top] at hf
  norm_num at hf

lemma source_top_mem : e 0*e 1*e 2 ∈ sourceGrade 6 := by
  apply (mem_sourceGrade _ _).mpr
  refine ⟨E 0*E 1*E 2, (E_hom 0 |>.mul (E_hom 1)).mul (E_hom 2),?_⟩
  simp [e]

#print axioms top_nonzero
#print axioms source_top_mem
end AbdallahMcDaniel
