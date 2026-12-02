module

public import Model
public import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FinCases

@[expose] public section


/-! The actual symmetric-polynomial quotient A(2,3) of Abdallah--McDaniel.
The three ideal generators are literally the elementary symmetric functions
of the squares. We construct a nonzero degree-three primitive for every
degree-one element, without using the source's Hilbert-series formula. -/
namespace AbdallahMcDaniel

open MvPolynomial Finset
open scoped BigOperators DualNumber

lemma E0_val : (E 0).1 = (MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2 :
    MvPolynomial (Fin 3) ℚ) := by
  simp [E, MvPolynomial.esymm_one, Fin.sum_univ_three]

lemma E1_val : (E 1).1 =
    (MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 0 * MvPolynomial.X 2 +
     MvPolynomial.X 1 * MvPolynomial.X 2 : MvPolynomial (Fin 3) ℚ) := by
  change MvPolynomial.esymm (Fin 3) ℚ 2 = _
  unfold MvPolynomial.esymm
  have h : (Finset.univ : Finset (Fin 3)).powersetCard 2 =
      ({{0,1}, {0,2}, {1,2}} : Finset (Finset (Fin 3))) := by decide
  rw [h]
  rw [Finset.sum_insert (by decide : ({0,1}:Finset (Fin 3)) ∉ ({{0,2},{1,2}} : Finset (Finset (Fin 3)))),
      Finset.sum_insert (by decide : ({0,2}:Finset (Fin 3)) ∉ ({{1,2}} : Finset (Finset (Fin 3)))),
      Finset.sum_singleton]
  rw [Finset.prod_insert (by decide : (0:Fin 3) ∉ ({1}:Finset (Fin 3))),
      Finset.prod_insert (by decide : (0:Fin 3) ∉ ({2}:Finset (Fin 3))),
      Finset.prod_insert (by decide : (1:Fin 3) ∉ ({2}:Finset (Fin 3)))]
  simp
  ring

lemma E2_val : (E 2).1 =
    (MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 :
       MvPolynomial (Fin 3) ℚ) := by
  change MvPolynomial.esymm (Fin 3) ℚ 3 = _
  unfold MvPolynomial.esymm
  have h : (Finset.univ : Finset (Fin 3)).powersetCard 3 =
      ({{0,1,2}} : Finset (Finset (Fin 3))) := by decide
  rw [h]
  simp
  ring

/-- Exact source ideal generators, in the ambient polynomial ring. -/
theorem gen_is_source (i : Fin 3) :
    (gen i).1 = MvPolynomial.aeval (fun j : Fin 3 =>
      (MvPolynomial.X j : MvPolynomial (Fin 3) ℚ)^2)
      (MvPolynomial.esymm (Fin 3) ℚ (i.val+1)) := by
  fin_cases i
  · change ((E 0).1)^2-2*(E 1).1 = MvPolynomial.aeval _ (E 0).1
    rw [E0_val,E1_val]
    simp
    ring
  · change ((E 1).1)^2-2*(E 0).1*(E 2).1 = MvPolynomial.aeval _ (E 1).1
    rw [E0_val,E1_val,E2_val]
    simp
    ring
  · change ((E 2).1)^2 = MvPolynomial.aeval _ (E 2).1
    rw [E2_val]
    simp
    ring

lemma gen_zero (i : Fin 3) : Ideal.Quotient.mk I (gen i) = 0 := by
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  exact Ideal.subset_span ⟨i,rfl⟩

lemma rel1 : (e 0)^2 = 2*(e 1) := by
  have h := gen_zero 0
  simpa [gen, e, sub_eq_zero, map_ofNat] using h

lemma rel2 : (e 1)^2 = 2*(e 0)*(e 2) := by
  have h := gen_zero 1
  simpa [gen, e, sub_eq_zero, map_ofNat] using h

noncomputable def symEquiv : MvPolynomial (Fin 3) ℚ ≃ₐ[ℚ] Sym :=
  MvPolynomial.esymmAlgEquiv (Fin 3) ℚ (by simp)

noncomputable def dualEval : Sym →ₐ[ℚ] DualNumber ℚ :=
  (MvPolynomial.aeval (fun j : Fin 3 => if j = 2 then DualNumber.eps else (0 : DualNumber ℚ))).comp
    symEquiv.symm.toAlgHom

lemma dualEval_E (i : Fin 3) : dualEval (E i) =
    (if i = 2 then DualNumber.eps else (0 : DualNumber ℚ)) := by
  simp [dualEval, symEquiv, E, MvPolynomial.esymmAlgEquiv_symm_apply]

lemma dualEval_gen (i : Fin 3) : dualEval (gen i) = 0 := by
  fin_cases i <;> simp [gen, dualEval_E]

noncomputable def dualLift : A23 →+* DualNumber ℚ :=
  Ideal.Quotient.lift I dualEval.toRingHom (by
    have h : I ≤ RingHom.ker dualEval.toRingHom := Ideal.span_le.mpr (by
      rintro _ ⟨i,rfl⟩
      exact dualEval_gen i)
    intro x hx
    exact h hx)

@[simp] lemma dualLift_e (i : Fin 3) : dualLift (e i) =
    (if i = 2 then DualNumber.eps else (0 : DualNumber ℚ)) := by
  exact dualEval_E i

/-- Image of a weighted elementary monomial of the actual source quotient. -/
noncomputable def elemMon (a : Fin 3 → ℕ) : A23 :=
  ∏ i, (e i)^(a i)
def weight (a : Fin 3 → ℕ) : ℕ := ∑ i, (i.val+1)*a i

noncomputable def degreeSpace (k : ℕ) : Submodule ℚ A23 :=
  Submodule.span ℚ {z | ∃ a : Fin 3 → ℕ, weight a = k ∧ z = elemMon a}

lemma mon_mem (a : Fin 3 → ℕ) : elemMon a ∈ degreeSpace (weight a) :=
  Submodule.subset_span ⟨a,rfl,rfl⟩

lemma weight1_monomial {a : Fin 3 → ℕ} (h : weight a = 1) : elemMon a = e 0 := by
  have hh : a 0 + 2*a 1 + 3*a 2 = 1 := by
    simpa [weight, Fin.sum_univ_three] using h
  have h0 : a 0 = 1 := by omega
  have h1 : a 1 = 0 := by omega
  have h2 : a 2 = 0 := by omega
  simp [elemMon, Fin.prod_univ_three, h0, h1,h2]

lemma degreeOne_span : degreeSpace 1 ≤ Submodule.span ℚ {e 0} := by
  apply Submodule.span_le.mpr
  rintro z ⟨a, ha, rfl⟩
  rw [weight1_monomial ha]
  exact Submodule.subset_span (by simp)

noncomputable def witness : A23 := e 0 * e 1 - 4 * e 2

lemma witness_nonzero : witness ≠ 0 := by
  intro h
  have hh := congrArg dualLift h
  simp [witness, map_ofNat] at hh
  have hs := congrArg TrivSqZeroExt.snd hh
  change TrivSqZeroExt.snd (((4:ℕ):DualNumber ℚ) * DualNumber.eps) =
    TrivSqZeroExt.snd (0 : DualNumber ℚ) at hs
  simp only [DualNumber.snd_mul, TrivSqZeroExt.fst_natCast, TrivSqZeroExt.snd_natCast,
    DualNumber.snd_eps, DualNumber.fst_eps, TrivSqZeroExt.snd_zero, mul_one,
    zero_mul, add_zero] at hs
  norm_num at hs

lemma witness_degree : witness ∈ degreeSpace 3 := by
  have h01 : e 0 * e 1 ∈ degreeSpace 3 := by
    have hh := mon_mem ![1,1,0]
    simpa [weight, elemMon, Fin.sum_univ_three, Fin.prod_univ_three] using hh
  have h2 : e 2 ∈ degreeSpace 3 := by
    have hh := mon_mem ![0,0,1]
    simpa [weight, elemMon, Fin.sum_univ_three, Fin.prod_univ_three] using hh
  have h4 := (degreeSpace 3).smul_mem (4:ℚ) h2
  have h4' : 4 * e 2 ∈ degreeSpace 3 := by
    rw [ofNat_smul_eq_nsmul, nsmul_eq_mul] at h4
    exact h4
  exact (degreeSpace 3).sub_mem h01 h4'

lemma e0_witness : e 0 * witness = 0 := by
  unfold witness
  calc
    e 0 * (e 0 * e 1 - 4 * e 2) = (e 0)^2*e 1-4*e 0*e 2 := by ring
    _ = 2*(e 1)^2 -4*e 0*e 2 := by rw [rel1]; ring
    _ = 0 := by rw [rel2]; ring

/-- Conjecture 1.2(4) is false in the actual quotient A(2,3):
socle degree 6, primitive degree 3 is the kernel of multiplication by ℓ.
For every degree-one ℓ, the explicit nonzero degree-three witness lies in
that kernel. Source complex HRR requires the odd primitive space to vanish. -/
theorem actual_nonzero_primitive :
    ∃ w : A23, w ∈ degreeSpace 3 ∧ w ≠ 0 ∧
      ∀ ℓ : A23, ℓ ∈ degreeSpace 1 → ℓ*w = 0 := by
  refine ⟨witness,witness_degree,witness_nonzero,?_⟩
  intro ℓ hℓ
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (degreeOne_span hℓ)
  rw [← hc, smul_mul_assoc,e0_witness,smul_zero]

/-- Necessary odd-primitive vanishing clause in section 2.2 of the source,
on the actual quotient and its weighted grading. -/
def OddPrimitiveVanish (d : ℕ) : Prop :=
  ∃ ℓ : A23, ℓ ∈ degreeSpace 1 ∧
    ∀ i : ℕ, i ≤ d/2 → Odd i →
      ∀ α : A23, α ∈ degreeSpace i → ℓ^(d-2*i+1)*α=0 → α=0

/-- For every possible socle degree at least 6 the actual quotient fails
the odd-primitive vanishing required by complex HRR. In the source the
socle degree of A(2,3) is 6 by Eq. (1.2). -/
theorem actual_conjecture_1_2_4_false (d : ℕ) (hd : 6≤d) :
    ¬OddPrimitiveVanish d := by
  rintro ⟨ℓ,hℓ,hvanish⟩
  obtain ⟨w,hw,hn,hkill⟩:=actual_nonzero_primitive
  apply hn
  apply hvanish 3 (by omega) (by decide) w hw
  have hp : 1≤d-2*3+1 := by omega
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d-2*3+1≠0)
  rw [hj,pow_succ,mul_assoc,hkill ℓ hℓ,mul_zero]

#print axioms gen_is_source
#print axioms actual_nonzero_primitive
#print axioms actual_conjecture_1_2_4_false
end AbdallahMcDaniel
