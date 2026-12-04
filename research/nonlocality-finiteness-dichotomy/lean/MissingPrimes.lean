module
public import ResourceTree
public import Mathlib.RingTheory.Spectrum.Prime.Chevalley
public import Mathlib.RingTheory.FinitePresentation
public import Mathlib.RingTheory.Int.Basic
public import Mathlib.Data.Int.GCD
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
@[expose] public section
noncomputable section
set_option linter.style.haveILetI false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSectionVars false

open scoped BigOperators
namespace FiniteQuantumNoUnit
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.unusedSimpArgs false

/-- Every sufficiently large prime has a prime ideal above it in a
finitely generated integer subalgebra of the reals.
This strengthens the finite-exception inverse-prime fact used by
Dupuis--Gisin--Hassidim--Méthot--Pilpel (2007), Lemma 3.
Proof by Chevalley, with explicit constructible-set data. -/
theorem large_prime_over (A : Subalgebra ℤ ℝ)
    [Algebra.FiniteType ℤ A] :
    ∃ M : ℕ, ∀ p : ℕ, M < p → p.Prime →
      ∃ P : PrimeSpectrum A,
        P.asIdeal.comap (algebraMap ℤ A) = Ideal.span ({(p:ℤ)} : Set ℤ) := by
  classical
  let f : ℤ →+* A := algebraMap ℤ A
  have hf : f.FinitePresentation := by
    apply RingHom.finitePresentation_algebraMap.mpr
    exact Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have hci : Topology.IsConstructible (Set.range (PrimeSpectrum.comap f)) :=
    PrimeSpectrum.isConstructible_range_comap hf
  obtain ⟨S,hS⟩ := PrimeSpectrum.exists_constructibleSetData_iff.mpr hci
  have hfbot : PrimeSpectrum.comap f (⊥ : PrimeSpectrum A) =
      (⊥ : PrimeSpectrum ℤ) := by
    apply PrimeSpectrum.ext
    rw [PrimeSpectrum.comap_asIdeal,PrimeSpectrum.asIdeal_bot,PrimeSpectrum.asIdeal_bot]
    ext z
    change f z ∈ (⊥ : Ideal A) ↔ z ∈ (⊥ : Ideal ℤ)
    simp only [Ideal.mem_bot]
    change (z : A)=0 ↔ z=0
    exact Int.cast_eq_zero
  have hgen : (⊥ : PrimeSpectrum ℤ) ∈ S.toSet := by
    rw [hS]
    exact ⟨⊥,hfbot⟩
  obtain ⟨C,hCS,hC⟩ :
      ∃ C, C ∈ S ∧ (⊥ : PrimeSpectrum ℤ) ∈ C.toSet := by
    simpa [PrimeSpectrum.ConstructibleSetData.toSet] using hgen
  have hC' : (⊥ : PrimeSpectrum ℤ) ∈ PrimeSpectrum.zeroLocus (Set.range C.g)
      ∧ (⊥ : PrimeSpectrum ℤ) ∉ PrimeSpectrum.zeroLocus {C.f} := hC
  have hg (i : Fin C.n) : C.g i = 0 := by
    have hsub := (PrimeSpectrum.mem_zeroLocus _ _).mp hC'.1
    have hm := hsub (Set.mem_range_self i)
    simpa using hm
  have hc : C.f ≠ 0 := by
    intro h
    apply hC'.2
    rw [PrimeSpectrum.mem_zeroLocus,Set.singleton_subset_iff,
      PrimeSpectrum.asIdeal_bot,h]
    exact Ideal.zero_mem _
  refine ⟨C.f.natAbs, ?_⟩
  intro p hpM hp
  let Zp : PrimeSpectrum ℤ := ⟨Ideal.span ({(p:ℤ)} : Set ℤ),
    Ideal.isPrime_span_singleton_of_prime (Nat.prime_iff_prime_int.mp hp)⟩
  have hZg : Zp ∈ PrimeSpectrum.zeroLocus (Set.range C.g) := by
    rw [PrimeSpectrum.mem_zeroLocus]
    rintro _ ⟨i,rfl⟩
    rw [hg]
    exact Ideal.zero_mem _
  have hZf : Zp ∉ PrimeSpectrum.zeroLocus {C.f} := by
    rw [PrimeSpectrum.mem_zeroLocus,Set.singleton_subset_iff]
    change C.f ∉ Ideal.span ({(p:ℤ)} : Set ℤ)
    rw [Ideal.mem_span_singleton]
    intro hd
    have hle := Int.natAbs_le_of_dvd_ne_zero hd hc
    simpa using (not_le_of_gt hpM) (by simpa using hle)
  have hZ : Zp ∈ S.toSet := by
    unfold PrimeSpectrum.ConstructibleSetData.toSet
    exact Set.mem_iUnion.mpr ⟨C,Set.mem_iUnion.mpr ⟨hCS,⟨hZg,hZf⟩⟩⟩
  rw [hS] at hZ
  obtain ⟨P,hP⟩ := hZ
  refine ⟨P,?_⟩
  change (PrimeSpectrum.comap f P).asIdeal = Zp.asIdeal
  rw [hP]

theorem large_inverse_not_mem (A : Subalgebra ℤ ℝ)
    [Algebra.FiniteType ℤ A] :
    ∃ M : ℕ, ∀ p : ℕ, M < p → p.Prime → (1/(p:ℝ)) ∉ A := by
  obtain ⟨M,hM⟩ := large_prime_over A
  refine ⟨M,?_⟩
  intro p hpM hp hmem
  obtain ⟨P,hP⟩ := hM p hpM hp
  have hpm : (p:A) ∈ P.asIdeal := by
    have h : (p:ℤ) ∈ Ideal.span ({(p:ℤ)} : Set ℤ) :=
      Ideal.mem_span_singleton_self _
    rw [←hP] at h
    change (algebraMap ℤ A) (p:ℤ) ∈ P.asIdeal at h
    simpa [algebraMap_int_eq] using h
  let x : A := ⟨1/(p:ℝ),hmem⟩
  have hx : (p:A)*x = 1 := by
    apply Subtype.ext
    change (p:ℝ)*(1/(p:ℝ))=1
    field_simp [Nat.cast_ne_zero.mpr hp.ne_zero]
  have h1 := P.asIdeal.mul_mem_left x hpm
  rw [mul_comm,hx] at h1
  exact (P.asIdeal.notMem_of_isUnit isUnit_one) h1

#print axioms large_prime_over
#print axioms large_inverse_not_mem
end FiniteQuantumNoUnit

