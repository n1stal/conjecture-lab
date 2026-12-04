module

public import CycleCounts
public import CycleOrbits
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Data.Int.GCD
public import Mathlib.Data.Nat.Prime.Basic

@[expose] public section
noncomputable section
namespace FixedPermutation
open scoped BigOperators
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-- Finite Bézout identity, with one actual integer coefficient for each
cycle; not merely a rational affine representation. -/
lemma finset_gcd_bezout {ι : Type*} (d : ι→ℕ) (s : Finset ι) :
    ∃ z : ι→ℤ, ∑ i ∈ s,(d i:ℤ)*z i=((s.gcd d:ℕ):ℤ) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _=>0,by simp⟩
  | @insert a s ha ih =>
    obtain ⟨z,hz⟩:=ih
    let g:=s.gcd d
    let A:=Nat.gcdA (d a) g
    let B:=Nat.gcdB (d a) g
    let z' : ι→ℤ := fun i=>if i=a then A else z i*B
    refine ⟨z',?_⟩
    have htail : ∑ i ∈ s,(d i:ℤ)*z' i=(g:ℤ)*B := by
      calc
        _ = ∑ i ∈ s,((d i:ℤ)*z i)*B := by
          apply Finset.sum_congr rfl
          intro i hi
          have hia:i≠a:=fun e=>ha (e ▸ hi)
          simp only [z',ite_eq_right hia,mul_assoc]
        _ = (∑ i ∈ s,(d i:ℤ)*z i)*B := (Finset.sum_mul ..).symm
        _ = _ := by rw [hz]
    rw [Finset.sum_insert ha,Finset.gcd_insert,gcd_eq_nat_gcd,htail]
    have hza:z' a=A:=by simp [z']
    rw [hza]
    exact (Nat.gcd_eq_gcd_ab (d a) g).symm

/-- Exact integral representability of a target volume. -/
theorem int_sum_iff_gcd_dvd {ι : Type*} [Fintype ι] (d : ι→ℕ) (N : ℕ) :
    (∃ z : ι→ℤ, ∑ i,(d i:ℤ)*z i=(N:ℤ)) ↔ (Finset.univ.gcd d) ∣ N := by
  classical
  constructor
  · rintro ⟨z,hz⟩
    have hg : (↑(Finset.univ.gcd d):ℤ) ∣ ∑ i,(d i:ℤ)*z i := by
      apply Finset.dvd_sum
      intro i hi
      exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr (Finset.gcd_dvd hi)) _
    rw [hz] at hg
    exact Int.natCast_dvd_natCast.mp hg
  · intro h
    obtain ⟨k,hk⟩:=h
    obtain ⟨z,hz⟩:=finset_gcd_bezout d (Finset.univ:Finset ι)
    refine ⟨fun i=>z i*(k:ℤ),?_⟩
    calc
      _ = ∑ i,((d i:ℤ)*z i)*(k:ℤ) := by simp only [mul_assoc]
      _ = (∑ i,(d i:ℤ)*z i)*(k:ℤ) := (Finset.sum_mul ..).symm
      _ = (N:ℤ) := by rw [hz,hk,Nat.cast_mul]

/-- The integer cycle-count criterion is exactly that the gcd of the cycle
lengths be a power of two (including 1). -/
theorem integer_counts_iff_power_two {ι : Type*} [Fintype ι] (d : ι→ℕ) :
    (∃ n:ℕ,∃ z:ι→ℤ, ∑ i,(d i:ℤ)*z i=(2:ℤ)^n) ↔
      ∃ r:ℕ, Finset.univ.gcd d=2^r := by
  constructor
  · rintro ⟨n,z,hz⟩
    have hz' : ∑ i,(d i:ℤ)*z i=((2^n:ℕ):ℤ) := by simpa only [Nat.cast_pow,Nat.cast_ofNat] using hz
    have hd := (int_sum_iff_gcd_dvd d (2^n)).mp ⟨z,hz'⟩
    obtain ⟨r,_,hr⟩:=(Nat.dvd_prime_pow Nat.prime_two).mp hd
    exact ⟨r,hr⟩
  · rintro ⟨r,hr⟩
    have hd : Finset.univ.gcd d ∣ 2^r := by rw [hr]
    obtain ⟨z,hz⟩:=(int_sum_iff_gcd_dvd d (2^r)).mpr hd
    exact ⟨r,z,by simpa only [Nat.cast_pow,Nat.cast_ofNat] using hz⟩

theorem orbit_integer_counts_iff {C : Type*} [Fintype C] [Nonempty C] [DecidableEq C]
    (π : Equiv.Perm C) :
    (∃ n:ℕ,∃ z:Orbit π→ℤ, ∑ o,(orbLen π o:ℤ)*z o=(2:ℤ)^n) ↔
      ∃ r:ℕ, Finset.univ.gcd (orbLen π)=2^r :=
  integer_counts_iff_power_two (orbLen π)

#print axioms finset_gcd_bezout
#print axioms int_sum_iff_gcd_dvd
#print axioms integer_counts_iff_power_two
#print axioms orbit_integer_counts_iff
end FixedPermutation
