module
public import OscRecurrence
@[expose] public section
namespace Oscillation
open scoped BigOperators

theorem divisorSum_natDivisors (f:ℕ→ℤ) (r:ℕ) (hr:0<r) :
    divisorSum f r=∑ s∈r.divisors,f s := by
  unfold divisorSum
  congr 1
  ext s
  simp only [Finset.mem_filter,Finset.mem_range,Nat.mem_divisors]
  constructor
  · rintro ⟨_,_,hd⟩
    exact ⟨hd,by omega⟩
  · rintro ⟨hd,_⟩
    have hpos:=Nat.pos_of_dvd_of_pos hd hr
    have hle:=Nat.le_of_dvd hr hd
    exact ⟨by omega,hpos,hd⟩

theorem even_inversion (r:ℕ) (hr:0<r) :
    evenMu r=∑ x∈r.divisorsAntidiagonal, ArithmeticFunction.moebius x.1 * evenSum x.2 := by
  have h : ∀ n>0, ∑ i∈n.divisors,evenMu i=evenSum n := by
    intro n hn
    rw [←divisorSum_natDivisors _ _ hn]
    exact (actual_exact_sums n (by omega)).1
  exact ((ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (f:=evenMu) (g:=evenSum)).mp h r hr).symm

theorem odd_inversion (r:ℕ) (hr:0<r) :
    oddMu r=∑ x∈r.divisorsAntidiagonal, ArithmeticFunction.moebius x.1 * oddSum x.2 := by
  have h : ∀ n>0, ∑ i∈n.divisors,oddMu i=oddSum n := by
    intro n hn
    rw [←divisorSum_natDivisors _ _ hn]
    exact (actual_exact_sums n (by omega)).2
  exact ((ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (f:=oddMu) (g:=oddSum)).mp h r hr).symm

theorem phi_inversion (r:ℕ) (hr:0<r) :
    ∑ x∈r.divisorsAntidiagonal, ArithmeticFunction.moebius x.1*(x.2:ℤ) = (r.totient:ℤ) := by
  have h : ∀ (n:ℕ), 0<n → ∑ i∈n.divisors,(i.totient:ℤ)=(n:ℤ) := by
    intro n _
    exact_mod_cast Nat.sum_totient n
  exact (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq
    (f:=fun i:ℕ=>(i.totient:ℤ)) (g:=fun i:ℕ=>(i:ℤ))).mp h r hr

theorem even_closed_form (r:ℕ) (hr:0<r) :
    evenMu r=jordan2 r-2*(r.totient:ℤ)+residueCorrection r 1 := by
  rw [even_inversion r hr]
  unfold jordan2 residueCorrection
  have he : (∑ x∈r.divisorsAntidiagonal, ArithmeticFunction.moebius x.1*evenSum x.2) =
      ∑ x∈r.divisorsAntidiagonal, (ArithmeticFunction.moebius x.1*(x.2:ℤ)^2 -
        2*(ArithmeticFunction.moebius x.1*(x.2:ℤ))+
        ArithmeticFunction.moebius x.1*(if x.2%3=1 then 1 else 0)) := by
    apply Finset.sum_congr rfl
    intro x _
    unfold evenSum
    ring
  rw [he,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,phi_inversion r hr]

theorem odd_closed_form (r:ℕ) (hr:0<r) :
    oddMu r=jordan2 r-(r.totient:ℤ)-residueCorrection r 2 := by
  rw [odd_inversion r hr]
  unfold jordan2 residueCorrection
  have he : (∑ x∈r.divisorsAntidiagonal, ArithmeticFunction.moebius x.1*oddSum x.2) =
      ∑ x∈r.divisorsAntidiagonal, (ArithmeticFunction.moebius x.1*(x.2:ℤ)^2 -
        ArithmeticFunction.moebius x.1*(x.2:ℤ)-
        ArithmeticFunction.moebius x.1*(if x.2%3=2 then 1 else 0)) := by
    apply Finset.sum_congr rfl
    intro x _
    unfold oddSum
    ring
  rw [he,Finset.sum_sub_distrib,Finset.sum_sub_distrib,phi_inversion r hr]

#print axioms even_closed_form
#print axioms odd_closed_form
end Oscillation
