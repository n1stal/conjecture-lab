module
public import Mathlib.Algebra.Polynomial.Expand
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Tactic.Ring
@[expose] public section
namespace BinaryTwoClub
open Classical Finset Polynomial
noncomputable section
set_option linter.unusedSectionVars false
variable {K:Type*} [Field K] [CharP K 2]

def Agree (N:ℕ)(P Q:K[X]) : Prop := ∀ i<N,P.coeff i=Q.coeff i

theorem agree_refl (N:ℕ)(P:K[X]) : Agree N P P := fun _ _=>rfl
theorem agree_symm {N:ℕ}{P Q:K[X]}(h:Agree N P Q):Agree N Q P := fun i hi=>(h i hi).symm
theorem agree_trans {N:ℕ}{P Q R:K[X]}(h:Agree N P Q)(g:Agree N Q R):Agree N P R := fun i hi=>(h i hi).trans (g i hi)

theorem agree_mul {N:ℕ}{P Q R S:K[X]}(h:Agree N P Q)(g:Agree N R S):Agree N (P*R) (Q*S) := by
  intro i hi
  rw [coeff_mul,coeff_mul]
  apply sum_congr rfl
  intro p hp
  have he:=Finset.mem_antidiagonal.mp hp
  rw [h _ (by omega),g _ (by omega)]

theorem agree_map {N:ℕ}{P Q:K[X]}(h:Agree N P Q)(f:K→+*K) :
    Agree N (P.map f) (Q.map f) := by
  intro i hi
  simp [coeff_map,h i hi]

theorem agree_contract {N M:ℕ}{P Q:K[X]}(h:Agree N P Q)(hN:2*M≤N+1):
    Agree M (contract 2 P) (contract 2 Q) := by
  intro i hi
  rw [coeff_contract (by decide),coeff_contract (by decide)]
  exact h _ (by omega)

theorem agree_cancel_right {N:ℕ}{P Q R:K[X]}(hR:R.coeff 0=1)(h:Agree N (P*R) (Q*R)) :
    Agree N P Q := by
  intro i hi
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    have he:=h i hi
    rw [coeff_mul,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,sum_range_succ,sum_range_succ] at he
    simp only [Nat.sub_self,hR,mul_one] at he
    have hs:(∑ j∈range i,P.coeff j*R.coeff (i-j))=
        ∑ j∈range i,Q.coeff j*R.coeff (i-j) := by
      apply sum_congr rfl
      intro j hj
      rw [ih j (mem_range.mp hj) (lt_trans (mem_range.mp hj) hi)]
    rw [hs] at he
    exact add_left_cancel he

theorem square_expand (P:K[X]) :
    P^2 = expand K 2 (P.map (frobenius K 2)) := by
  rw [←map_frobenius_expand 2 P,map_expand]

theorem contract_square (P:K[X]) : contract 2 (P^2)=P.map (frobenius K 2) := by
  rw [square_expand]
  exact contract_expand (p:=2) (by decide)

theorem even_coeff_extract (N M:ℕ)(D F J:K[X])
    (hN:2*M≤N+1)(hJ:J.coeff 0=1)
    (h:Agree N (D*F) (expand K 2 J))
    (hd:∀ s<M,D.coeff (2*s)=(D.coeff s)^2) :
    Agree M (contract 2 F) J := by
  have hc:Agree M (contract 2 D) (D.map (frobenius K 2)) := by
    intro i hi
    rw [coeff_contract (by decide),coeff_map,frobenius_def,mul_comm i 2,hd i hi]
  have hleft:Agree M ((contract 2 D)*(F.map (frobenius K 2)))
      ((D*F).map (frobenius K 2)) := by
    rw [Polynomial.map_mul]
    exact agree_mul hc (agree_refl _ _)
  have hmap := agree_map (N:=M) (f:=frobenius K 2) (fun i hi=>h i (by omega))
  rw [map_frobenius_expand] at hmap
  have h1:=agree_trans hleft hmap
  have h2 := agree_contract (agree_mul h (agree_refl N F)) hN
  rw [mul_assoc,←pow_two,square_expand,contract_mul_expand (by decide),
       mul_comm (expand K 2 J) F,contract_mul_expand (by decide)] at h2
  have h3 := agree_trans (agree_symm h2) h1
  rw [pow_two] at h3
  exact agree_cancel_right hJ h3

end
end BinaryTwoClub
