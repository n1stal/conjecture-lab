module
public import PowerWeight
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Tactic.Ring
@[expose] public section
namespace BinaryTwoClub
open Classical Finset Matrix Polynomial
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false
variable {K:Type*} [Field K] [CharP K 2]

theorem principal_empty {ι:Type*} [DecidableEq ι] [Fintype ι](A:Matrix ι ι K):
    principal A ∅=1 := by
  unfold principal
  exact Matrix.det_isEmpty

theorem principal_singleton {ι:Type*} [DecidableEq ι] [Fintype ι](A:Matrix ι ι K)(i : ι):
    principal A {i}=A i i := by
  letI : Unique ↥({i}:Finset ι) := {
    default:=⟨i,mem_singleton_self i⟩
    uniq:=by intro j; apply Subtype.ext; exact mem_singleton.mp j.property }
  unfold principal
  rw [Matrix.det_unique]
  rfl

theorem powerWeight_le_total {n:ℕ}(S:Finset (Fin n)) : powerWeight S≤2^n-1 := by
  rw [←powerWeight_univ]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _=>Nat.zero_le _

theorem dickson_coeff_high {n:ℕ}(A:Matrix (Fin n) (Fin n) K)(k:ℕ)(hk:2^n-1<k):
    (dicksonPolynomial A).coeff k=0 := by
  rw [dickson_expansion,Polynomial.finsetSum_coeff]
  apply sum_eq_zero
  intro S _
  rw [coeff_monomial,Finsupp.single_apply,ite_eq_right]
  exact (ne_of_lt ((powerWeight_le_total Sᶜ).trans_lt hk))

theorem dickson_coeff_head {n:ℕ}(A:Matrix (Fin n) (Fin n) K):
    (dicksonPolynomial A).coeff (2^n-1)=1 := by
  have h:=dickson_coeff A ∅
  rw [compl_empty,powerWeight_univ,principal_empty] at h
  exact h

theorem dickson_coeff_singleton {n:ℕ}(A:Matrix (Fin n) (Fin n) K ) (i:Fin n):
    (dicksonPolynomial A).coeff (2^n-1-2^i.val)=A i i := by
  have h:=dickson_coeff A {i}
  rw [powerWeight_compl,principal_singleton] at h
  simpa [powerWeight] using h

theorem club_cubic (u v:K):
    (X+C u)*(X+C v)*(X+C (u+v)) =
      X^3+C (u^2+u*v+v^2)*X+C (u*v*(u+v)) := by
  simp only [map_add,map_mul,map_pow]
  have htwo : (2:K[X])=0 := CharTwo.two_eq_zero
  ring_nf
  have hthree : (3:K[X])=1 := by calc
    (3:K[X])=2+1:=by norm_num
    _=1:=by rw [htwo,zero_add]
  simp [htwo,hthree]

theorem club_square (w:K): (X+C w)^2=X^2+C (w^2) := by
  simp only [map_pow]
  have htwo : (2:K[X])=0 := CharTwo.two_eq_zero
  ring_nf
  simp [htwo]

theorem club_collision_square {n:ℕ}(hn:6≤n)(A:Matrix (Fin n) (Fin n) K)
    (hF:∀ i j:Fin n,j.val=i.val+1→A j j=(A i i)^2)(u v w:K)
    (h:(dicksonPolynomial A)*((X+C u)*(X+C v)*(X+C (u+v))) =
      (X^(2^n)+X)*(X+C w)^2) : w^2=u^2+u*v+v^2 := by
  let N:ℕ:=2^n
  have hN:64≤N:=Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hn
  let D:=dicksonPolynomial A
  let d:=u^2+u*v+v^2
  let e:=u*v*(u+v)
  have hh:D*X^3+C d*(D*X)+C e*D = X^(N+2)+C (w^2)*X^N+X^3+C (w^2)*X := by
    rw [club_cubic,club_square] at h
    calc
      _ = D*(X^3+C d*X+C e) := by ring
      _ = (X^N+X)*(X^2+C (w^2)) := h
      _ = _ := by rw [pow_add]; ring
  have hh' : D*X^3+C d*(D*X^1)+C e*D = X^(N+2)+C (w^2)*X^N+X^3+C (w^2)*X^1 := by simpa only [pow_one] using hh
  let i:Fin n:=⟨0,by omega⟩
  let j:Fin n:=⟨1,by omega⟩
  have hi : D.coeff (N-2)=A i i := by
    have hi:=dickson_coeff_singleton A i
    change D.coeff (N-1-1)=A i i at hi
    convert hi using 1
  have hj : D.coeff (N-3)=A j j := by
    have hj:=dickson_coeff_singleton A j
    change D.coeff (N-1-2)=A j j at hj
    convert hj using 1
  have hhead : D.coeff (N-1)=1 := dickson_coeff_head A
  have hzero(k:ℕ)(hk:N-1<k):D.coeff k=0 := dickson_coeff_high A k hk
  have h₁:=congrArg (fun p:K[X]=>p.coeff (N+1)) hh'

  simp only [coeff_add,coeff_mul_X_pow',coeff_C_mul,coeff_X_pow,coeff_X,coeff_C] at h₁
  simp only [ite_eq_left (show 3≤N+1 by omega),show N+1-3=N-2 by omega,
    show N+1-1=N by omega, hzero N (by omega),hzero (N+1) (by omega),
    ite_eq_right (show N+1≠N+2 by omega),ite_eq_left (show N≤N+1 by omega),
    show N+1-N=1 by omega,show N≠0 by omega, ite_eq_right (show 1≠0 by decide),
    ite_eq_right (show N+1≠3 by omega),ite_eq_right (show N+1≠1 by omega),
    ite_eq_left (show 1≤N+1 by omega),
    mul_zero,add_zero,zero_add] at h₁
  have ha : A i i=0:=hi.symm.trans h₁
  have hb : A j j=0:=by rw [hF i j rfl,ha,zero_pow (by decide)]
  have h₂:=congrArg (fun p:K[X]=>p.coeff N) hh'

  simp only [coeff_add,coeff_mul_X_pow',coeff_C_mul,coeff_X_pow,coeff_X,coeff_C] at h₂
  simp only [ite_eq_left (show 3≤N by omega), hzero N (by omega),
    ite_eq_right (show N≠N+2 by omega),ite_eq_left (show N≤N by omega),Nat.sub_self,ite_eq_left rfl,
    ite_eq_left (show 1≤N by omega),show N-3=N-1-2 by omega,show N-1≠0 by omega,show N-3=N-3 by rfl,
    ite_eq_right (show N≠3 by omega),ite_eq_right (show N≠1 by omega),
    hhead,hj,hb,mul_zero,zero_add,add_zero,mul_one] at h₂
  rw [←(show N-3=N-1-2 by omega),hj,hb] at h₂
  simp at h₂
  exact h₂.symm

#print axioms club_collision_square
end
end BinaryTwoClub
