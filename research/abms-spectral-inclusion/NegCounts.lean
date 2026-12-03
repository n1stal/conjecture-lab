module
public import NegStatement

@[expose] public section
open Matrix Finset Complex
open scoped BigOperators ComplexOrder ComplexConjugate
namespace AbsoluteNegativity
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 700000

theorem row_match_sum {m n:ℕ}(hmn:m≤n)(i:Fin m)(c:ℂ):
    (∑j:Fin n,if i.val=j.val then c else 0)=c:=by
  let j0:Fin n:=⟨i.val,lt_of_lt_of_le i.isLt hmn⟩
  have he(j:Fin n):i.val=j.val↔j=j0:=by
    constructor
    · intro h;apply Fin.ext;exact h.symm
    · intro h;subst j;rfl
  simp_rw [he]
  simp

theorem sum_diagonal_weight {m n:ℕ}(hmn:m≤n)(f:Fin m→ℂ):
    (∑p:Fin m×Fin n,if p.1.val=p.2.val then f p.1 else 0)=∑i,f i:=by
  rw [Fintype.sum_prod_type]
  exact sum_congr rfl fun i _=>row_match_sum hmn i (f i)

theorem sum_lt_nat {m k:ℕ}(hk:k≤m):
    (∑i:Fin m,if i.val<k then (1:ℂ) else 0)=(k:ℂ):=by
  rw [Finset.sum_ite]
  simp [Fin.card_filter_val_lt,Nat.min_eq_right hk]

theorem sum_eq_nat {m k:ℕ}(hk:k<m)(c:ℂ):
    (∑i:Fin m,if i.val=k then c else 0)=c:=by
  let i0:Fin m:=⟨k,hk⟩
  have he(i:Fin m):i.val=k↔i=i0:=by
    constructor
    · intro h;apply Fin.ext;exact h
    · intro h;subst i;rfl
  simp_rw [he]
  simp

theorem sum_tail_nat {m k:ℕ}(hk:k≤m):
    (∑i:Fin m,if k ≤ i.val then (1:ℂ) else 0)=((m-k:ℕ):ℂ):=by
  have hs:(∑i:Fin m,if k ≤ i.val then (1:ℂ) else 0)+
      (∑i:Fin m,if i.val<k then (1:ℂ) else 0)=(m:ℂ):=by
    rw [←sum_add_distrib]
    have e(i:Fin m):((if k ≤ i.val then (1:ℂ) else 0)+(if i.val<k then 1 else 0))=1:=by
      split_ifs <;> first | omega | norm_num
    simp [e]
  rw [sum_lt_nat hk] at hs
  rw [Nat.cast_sub hk]
  exact eq_sub_of_add_eq hs

theorem sum_copyVec {k m n:ℕ}(hk:k<m)(hmn:m≤n):
    (∑p,copyVec k m n p)=((k:ℂ)+1):=by
  unfold copyVec
  have e(p:Fin m×Fin n):(if p.1.val=p.2.val∧p.1.val≤k then (1:ℂ) else 0)=
      (if p.1.val=p.2.val then if p.1.val<k+1 then 1 else 0 else 0):=by
    split_ifs <;> first | omega | rfl
  calc
    _=∑p:Fin m×Fin n,if p.1.val=p.2.val then if p.1.val<k+1 then 1 else 0 else 0:=
      sum_congr rfl fun i _=>e i
    _=∑i:Fin m,if i.val<k+1 then (1:ℂ) else 0:=
      sum_diagonal_weight hmn (fun i=>if i.val<k+1 then 1 else 0)
    _=((k:ℂ)+1):=by rw [sum_lt_nat (by omega:k+1≤m),Nat.cast_add,Nat.cast_one]

theorem copy_star (k m n:ℕ)(p:Fin m×Fin n):conj (copyVec k m n p)=copyVec k m n p:=by
  unfold copyVec;split_ifs<;>simp

theorem copy_square (k m n:ℕ)(p:Fin m×Fin n):
    copyVec k m n p*copyVec k m n p=copyVec k m n p:=by
  unfold copyVec;split_ifs<;>simp

theorem copy_mass {k m n:ℕ}(hk:k<m)(hmn:m≤n):
    star (copyVec k m n) ⬝ᵥ copyVec k m n=((k:ℂ)+1):=by
  unfold dotProduct
  simp_rw [Pi.star_apply,star_def,copy_star,copy_square]
  exact sum_copyVec hk hmn

theorem noise_star (k m n:ℕ)(p:Fin m×Fin n):conj (noiseDiag k m n p)=noiseDiag k m n p:=by
  unfold noiseDiag;split_ifs<;>simp

theorem noise_square(k m n:ℕ)(p:Fin m×Fin n):
    noiseDiag k m n p*noiseDiag k m n p=noiseDiag k m n p:=by
  unfold noiseDiag;split_ifs<;>simp

theorem noise_copy_zero (k m n:ℕ)(p:Fin m×Fin n):
    noiseDiag k m n p*copyVec k m n p=0:=by
  unfold noiseDiag copyVec
  split_ifs with h g<;>simp_all<;>omega

theorem noise_split(k m n:ℕ)(p:Fin m×Fin n):
    noiseDiag k m n p=(if k ≤ p.1.val then 1 else 0)-
      (if p.1.val=k∧p.2.val=k then 1 else 0):=by
  unfold noiseDiag;split_ifs <;> first | omega | norm_num

theorem sum_noiseDiag {k m n:ℕ}(hk:k<m)(hmn:m≤n):
    (∑p,noiseDiag k m n p)=(n:ℂ)*((m-k:ℕ):ℂ)-1:=by
  simp_rw [noise_split]
  rw [sum_sub_distrib]
  congr 1
  · rw [Fintype.sum_prod_type]
    have e(i:Fin m):(∑_j:Fin n,if k ≤ i.val then (1:ℂ) else 0)=
        (n:ℂ)*(if k ≤ i.val then 1 else 0):=by
      rw [Finset.sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    simp_rw [e]
    rw [←mul_sum,sum_tail_nat hk.le]
  · rw [Fintype.sum_prod_type]
    have e(i:Fin m):(∑j:Fin n,if i.val=k∧j.val=k then (1:ℂ) else 0)=
        if i.val=k then 1 else 0:=by
      by_cases h:i.val=k
      · simp only [h,true_and,ite_true]
        exact sum_eq_nat (lt_of_lt_of_le hk hmn) 1
      · simp [h]
    simp_rw [e]
    exact sum_eq_nat hk 1

#print axioms sum_copyVec
#print axioms sum_noiseDiag
end
end AbsoluteNegativity
