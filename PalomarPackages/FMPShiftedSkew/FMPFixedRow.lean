module
public import FMPLinearPositive
@[expose] public section
open Finset Polynomial FMP FMPAlgebra Matrix
namespace FMPInverse
noncomputable section
open scoped Classical

def fixedCount (L M:ℕ→ℕ)(r n i:ℕ):ℕ :=
  ∑ k∈Ico r (n-1), Fintype.card (DescSet (uL L) (mM M r) i (k-i) (L 0+1))

theorem Rvector_fixed (L M:ℕ→ℕ)(r n:ℕ)(i:Fin (n-1))(hi:i.val < r):
    Rvector (uL L) (mM M r) (L 0+1) r (n-1) i =
      (-1:ℚ)^(r-i.val)*(fixedCount L M r n i.val:ℚ) := by
  unfold Rvector Matrix.vecMul dotProduct fixedCount
  change (∑ k:Fin (n-1),target r (n-1) k*Ientry (uL L) (mM M r) (L 0+1) k.val i.val)=_
  simp only [target]
  rw [Fin.sum_univ_eq_sum_range (fun k=>
      (if r ≤ k then (-1:ℚ)^(k-r) else 0)*Ientry (uL L) (mM M r) (L 0+1) k i.val)]
  have hs:Ico r (n-1)⊆range (n-1):=fun k hk=>mem_range.mpr (mem_Ico.mp hk).2
  rw [←sum_subset hs]
  · push_cast
    rw [mul_sum]
    apply sum_congr rfl
    intro k hk
    have hk':=mem_Ico.mp hk
    rw [ite_eq_left hk'.1,Ientry,ite_eq_left (by omega)]
    rw [Fintype.card_congr (descEquiv (u:=uL L) (m:=mM M r) (off:=i.val) (N:=k-i.val) (K:=L 0+1))]
    rw [←mul_assoc,←pow_add,show k-r+(k-i.val)=2*(k-r)+(r-i.val) by omega,pow_add,pow_mul]
    norm_num
  · intro k hk hn
    have hr:¬r ≤ k:=by
      intro h
      exact hn (mem_Ico.mpr ⟨h,mem_range.mp hk⟩)
    simp [hr]

theorem rowPolynomial_fixed (p d:ℕ)(hp:p ≤ d):
    rowPolynomial (p:ℤ) d = X^(d-p)*(X-1:ℚ[X])^p := by
  ext k
  rw [rowPolynomial_coeff,coeff_X_pow_mul']
  by_cases hk:k<d-p
  · rw [ite_eq_left (show k≤d by omega),ite_eq_right (show ¬d-p≤k by omega)]
    unfold signedChoose
    rw [Int.cast_natCast,Ring.choose_natCast,Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero,mul_zero]
  · rw [ite_eq_left (show d-p≤k by omega)]
    have hcast: (X-1:ℚ[X])=X+C (-1):=by simp [sub_eq_add_neg]
    rw [hcast,coeff_X_add_C_pow]
    by_cases hd:k≤d
    · rw [ite_eq_left hd,signedChoose,Int.cast_natCast,Ring.choose_natCast]
      rw [show p-(k-(d-p))=d-k by omega,show k-(d-p)=p-(d-k) by omega,Nat.choose_symm (by omega)]
    · rw [ite_eq_right hd,Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero,mul_zero]

theorem signed_fixed_poly (p d:ℕ)(hp:p ≤ d):
    C ((-1:ℚ)^(p+1))*rowPolynomial (p:ℤ) d =
      -(X^(d-p)*(1-X:ℚ[X])^p) := by
  rw [rowPolynomial_fixed p d hp]
  have he : (X-1:ℚ[X]) = C (-1)*(1-X) := by simp
  rw [he,mul_pow,←map_pow]
  have hh:(-1:ℚ)^(p+1)*(-1)^p=-1:=by rw [pow_succ]; nlinarith [sign_square p]
  calc
    _ = C ((-1:ℚ)^(p+1)*(-1)^p)*(X^(d-p)*(1-X)^p) := by rw [map_mul]; ring
    _ = _ := by rw [hh]; simp

theorem fixedPolynomial_sum (L M:ℕ→ℕ)(r n:ℕ)
    (_hpos:∀i<n,0<L i)(hsize:∀i<r,r-i-1≤L (i+1)-1):
    fixedPolynomial L M r n =
      -(∑i:Fin (n-1),if i.val < r then C (fixedCount L M r n i.val:ℚ)*
        (X^(L (i.val+1)-1-(r-i.val-1))*(1-X:ℚ[X])^(r-i.val-1)) else 0) := by
  unfold fixedPolynomial
  rw [←sum_neg_distrib]
  apply sum_congr rfl
  intro i hi
  by_cases hr:i.val < r
  · rw [ite_eq_left hr,ite_eq_left hr,Rvector_fixed L M r n i hr,map_mul]
    have he: ((r:ℤ)-i.val-1)=((r-i.val-1:ℕ):ℤ):=by
      rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega)];simp
    rw [he,show r-i.val=(r-i.val-1)+1 by omega]
    simp only [Nat.add_sub_cancel]
    rw [show C ((-1:ℚ)^(r-i.val-1+1))*C (fixedCount L M r n i.val:ℚ) *
      rowPolynomial ((r-i.val-1:ℕ):ℤ) (L (i.val+1)-1) =
      C (fixedCount L M r n i.val:ℚ)*(C ((-1:ℚ)^(r-i.val-1+1))*
      rowPolynomial ((r-i.val-1:ℕ):ℤ) (L (i.val+1)-1)) by ring,
      signed_fixed_poly _ _ (hsize _ hr)]
    ring
  · simp [hr]

#print axioms fixedPolynomial_sum
end
end FMPInverse
