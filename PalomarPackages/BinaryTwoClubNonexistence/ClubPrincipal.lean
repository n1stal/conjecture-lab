module
public import ClubCoefficients
@[expose] public section
namespace BinaryTwoClub
open Classical Finset Matrix Polynomial
noncomputable section
set_option linter.unusedSectionVars false
variable {K:Type*} [Field K] [CharP K 2]

def geomClub (N:ℕ)(r:K):K[X] := (∑ j∈range N, C (r^j)*X^(N-1-j))+1

theorem geomClub_mul (N:ℕ)(r:K)(h:r^N=r): (X+C r)*geomClub N r=X^N+X := by
  have hg:=geom_sum₂_mul (C r) (X:K[X]) N
  simp only [←map_pow] at hg
  rw [h,CharTwo.sub_eq_add,CharTwo.sub_eq_add] at hg
  unfold geomClub
  calc
    _ = (∑ j∈range N,C (r^j)*X^(N-1-j))*(C r+X)+(X+C r) := by ring
    _ = X^N+X := by rw [hg]; ring_nf; simp [CharTwo.two_eq_zero]

theorem geomClub_coeff (N k:ℕ)(r:K)(hk:0<k)(hkN:k≤N-1):
    (geomClub N r).coeff k=r^(N-1-k) := by
  unfold geomClub
  rw [coeff_add,coeff_one,ite_eq_right (ne_of_gt hk),add_zero,Polynomial.finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [sum_eq_single (N-1-k)]
  · rw [ite_eq_left (show k=N-1-(N-1-k) by omega)]
  · intro j hj hne
    have hjN:=mem_range.mp hj
    rw [ite_eq_right (show k≠N-1-j by omega)]
  · intro hnot
    exact False.elim (hnot (mem_range.mpr (by omega)))

theorem club_polynomial_geoms {n:ℕ}(hn:6≤n)(A:Matrix (Fin n) (Fin n) K)
    (hF:∀ i j:Fin n,j.val=i.val+1→A j j=(A i i)^2)(u v w:K)
    (hpow:∀ r:K,r^(2^n)=r)
    (h:(dicksonPolynomial A)*((X+C u)*(X+C v)*(X+C (u+v))) =
      (X^(2^n)+X)*(X+C w)^2) :
    dicksonPolynomial A=geomClub (2^n) u+geomClub (2^n) v+geomClub (2^n) (u+v) := by
  have hs:=club_collision_square hn A hF u v w h
  let N:=2^n
  let a:K[X]:=X+C u
  let b:K[X]:=X+C v
  let c:K[X]:=X+C (u+v)
  have ha:a≠0:=by dsimp [a]; exact X_add_C_ne_zero u
  have hb:b≠0:=by dsimp [b]; exact X_add_C_ne_zero v
  have hc:c≠0:=by dsimp [c]; exact X_add_C_ne_zero (u+v)
  apply mul_right_cancel₀ (show a*b*c≠0 from mul_ne_zero (mul_ne_zero ha hb) hc)
  change dicksonPolynomial A * (a*b*c) = _
  rw [show dicksonPolynomial A*(a*b*c)=(X^N+X)*(X+C w)^2 from h]
  have h₁: a*geomClub N u=X^N+X:=geomClub_mul N u (hpow u)
  have h₂: b*geomClub N v=X^N+X:=geomClub_mul N v (hpow v)
  have h₃: c*geomClub N (u+v)=X^N+X:=geomClub_mul N (u+v) (hpow _)
  calc
    _ = (X^N+X)*(b*c+a*c+a*b) := by
      congr 1
      rw [club_square,hs]
      simp only [a,b,c,map_add,map_mul,map_pow]
      ring_nf
      have htwo : (2:K[X])=0 := CharTwo.two_eq_zero
      have hthree : (3:K[X])=1 := by calc
        (3:K[X])=2+1:=by norm_num
        _=1:=by rw [htwo,zero_add]
      have hfour : (4:K[X])=0 := by calc
        (4:K[X])=2+2:=by norm_num
        _=0:=by rw [htwo,zero_add]
      simp [hthree,hfour]
    _ = (a*geomClub N u)*(b*c)+(b*geomClub N v)*(a*c)+(c*geomClub N (u+v))*(a*b) := by rw [h₁,h₂,h₃]; ring
    _ = _ := by ring

theorem club_principal {n:ℕ}(hn:6≤n)(A:Matrix (Fin n) (Fin n) K)
    (hF:∀ i j:Fin n,j.val=i.val+1→A j j=(A i i)^2)(u v w:K)
    (hpow:∀ r:K,r^(2^n)=r)
    (h:(dicksonPolynomial A)*((X+C u)*(X+C v)*(X+C (u+v))) =
      (X^(2^n)+X)*(X+C w)^2) (S:Finset (Fin n))(hS:S≠univ) :
    principal A S=u^(powerWeight S)+v^(powerWeight S)+(u+v)^(powerWeight S) := by
  have hpos:0<powerWeight Sᶜ:=by
    have hne:Sᶜ.Nonempty:=by
      rw [nonempty_iff_ne_empty]; intro hc; exact hS (by simpa using congrArg Compl.compl hc)
    obtain ⟨i,hi⟩:=hne
    unfold powerWeight
    have hh : 2^i.val≤∑j∈Sᶜ,2^j.val:=single_le_sum (f:=fun j : Fin n=>2^j.val) (fun _ _=>Nat.zero_le _) hi
    exact lt_of_lt_of_le (pow_pos (by decide : 0 < (2:ℕ)) i.val) hh
  have hk:=powerWeight_le_total Sᶜ
  have hs:=powerWeight_le_total S
  rw [←dickson_coeff A S,club_polynomial_geoms hn A hF u v w hpow h,coeff_add,coeff_add,
    geomClub_coeff _ _ _ hpos hk,geomClub_coeff _ _ _ hpos hk,geomClub_coeff _ _ _ hpos hk,
    powerWeight_compl,show 2^n-1-(2^n-1-powerWeight S)=powerWeight S by omega]

#print axioms club_principal
end
end BinaryTwoClub
