import DenseFCUnionGate
import Mathlib.Tactic.Ring.Basic
import Mathlib.Tactic.NormNum

/-! Source-only exact dyadic arithmetic for the dense pure-cube FC theorem.
No logarithmic approximation, entropy, or solver is involved. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace UCSizeStability.DenseFC
open Finset EcclesDimensionFree EcclesDimensionFree.Elem Hered
open scoped BigOperators
noncomputable section

theorem W_half_bound (n m:ℕ) (hm:m≤2^n) : 2*W m≤n*m := by
  induction n generalizing m with
  | zero =>
    have h:m≤1 := by simpa using hm
    by_cases hm0:m=0
    · subst m; simp [W]
    have hm1:m=1:=by omega
    subst m
    have hW:2*W 1=0:=by simp [W]
    simp [hW]
  | succ n ih =>
    by_cases hlo:m≤2^n
    · exact (ih m hlo).trans (Nat.mul_le_mul_right m (by omega))
    let P:=2^n
    let c:=m-P
    have hp : 0<P := Nat.two_pow_pos n
    have hmp : m=P+c := by dsimp [c,P];omega
    have hm2 : m≤2*P := by simpa [P,pow_succ,Nat.mul_comm] using hm
    have hc : c≤P := by omega
    have hW:=W_top n c hc
    change W (P+c)=W P+W c+c at hW
    rw [←hmp] at hW
    have hP : 2*W P=n*P := W_pow n
    have hC:=ih c hc
    have hsum : n*m=n*P+n*c := by rw [hmp,Nat.mul_add]
    have hleft : 2*W m=n*P+2*W c+2*c := by
      rw [hW,Nat.mul_add,Nat.mul_add,hP]
    have hbound : 2*c≤m := by omega
    calc
      2*W m=n*P+2*W c+2*c := hleft
      _≤n*P+n*c+2*c := Nat.add_le_add_right (Nat.add_le_add_left hC _) _
      _≤n*P+n*c+m := Nat.add_le_add_left hbound _
      _=(n+1)*m := by rw [←hsum,Nat.add_mul,Nat.one_mul]

/-- The high-density bound: a binary colex initial segment of size at most
one third of a cube has average weight at most (n−2)/2. -/
theorem W_third_bound (n m:ℕ) (hm:3*m≤2^(n+2)) : 2*W m≤n*m := by
  induction n using Nat.strong_induction_on generalizing m with
  | ind n ih =>
    by_cases hm0:m≤2^n
    · exact W_half_bound n m hm0
    have hn:2≤n := by
      by_contra h
      have hn' : n=0 ∨ n=1 := by omega
      rcases hn' with rfl|rfl <;> norm_num at hm0 hm <;> omega
    let P:=2^n
    let c:=m-P
    have hp:0<P:=Nat.two_pow_pos n
    have hM : 2^(n+2)=4*P := by rw [pow_add];simp [P,Nat.mul_comm]
    have hmp:m=P+c:=by dsimp [c,P];omega
    have hc3:3*c≤P:=by omega
    have hc:c≤P:=by omega
    have hcH:3*c≤2^((n-2)+2) := by rw [show n-2+2=n by omega];exact hc3
    have hC:=ih (n-2) (by omega) c hcH
    have hW:=W_top n c hc
    change W (P+c)=W P+W c+c at hW
    rw [←hmp] at hW
    have hP:2*W P=n*P:=W_pow n
    have hleft:2*W m=n*P+2*W c+2*c:=by
      rw [hW,Nat.mul_add,Nat.mul_add,hP]
    have hright:n*m=n*P+(n-2)*c+2*c:=by
      rw [hmp,Nat.mul_add]
      have he:(n-2)*c+2*c=n*c:=by rw [←Nat.add_mul,show n-2+2=n by omega]
      omega
    omega

theorem twice_le_pow (r:ℕ) : 2*r≤2^r := by
  induction r with
  | zero => simp
  | succ r ih =>
    by_cases hr:r=0
    · subst r;decide
    rw [pow_succ,Nat.mul_comm (2^r) 2,Nat.mul_succ]
    omega

theorem width_ge (r:ℕ) : r≤2^r-1 := by
  by_cases hr:r=0
  · simp [hr]
  have hh:=twice_le_pow r
  omega

theorem pay_width_row (j r:ℕ) (hj:1≤j) : 2^j*r≤(j-1)*2^j+2^r := by
  by_cases hr:r≤j-1
  · calc
      2^j*r≤2^j*(j-1) := Nat.mul_le_mul_left _ hr
      _=(j-1)*2^j := Nat.mul_comm _ _
      _≤(j-1)*2^j+2^r := Nat.le_add_right _ _
  let d:=r-(j-1)
  have hd:0<d:=by dsimp [d];omega
  have hrd:r=j-1+d:=by dsimp [d];omega
  have hjd:j=j-1+1:=by omega
  have hP:2^j=2^(j-1)*2:=by
    calc
      2^j=2^(j-1+1):=congrArg (fun k:ℕ=>2^k) hjd
      _=_:=by rw [pow_succ]
  have hp:2^r=2^(j-1)*2^d:=by
    calc
      2^r=2^(j-1+d):=congrArg (fun k:ℕ=>2^k) hrd
      _=_:=by rw [pow_add]
  have hh:=Nat.mul_le_mul_left (2^(j-1)) (twice_le_pow d)
  have h1:2^j*d≤2^r:=by
    rw [hP,hp,Nat.mul_assoc]
    exact hh
  rw [hrd,Nat.mul_add,Nat.mul_comm (2^j) (j-1)]
  rw [hrd] at h1
  exact Nat.add_le_add_left h1 _

private theorem sum_pos_eq {ι:Type*}[DecidableEq ι] (F:Finset ι) (r:ι→ℕ) :
    (∑A∈F.filter (fun A=>0<r A),r A) = ∑A∈F,r A := by
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro A hA hn
  by_contra hz
  exact hn (Finset.mem_filter.mpr ⟨hA,by omega⟩)

/-- The two independent rising displacement budgets combine sharply on
the low-density band. Here r is the actual interval width. -/
theorem low_payment {ι:Type*}[DecidableEq ι] (F:Finset ι) (r:ι→ℕ) (n:ℕ)
    (hm:0<F.card) (hh:2*F.card≤2^n)
    (hH:4*(∑A∈F,(2^(r A)-1))≤2^n)
    (hs:2*(F.filter (fun A=>0<r A)).card≤F.card) :
    2*W F.card+2*(∑A∈F,r A)≤n*F.card := by
  classical
  let m:=F.card
  let k:=m.log2
  let q:=2^k
  let M:=2^n
  let c:=m-q
  let j:=n-k-1
  let R:=F.filter (fun A=>0<r A)
  let d:=∑A∈F,r A
  let H:=∑A∈F,(2^(r A)-1)
  let s:=R.card
  change 0<m at hm
  change 2*m≤M at hh
  change 4*H≤M at hH
  change 2*s≤m at hs
  have hq:0<q:=Nat.two_pow_pos k
  have hqm:q≤m:=Nat.log2_self_le (by omega)
  have hmq:m<2*q:=by simpa [q,k,pow_succ,Nat.mul_comm] using Nat.lt_log2_self (n:=m)
  have hmc:m=q+c:=by dsimp [c];omega
  have hc:c≤q:=by omega
  have hkn:k<n:=by
    by_contra h
    have hp:=Nat.pow_le_pow_right (by decide : 0<2) (show n≤k by omega)
    change M≤q at hp
    omega
  have hn:n=k+j+1:=by dsimp [j];omega
  have hdH:d≤H:=by
    change (∑ A∈F,r A)≤∑ A∈F,(2^(r A)-1)
    exact Finset.sum_le_sum (fun A _=>width_ge (r A))
  have hpW:2*W q=k*q:=W_pow k
  have hcW:=W_half_bound k c hc
  have hW:=W_top k c hc
  change W (q+c)=W q+W c+c at hW
  rw [←hmc] at hW
  have hWle:2*W m≤k*m+2*c:=by
    rw [hW,Nat.mul_add,Nat.mul_add,hpW,hmc,Nat.mul_add]
    omega
  change 2*W m+2*d≤n*m
  by_cases hj:j=0
  · have hn':n=k+1:=by omega
    have hM: M=2*q:=by dsimp [M,q];rw [hn',pow_succ,Nat.mul_comm]
    have hm':m=q:=by omega
    have hd:2*d≤q:=by omega
    rw [hm',hpW,hn',Nat.add_mul,Nat.one_mul]
    omega
  have hj1:1≤j:=by omega
  let P:=2^j
  have hP:0<P:=Nat.two_pow_pos j
  have hP2:2≤P:=by
    change 2^1≤2^j
    exact Nat.pow_le_pow_right (by decide) hj1
  have hM: M=2*P*q:=by
    dsimp [M,P,q]
    rw [hn,pow_succ,pow_add]
    ring
  have hH2:2*H≤P*q:=by
    rw [hM,Nat.mul_assoc,show 4*H=2*(2*H) by ring] at hH
    exact Nat.le_of_mul_le_mul_left hH (by decide)
  have hsum : P*d≤((j-1)*P+1)*s+H:=by
    have hRsum : ∑A∈R,r A=d:=sum_pos_eq F r
    have hs1 : (∑A∈R,P*r A)≤∑A∈R,((j-1)*P+2^(r A)) :=
      Finset.sum_le_sum (fun A (_:A∈R)=>pay_width_row j (r A) hj1)
    have hsumP : (∑A∈R,P*r A)=P*d:=by rw [←Finset.mul_sum,hRsum]
    rw [hsumP,Finset.sum_add_distrib] at hs1
    have hconst:(∑_A∈R,(j-1)*P)=(j-1)*P*s:=by simp [s,Nat.nsmul_eq_mul,Nat.mul_comm]
    rw [hconst] at hs1
    have hpow : (∑A∈R,2^(r A))=s+(∑A∈R,(2^(r A)-1)):=by
      rw [←show (∑_A∈R,1)=s by simp [s],←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro A _
      have hpos:=Nat.two_pow_pos (r A)
      omega
    rw [hpow] at hs1
    have hHsub:(∑A∈R,(2^(r A)-1))≤H :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _=>Nat.zero_le _)
    have he:((j-1)*P+1)*s=(j-1)*P*s+s:=by rw [Nat.add_mul,Nat.one_mul]
    rw [he]
    omega
  let g:=(j-1)*P+1
  have hh1: P*(2*d)≤g*m+P*q:=by
    calc
      P*(2*d)=2*(P*d):=by ring
      _≤2*(g*s+H):=Nat.mul_le_mul_left _ hsum
      _=g*(2*s)+2*H:=by ring
      _≤g*m+P*q:=Nat.add_le_add (Nat.mul_le_mul_left _ hs) hH2
  have hmPq:m≤P*q := (le_of_lt hmq).trans (Nat.mul_le_mul_right q hP2)
  have hh2:g*m+P*q≤P*((j-1)*m+2*q):=by
    dsimp [g]
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_add]
    have hs:(j-1)*P*m=P*((j-1)*m):=by ring
    have ht:P*(2*q)=2*(P*q):=by ring
    rw [hs,ht]
    omega
  have hpay:2*d≤(j-1)*m+2*q:=Nat.le_of_mul_le_mul_left (hh1.trans hh2) hP
  have he:n*m=k*m+(j-1)*m+2*m:=by
    calc
      n*m=(k+(j-1)+2)*m := congrArg (fun a:ℕ=>a*m) (by omega)
      _=_ := by ring
  omega

theorem middle_margin (n b:ℕ) (hn:2≤n) (hl:2^(n-2)≤b)
    (hh:b≤2*2^(n-2)) :
    2*W b+2*2^(n-2)≤n*b := by
  let P:=2^(n-2)
  let c:=b-P
  have hbc : b=P+c:=by dsimp [c,P];omega
  have hc:c≤P:=by omega
  have hW:=W_top (n-2) c hc
  change W (P+c)=W P+W c+c at hW
  rw [←hbc] at hW
  have hP:2*W P=(n-2)*P:=W_pow (n-2)
  have hC:=W_half_bound (n-2) c hc
  have hleft:2*W b=(n-2)*P+2*W c+2*c:=by rw [hW,Nat.mul_add,Nat.mul_add,hP]
  have he:n*b=(n-2)*P+(n-2)*c+2*(P+c):=by
    have he:(n-2)+2=n:=by omega
    calc
      n*b=((n-2)+2)*(P+c):=by rw [he,←hbc]
      _=_:=by ring
  change 2*W b+2*P≤n*b
  omega

#print axioms low_payment
#print axioms middle_margin
#print axioms W_third_bound
end
end UCSizeStability.DenseFC
