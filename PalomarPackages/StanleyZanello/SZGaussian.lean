module
public import SZGaussianBase
@[expose] public section
namespace SZ
open Polynomial
open Finset
open scoped BigOperators

def diffOp (d:ℕ) (f:ℤ→ℤ) (r:ℤ) : ℤ := f r-f (r-d)

theorem coeffZ_diff (d:ℕ) (P:Polynomial ℤ) : coeffZ ((1-X^d)*P)=diffOp d (coeffZ P) := by
  funext r
  rw [sub_mul,one_mul,coeffZ_sub,coeffZ_shift]
  rfl

theorem partZ_diff (n:ℕ) : diffOp (n+2) (partZ (n+1)) = partZ n := by
  funext r
  unfold diffOp partZ
  by_cases hr : r<0
  · rw [ite_eq_left hr,ite_eq_left hr,ite_eq_left (show r-(↑(n+2):ℤ)<0 by omega),sub_self]
  · by_cases hd : r-(↑(n+2):ℤ)<0
    · simp only [ite_eq_right hr,ite_eq_left hd,sub_zero]
      have ht : r.toNat < n+2 := by omega
      rw [part, Nat.div_eq_of_lt ht]
      simp
    · simp only [ite_eq_right hr,ite_eq_right hd]
      have ht : (r-↑(n+2)).toNat+(n+2)=r.toNat := by omega
      have hh := part_add n (r-↑(n+2)).toNat
      rw [show (r-↑(n+2)).toNat+n+2=r.toNat by omega] at hh
      rw [hh]
      push_cast
      ring

def subsetOp (w:ℕ→ℕ) (S:Finset ℕ) (f:ℤ→ℤ) (r:ℤ) : ℤ :=
  ∑ T∈S.powerset, (-1:ℤ)^T.card*f (r-(∑ i∈T,w i:ℕ))

theorem subsetOp_empty (w:ℕ→ℕ) (f:ℤ→ℤ) : subsetOp w ∅ f=f := by
  funext r
  simp [subsetOp]

theorem subsetOp_insert (w:ℕ→ℕ) (S:Finset ℕ) (f:ℤ→ℤ) (i:ℕ) (hi:i∉S) :
    subsetOp w (insert i S) f=diffOp (w i) (subsetOp w S f) := by
  classical
  funext r
  unfold subsetOp diffOp
  rw [Finset.powerset_insert,Finset.sum_union]
  · rw [Finset.sum_image]
    · rw [←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro T hT
      have ht : i∉T := fun h => hi ((Finset.mem_powerset.mp hT) h)
      rw [Finset.card_insert_of_notMem ht,Finset.sum_insert ht,pow_succ]
      push_cast
      rw [show r-(↑(w i)+(∑ j∈T,(w j:ℤ))) = r-↑(w i)-(∑ j∈T,(w j:ℤ)) by ring]
      ring
    · intros T hT U hU he
      have ht : i∉T := fun h => hi ((Finset.mem_powerset.mp hT) h)
      have hu : i∉U := fun h => hi ((Finset.mem_powerset.mp hU) h)
      ext x
      by_cases hx:x=i
      · subst x; simp [ht,hu]
      · have hm := congrArg (fun W:Finset ℕ => x∈W) he
        simpa [Finset.mem_insert,hx] using hm
  · rw [Finset.disjoint_left]
    intro T hT hI
    obtain ⟨U,hU,rfl⟩ := Finset.mem_image.mp hI
    exact hi ((Finset.mem_powerset.mp hT) (Finset.mem_insert_self _ _))

theorem subsetOp_comm (w:ℕ→ℕ) (S:Finset ℕ) (f:ℤ→ℤ) (d:ℕ) :
    diffOp d (subsetOp w S f) = subsetOp w S (diffOp d f) := by
  funext r
  unfold diffOp subsetOp
  rw [←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro T hT
  rw [show (r-↑d:ℤ)-↑(∑ i∈T,w i) = r-↑(∑ i∈T,w i)-↑d by ring]
  ring

noncomputable def denTail (n:ℕ) : Polynomial ℤ := ∏ i∈range n, (1-X^(i+2))

theorem denTail_succ (n:ℕ) : denTail (n+1)=denTail n*(1-X^(n+2)) := by
  unfold denTail
  rw [Finset.prod_range_succ]

theorem denTail_eq (n:ℕ) : denProd (n+1) = (1-X)*denTail n := by
  induction n with
  | zero => simp [denProd,denTail]
  | succ n ih =>
    rw [den_succ,ih,denTail_succ]
    rw [mul_assoc]

def descend : ℕ→(ℤ→ℤ)→ℤ→ℤ
  | 0, f => f
  | n+1, f => descend n (diffOp (n+2) f)

theorem descend_coeff (n:ℕ) (P:Polynomial ℤ) :
    descend n (coeffZ P)=coeffZ (denTail n * P) := by
  induction n generalizing P with
  | zero => simp [descend,denTail]
  | succ n ih =>
    rw [descend,←coeffZ_diff,ih,denTail_succ,mul_assoc]

theorem descend_part (n:ℕ) : descend n (partZ n)=coeffZ 1 := by
  induction n with
  | zero =>
    funext r
    rw [descend,coeffZ_one]
    by_cases hr : r<0
    · simp [partZ,hr,show r≠0 by omega]
    · by_cases h:r=0
      · subst r; simp [partZ,part]
      · simp [partZ,hr,part,h,show r.toNat≠0 by omega]
  | succ n ih =>
    rw [descend,partZ_diff,ih]

theorem descend_subset (n:ℕ) (w:ℕ→ℕ) (S:Finset ℕ) (f:ℤ→ℤ) :
    descend n (subsetOp w S f) = subsetOp w S (descend n f) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => rw [descend,subsetOp_comm,ih,descend]

theorem subset_coeff_prod (w:ℕ→ℕ) (S:Finset ℕ) :
  subsetOp w S (coeffZ 1) = coeffZ (∏ i∈S,(1-X^(w i))) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [subsetOp_empty]
  | @insert i S hi ih =>
    rw [subsetOp_insert _ _ _ _ hi,ih,←coeffZ_diff,Finset.prod_insert hi]

def ZeroNeg (f:ℤ→ℤ) : Prop := ∀ r<0, f r=0

theorem diffZeroNeg (d:ℕ) {f:ℤ→ℤ} (hf:ZeroNeg f) : ZeroNeg (diffOp d f) := by
  intro r hr
  unfold diffOp
  rw [hf r hr,hf (r-d) (by omega),sub_self]

theorem diff_inj {d:ℕ} (hd:0<d) {f g:ℤ→ℤ} (hf:ZeroNeg f) (hg:ZeroNeg g)
    (he:diffOp d f=diffOp d g) : f=g := by
  have h : ∀ n:ℕ, f (n:ℤ)=g (n:ℤ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      have hh := congrFun he (n:ℤ)
      unfold diffOp at hh
      by_cases hn : n<d
      · rw [hf ((n:ℤ)-d) (by omega),hg ((n:ℤ)-d) (by omega),sub_zero,sub_zero] at hh
        exact hh
      · have h' := ih (n-d) (by omega)
        rw [show ((n-d:ℕ):ℤ)=(n:ℤ)-d by omega] at h'
        omega
  funext r
  by_cases hr:r<0
  · rw [hf _ hr,hg _ hr]
  · simpa [Int.toNat_of_nonneg (by omega : 0≤r)] using h r.toNat

theorem descend_inj (n:ℕ) {f g:ℤ→ℤ} (hf:ZeroNeg f) (hg:ZeroNeg g)
    (he:descend n f=descend n g) : f=g := by
  induction n generalizing f g with
  | zero => exact he
  | succ n ih =>
    apply diff_inj (d:=n+2) (by omega) hf hg
    exact ih (diffZeroNeg _ hf) (diffZeroNeg _ hg) he

theorem firstDiff_eq_subset (k A:ℕ) : firstDiff k A=subsetOp (fun i=>A+i+1) (range k) (partZ (k-1)) := rfl

theorem firstDiff_zeroNeg (k A:ℕ) : ZeroNeg (firstDiff k A) := by
  intro r hr
  unfold firstDiff
  apply Finset.sum_eq_zero
  intro S hS
  have ht : r-(↑(∑ i∈S, (A+i+1):ℕ):ℤ)<0 := by omega
  simp only [partZ,ite_eq_left ht,mul_zero]

theorem firstDiff_gaussian (k A:ℕ) (hk:1≤k) (r:ℤ) :
    firstDiff k A r=coeffZ (gaussian k A) r-coeffZ (gaussian k A) (r-1) := by
  have h : firstDiff k A=coeffZ ((1-X)*gaussian k A) := by
    apply descend_inj (k-1) (firstDiff_zeroNeg k A) (fun r hr=>coeffZ_neg _ hr)
    rw [firstDiff_eq_subset,descend_subset,descend_part,subset_coeff_prod,descend_coeff]
    change coeffZ (numProd k A)=_
    rw [←mul_assoc,mul_comm (denTail (k-1)) (1-X),←denTail_eq,show k-1+1=k by omega,gaussian_product]
  rw [h,←pow_one (X:Polynomial ℤ),coeffZ_diff]
  rfl

#print axioms firstDiff_gaussian
end SZ
