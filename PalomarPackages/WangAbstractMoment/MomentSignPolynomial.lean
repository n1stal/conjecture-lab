module
public import MomentSourceUpper

@[expose] public section
open Polynomial Finset
open scoped BigOperators
namespace WangMomentSharp

noncomputable def signFactor (y s:ℕ→ℝ)(i:ℕ):ℝ[X] :=
  if s i=s (i+1) then 1 else X-C (y i)

noncomputable def changePoly (y s:ℕ→ℝ)(n:ℕ):ℝ[X] :=
  ∏ i∈range n, signFactor y s i

theorem signFactor_pos_left (y s:ℕ→ℝ)(i:ℕ)(x:ℝ)(hx:y i<x):
    0<(signFactor y s i).eval x:=by
  unfold signFactor
  split <;> simp_all

theorem signFactor_pos_right (y s:ℕ→ℝ)(hs:∀i,s i=1∨s i= -1)
    (i:ℕ)(x:ℝ)(hx:x<y i):
    0<(signFactor y s i).eval x*s i*s (i+1):=by
  unfold signFactor
  rcases hs i with h1|h1 <;> rcases hs (i+1) with h2|h2 <;>
    norm_num [h1,h2] <;> linarith

theorem changePoly_sign (y s:ℕ→ℝ)(hs:∀i,s i=1∨s i= -1)
    (n j:ℕ)(hj:j≤n)(x:ℝ)
    (hleft:∀i<j,y i<x)(hright:∀ i, j ≤ i → i < n → x < y i):
    0<(changePoly y s n).eval x*s j*s n:=by
  induction n generalizing j with
  | zero =>
    have h:j=0:=by omega
    subst j
    rcases hs 0 with h|h <;> simp [changePoly,h]
  | succ n ih =>
    by_cases h:j≤n
    · have ih':0<(changePoly y s n).eval x*s j*s n:=
        ih j h hleft (fun i hi hlt=>hright i hi (by omega))
      have hf:=signFactor_pos_right y s hs n x (hright n h (by omega))
      have hm:=mul_pos ih' hf
      have hsq:(s n)^2=1:=by rcases hs n with h|h <;> simp[h]
      unfold changePoly
      rw [prod_range_succ,eval_mul]
      change 0<(changePoly y s n).eval x*(signFactor y s n).eval x*s j*s (n+1)
      nlinarith only [hm,congrArg (fun t:ℝ=>t*((changePoly y s n).eval x*(signFactor y s n).eval x*s j*s (n+1))) hsq]
    · have hj':j=n+1:=by omega
      subst j
      have hp:0<(changePoly y s (n+1)).eval x:=by
        rw [changePoly,eval_prod]
        exact Finset.prod_pos fun i hi=>signFactor_pos_left y s i x (hleft i (mem_range.mp hi))
      rcases hs (n+1) with h|h <;> simp [h] <;> linarith

theorem changePoly_degree_lt (y s:ℕ→ℝ)(k:ℕ)(i:ℕ)(hi:i<k)(he:s i=s (i+1)):
    (changePoly y s k).natDegree<k:=by
  have hb(j:ℕ):(signFactor y s j).natDegree≤1:=by
    unfold signFactor
    split <;> simp
  have hz:(signFactor y s i).natDegree=0:=by simp[signFactor,he]
  have hdeg: (changePoly y s k).natDegree≤∑ j∈range k,(signFactor y s j).natDegree:=by
    unfold changePoly
    exact natDegree_prod_le _ _
  rw [←Finset.sum_erase_add _ _ (mem_range.mpr hi),hz,add_zero] at hdeg
  have hh: (∑ j∈(range k).erase i,(signFactor y s j).natDegree)≤((range k).erase i).card:=by
    convert Finset.sum_le_sum (s:=(range k).erase i) (fun j _=>hb j) using 1
    simp
  rw [Finset.card_erase_of_mem (mem_range.mpr hi),card_range] at hh
  omega

#print axioms changePoly_sign
#print axioms changePoly_degree_lt
end WangMomentSharp
