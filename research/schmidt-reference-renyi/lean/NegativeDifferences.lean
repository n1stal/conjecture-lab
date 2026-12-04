module
public import NegativeCircuitWalsh
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! Exact finite-difference signs for the Walsh majorant counterexamples. -/
@[expose] public section
noncomputable section
namespace E27
open scoped BigOperators Classical
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

lemma diffN_agree (k:ℕ) (F G:ℝ→ℝ) (A:ℝ)
    (h:∀x,A-(k:ℝ)≤x→x≤A+(k:ℝ)→F x=G x):diffN k F A=diffN k G A:=by
  induction k generalizing A with
  | zero=>exact h A (by simp) (by simp)
  | succ k ih=>
    simp only[diffN]
    rw[ih (A+1) (fun x hx hy=>h x (by push_cast;linarith) (by push_cast;linarith)),
      ih (A-1) (fun x hx hy=>h x (by push_cast;linarith) (by push_cast;linarith))]
lemma diffN_neg (k:ℕ) (F:ℝ→ℝ) (A:ℝ):diffN k (fun x=>-F x) A= -diffN k F A:=by
  induction k generalizing A with
  | zero=>rfl
  | succ k ih=>simp [diffN,ih];ring
lemma diffN_add (k:ℕ) (F G:ℝ→ℝ) (A:ℝ):diffN k (fun x=>F x+G x) A=diffN k F A+diffN k G A:=by
  induction k generalizing A with
  | zero=>rfl
  | succ k ih=>simp[diffN,ih];ring
lemma diffN_scale (k:ℕ) (F:ℝ→ℝ) (c A:ℝ):diffN k (fun x=>c*F x) A=c*diffN k F A:=by
  induction k generalizing A with
  | zero=>rfl
  | succ k ih=>simp[diffN,ih];ring

/-- Altering only the lower corner of a finite-difference grid changes
its alternating sum by the exact corner sign. -/
lemma diffN_corner (k:ℕ) (F G:ℝ→ℝ) (A:ℝ)
    (h:∀x,A-(k:ℝ)+1≤x→F x=G x):
    diffN k F A=diffN k G A+(-1:ℝ)^k*(F (A-(k:ℝ))-G (A-(k:ℝ))):=by
  induction k generalizing A with
  | zero=>simp[diffN]
  | succ k ih=>
    have hplus:diffN k F (A+1)=diffN k G (A+1):=by
      apply diffN_agree
      intro x hx _;apply h;push_cast;linarith
    have hminus:=ih (A-1) (fun x hx=>h x (by push_cast;linarith))
    have he:A-1-(k:ℝ)=A-((k+1:ℕ):ℝ):=by push_cast;ring
    rw[he] at hminus
    simp only[diffN,hplus,hminus,pow_succ]
    ring

/-- Repeated finite differences annihilate polynomial powers below their
order, by an explicit unused-bit sign reversal in the character sum. -/
theorem diffN_power_zero (k m:ℕ) (hm:m<k) (A:ℝ):diffN k (fun x=>x^m) A=0:=by
  classical
  rw[←signs_diff k (fun x=>x^m) A]
  let w:H k→Fin (k+1)→ℝ:=fun h=>Fin.cons A (fun i=>bitChar (h i))
  have hw (h:H k):A+signSum h=∑j:Fin (k+1),w h j:=by simp[w,signSum,Fin.sum_univ_succ]
  simp_rw[hw,Fintype.sum_pow,Finset.mul_sum]
  rw[Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro z _
  let I:Finset (Fin k):=Finset.univ.filter (fun i=>i.succ∈Finset.univ.image z)
  have hI:I.card≤m:=by
    have hcard:I.card≤(Finset.univ.image z).card:=by
      apply Finset.card_le_card_of_injOn Fin.succ
      · intro i hi;exact (Finset.mem_filter.mp hi).2
      · intro i hi j hj he; exact Fin.succ_inj.mp he
    exact hcard.trans (Finset.card_image_le.trans (by simp))
  have hex:∃ i:Fin k,i∉I:=by
    by_contra h;push Not at h
    have he:I=Finset.univ:=Finset.eq_univ_of_forall h
    rw[he,Finset.card_univ,Fintype.card_fin] at hI
    omega
  obtain ⟨i,hi⟩:=hex
  let K:H k→ℝ:=fun h=>signProd h*(∏j:Fin m,w h (z j))
  have hflip (h:H k):K (h+axis i)=-K h:=by
    unfold K
    rw[signProd_flip]
    have he:(∏j:Fin m,w (h+axis i) (z j))=∏j:Fin m,w h (z j):=by
      apply Finset.prod_congr rfl
      intro j _
      obtain h0|⟨a,ha⟩:=Fin.eq_zero_or_eq_succ (z j)
      · rw[h0];rfl
      · rw[ha]
        have han:a≠i:=by
          intro h;subst a
          apply hi
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.mem_image.mpr ⟨j,Finset.mem_univ _,ha⟩⟩
        simp[w,Pi.add_apply,axis_off han]
    rw[he];ring
  change ∑h:H k,K h=0
  have hEq:(∑h:H k,K (h+axis i))=∑h:H k,K h:=Equiv.sum_comp (Equiv.addRight (axis i)) K
  simp_rw[hflip,Finset.sum_neg_distrib] at hEq
  linarith

/-- Differentiating the actual finite difference on its positive-domain
interval. -/
lemma diffN_hasDeriv (k:ℕ) (F G:ℝ→ℝ)
    (h:∀ x > 0,HasDerivAt F (G x) x) (A:ℝ) (hA:(k:ℝ)<A):
    HasDerivAt (diffN k F) (diffN k G A) A:=by
  induction k generalizing A with
  | zero=>exact h A (by simpa using hA)
  | succ k ih=>
    have hA':(k:ℝ)+1<A:=by exact_mod_cast hA
    have hp:=ih (A+1) (by linarith)
    have hm:=ih (A-1) (by linarith)
    have hp':HasDerivAt (fun x=>diffN k F (x+1)) (diffN k G (A+1)) A:=by
      simpa only[Function.comp_def,mul_one,id_eq] using hp.comp A ((hasDerivAt_id A).add_const 1)
    have hm':HasDerivAt (fun x=>diffN k F (x-1)) (diffN k G (A-1)) A:=by
      simpa only[Function.comp_def,mul_one,id_eq] using hm.comp A ((hasDerivAt_id A).sub_const 1)
    exact hp'.sub hm'

/-- A strictly positive kth derivative gives a strictly positive kth
centered difference, by repeated mean-value/monotonicity. -/
theorem diffN_pos_chain (k:ℕ) (Fs:ℕ→ℝ→ℝ)
    (hder:∀ j < k, ∀ x > 0,HasDerivAt (Fs j) (Fs (j+1) x) x)
    (hpos:∀ x > 0,0<Fs k x) (A:ℝ) (hA:(k:ℝ)<A):0<diffN k (Fs 0) A:=by
  induction k generalizing Fs A with
  | zero=>exact hpos A (by simpa using hA)
  | succ k ih=>
    have hd (x:ℝ) (hx:(k:ℝ)<x):HasDerivAt (diffN k (Fs 0)) (diffN k (Fs 1) x) x:=
      diffN_hasDeriv k (Fs 0) (Fs 1) (hder 0 (by omega)) x hx
    have hpos'(x:ℝ) (hx:(k:ℝ)<x):0<diffN k (Fs 1) x:=by
      apply ih (fun j=>Fs (j+1))
      · intro j hj y hy;exact hder (j+1) (by omega) y hy
      · exact hpos
      · exact hx
    have hc:ContinuousOn (diffN k (Fs 0)) (Set.Ioi (k:ℝ)):=fun x hx=>(hd x hx).continuousAt.continuousWithinAt
    have hmono:=strictMonoOn_of_deriv_pos (convex_Ioi (k:ℝ)) hc (by
      intro x hx
      rw[interior_Ioi] at hx
      rw[(hd x hx).deriv]
      exact hpos' x hx)
    have hk:(k:ℝ)+1<A:=by exact_mod_cast hA
    exact sub_pos.mpr (hmono (show A-1∈Set.Ioi (k:ℝ) by change (k:ℝ)<A-1;linarith)
      (show A+1∈Set.Ioi (k:ℝ) by change (k:ℝ)<A+1;linarith) (by linarith))
theorem diffN_neg_chain (k:ℕ) (Fs:ℕ→ℝ→ℝ)
    (hder:∀ j < k, ∀ x > 0,HasDerivAt (Fs j) (Fs (j+1) x) x)
    (hneg:∀ x > 0,Fs k x<0) (A:ℝ) (hA:(k:ℝ)<A):diffN k (Fs 0) A<0:=by
  have h:=diffN_pos_chain k (fun j x=>-Fs j x)
    (fun j hj x hx=>(hder j hj x hx).neg)
    (fun x hx=>neg_pos.mpr (hneg x hx)) A hA
  rw[diffN_neg] at h
  exact neg_pos.mp h

def falling (p:ℝ) (k:ℕ):ℝ:=∏j∈Finset.range k, (p-(j:ℝ))
def rpowDer (p:ℝ) (k:ℕ) (x:ℝ):ℝ:=falling p k*x^(p-(k:ℝ))
lemma rpowDer_hasDeriv (p:ℝ) (j:ℕ) (x:ℝ) (hx:0<x):
    HasDerivAt (rpowDer p j) (rpowDer p (j+1) x) x:=by
  have h:= (Real.hasDerivAt_rpow_const (p:=p-(j:ℝ)) (Or.inl hx.ne')).const_mul (falling p j)
  convert h using 1 <;> try rfl
  unfold rpowDer falling
  rw[Finset.prod_range_succ,Nat.cast_add,Nat.cast_one]
  rw[show p-((j:ℝ)+1)=p-(j:ℝ)-1 by ring]
  ring
lemma rpowDer_zero (p:ℝ):rpowDer p 0=(fun x=>x^p):=by funext x;simp[rpowDer,falling]
lemma diffN_abs_rpow_of_pos (p:ℝ) (k:ℕ) (A:ℝ) (hA:(k:ℝ)<A) (hfall:0<falling p k):
    0<diffN k (fun x=>|x|^p) A:=by
  have h:=diffN_pos_chain k (rpowDer p) (fun j _ x hx=>rpowDer_hasDeriv p j x hx)
    (fun x hx=>mul_pos hfall (Real.rpow_pos_of_pos hx _)) A hA
  rw[rpowDer_zero] at h
  rw[diffN_agree k (fun x=>|x|^p) (fun x=>x^p) A (fun x hx _=>by rw[abs_of_pos (by linarith)])]
  exact h
lemma diffN_abs_rpow_of_neg (p:ℝ) (k:ℕ) (A:ℝ) (hA:(k:ℝ)<A) (hfall:falling p k<0):
    diffN k (fun x=>|x|^p) A<0:=by
  have h:=diffN_neg_chain k (rpowDer p) (fun j _ x hx=>rpowDer_hasDeriv p j x hx)
    (fun x hx=>mul_neg_of_neg_of_pos hfall (Real.rpow_pos_of_pos hx _)) A hA
  rw[rpowDer_zero] at h
  rw[diffN_agree k (fun x=>|x|^p) (fun x=>x^p) A (fun x hx _=>by rw[abs_of_pos (by linarith)])]
  exact h

/-- At odd integral powers, the sole negative corner gives the exact
nonzero difference. This includes the explicit fifth-power witness. -/
theorem diffN_abs_odd (m k:ℕ) (hm:Odd m) (hk:m<k):
    diffN k (fun x=>|x|^(m:ℝ)) ((k:ℝ)-1)=(-1:ℝ)^k*2:=by
  have h:=diffN_corner k (fun x=>|x|^(m:ℝ)) (fun x=>x^m) ((k:ℝ)-1)
    (by intro x hx;rw[Real.rpow_natCast,abs_of_nonneg (by linarith)])
  rw[diffN_power_zero k m hk] at h
  have he:((k:ℝ)-1)-(k:ℝ)=-1:=by ring
  rw[he] at h
  rw[Real.rpow_natCast,abs_neg,abs_one,one_pow,hm.neg_one_pow] at h
  linarith

lemma diffN_fifth : diffN 7 (fun x=>|x|^(5:ℝ)) 6 = -2:=by
  have h:=diffN_abs_odd 5 7 (by decide) (by decide)
  norm_num at h ⊢
  exact h

#print axioms diffN_power_zero
#print axioms diffN_abs_rpow_of_pos
#print axioms diffN_abs_rpow_of_neg
#print axioms diffN_abs_odd
#print axioms diffN_fifth
end E27
end
