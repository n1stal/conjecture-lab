module
public import NegativeFifth
public import NegativeDifferences
public import Mathlib.Algebra.Order.Floor.Semiring

/-! A complete classification of the Rényi orders other than one for which
computational-basis sorting can hold universally under label permutations. -/
@[expose] public section
noncomputable section
namespace E27
open scoped BigOperators Classical
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

lemma falling_pos_prefix (p:ℝ)(l:ℕ)(hl:(l:ℝ)<p):0<falling p (l+1):=by
  unfold falling
  apply Finset.prod_pos
  intro j hj
  have hj' : j≤l := by simpa [Nat.lt_succ_iff] using Finset.mem_range.mp hj
  have hc : (j:ℝ)≤(l:ℝ) := by exact_mod_cast hj'
  linarith

lemma falling_four_negatives (p:ℝ)(l:ℕ)(hl:(l:ℝ)<p)(hu:p<(l:ℝ)+1):
    0<falling p (l+5):=by
  have h0:=falling_pos_prefix p l hl
  have h1:p-((l+1:ℕ):ℝ)<0:=by push_cast;linarith
  have h2:p-((l+2:ℕ):ℝ)<0:=by push_cast;linarith
  have h3:p-((l+3:ℕ):ℝ)<0:=by push_cast;linarith
  have h4:p-((l+4:ℕ):ℝ)<0:=by push_cast;linarith
  have hrec (j:ℕ):falling p (j+1)=falling p j*(p-(j:ℝ)):=by
    unfold falling;rw[Finset.prod_range_succ]
  rw[show l+5=(l+4)+1 by omega,hrec,
    show l+4=(l+3)+1 by omega,hrec,
    show l+3=(l+2)+1 by omega,hrec,
    show l+2=(l+1)+1 by omega,hrec]
  exact mul_pos_of_neg_of_neg
    (mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg h0 h1) h2) h3) h4

lemma falling_three_negatives (p:ℝ)(l:ℕ)(hl:(l:ℝ)<p)(hu:p<(l:ℝ)+1):
    falling p (l+4)<0:=by
  have h0:=falling_pos_prefix p l hl
  have h1:p-((l+1:ℕ):ℝ)<0:=by push_cast;linarith
  have h2:p-((l+2:ℕ):ℝ)<0:=by push_cast;linarith
  have h3:p-((l+3:ℕ):ℝ)<0:=by push_cast;linarith
  have hrec (j:ℕ):falling p (j+1)=falling p j*(p-(j:ℝ)):=by
    unfold falling;rw[Finset.prod_range_succ]
  rw[show l+4=(l+3)+1 by omega,hrec,
    show l+3=(l+2)+1 by omega,hrec,
    show l+2=(l+1)+1 by omega,hrec]
  exact mul_neg_of_pos_of_neg
    (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg h0 h1) h2) h3

/-- A literal full-support Schmidt spectrum and paired permutation with
strictly smaller physical entropy than the sorted assignment. -/
def HasCounterexample (α:ℝ):Prop :=
  ∃ n:ℕ, ∃ f:H n→ℝ, ∃ π:Equiv.Perm (H n),
    (∀x,0<f x) ∧ sortedCB f ∧ stabilizerRenyi (f∘π) α<stabilizerRenyi f α

theorem every_order_below_one_fails (α:ℝ)(hα:0<α)(hα':α<1):HasCounterexample α:=by
  have hp : 0<2*α := by linarith
  have hp' : 2*α<2 := by linarith
  let l := Nat.floor (2*α)
  have hl : (l:ℝ)≤2*α := Nat.floor_le hp.le
  have hu : 2*α<(l:ℝ)+1 := Nat.lt_floor_add_one _
  rcases lt_or_eq_of_le hl with hlt|he
  · let n:=l+4
    let A:ℝ:=(n:ℝ)+2
    have hn:4≤n:=by dsimp[n];omega
    have hdf:0<diffN (n+1) (fun x:ℝ=>|x|^(2*α)) A:=by
      apply diffN_abs_rpow_of_pos
      · dsimp[A];push_cast;linarith
      · exact falling_four_negatives _ l hlt hu
    obtain ⟨f,π,hf,hs,hm⟩:=circuit_lift_counterexample_low hn A (by positivity)
      ⟨0,by omega⟩ α hα hα' hdf
    exact ⟨n+1,f,π,hf,hs,hm⟩
  · have h0:0<l:=by exact_mod_cast (show (0:ℝ)<(l:ℝ) by linarith)
    have h2:l<2:=by exact_mod_cast (show (l:ℝ)<2 by linarith)
    have hl1:l=1:=by omega
    have hp1:2*α=1:=by rw[hl1] at he;norm_num at he;exact he.symm
    have hdf:0<diffN 6 (fun x:ℝ=>|x|^(2*α)) 5:=by
      have h:=diffN_abs_odd 1 6 (by decide) (by decide)
      norm_num at h
      simp only[hp1,Real.rpow_one]
      linarith
    obtain ⟨f,π,hf,hs,hm⟩:=circuit_lift_counterexample_low (n:=5)
      (by decide) 5 (by norm_num) 0 α hα hα' hdf
    exact ⟨6,f,π,hf,hs,hm⟩

/-- Every nonintegral α>1 fails: genuine odd powers and nonintegral
powers are treated separately, with a finite circuit in each case. -/
theorem every_noninteger_order_above_one_fails (α:ℝ)(hα:1<α)
    (hn:∀m:ℕ, α≠(m:ℝ)):HasCounterexample α:=by
  have hp : 2<2*α := by linarith
  let l := Nat.floor (2*α)
  have hl : (l:ℝ)≤2*α := Nat.floor_le (by linarith)
  have hu : 2*α<(l:ℝ)+1 := Nat.lt_floor_add_one _
  have hl2 : 2≤l := by
    by_contra h
    have hc : (l:ℝ)≤1 := by exact_mod_cast (show l≤1 by omega)
    linarith
  rcases lt_or_eq_of_le hl with hlt|he
  · let n:=l+3
    let A:ℝ:=(n:ℝ)+2
    have hn':4≤n:=by dsimp[n];omega
    have hdf:diffN (n+1) (fun x:ℝ=>|x|^(2*α)) A<0:=by
      apply diffN_abs_rpow_of_neg
      · dsimp[A];push_cast;linarith
      · exact falling_three_negatives _ l hlt hu
    obtain ⟨f,π,hf,hs,hm⟩:=circuit_lift_counterexample_high hn' A (by positivity)
      ⟨0,by omega⟩ α hα hdf
    exact ⟨n+1,f,π,hf,hs,hm⟩
  · have ho:Odd l:=by
      rcases Nat.even_or_odd l with hev|hod
      · obtain ⟨m,hm⟩:=hev
        have hh : (l:ℝ)=(m:ℝ)+(m:ℝ):=by exact_mod_cast hm
        exact False.elim (hn m (by linarith))
      · exact hod
    have hl3:3≤l:=by
      by_contra h
      have hle:l=2:=by omega
      have heven:Even l:=hle ▸ (by decide:Even 2)
      exact (Nat.not_even_iff_odd.mpr ho) heven
    let n:=l+1
    have hn':4≤n:=by dsimp[n];omega
    have hdf:diffN (n+1) (fun x:ℝ=>|x|^(2*α)) (n:ℝ)<0:=by
      rw[←he]
      have h:=diffN_abs_odd l (l+2) ho (by omega)
      have he' : ((l+2:ℕ):ℝ)-1=(n:ℝ):=by dsimp[n];push_cast;ring
      rw[he',pow_add,ho.neg_one_pow] at h
      norm_num at h
      change diffN (l+2) (fun x:ℝ=>|x|^(l:ℝ)) (n:ℝ)<0
      simp only [Real.rpow_natCast]
      linarith
    obtain ⟨f,π,hf,hs,hm⟩:=circuit_lift_counterexample_high hn' (n:ℝ) (by positivity)
      ⟨0,by omega⟩ α hα hdf
    exact ⟨n+1,f,π,hf,hs,hm⟩

#print axioms every_order_below_one_fails
#print axioms every_noninteger_order_above_one_fails
end E27
end
