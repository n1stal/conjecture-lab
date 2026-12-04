module
public import NegativeFifth
public import Mathlib.Algebra.Order.Ring.Abs

/-! An explicit rational perturbation for the physical fifth-power
disproof. No numerical spectrum or large enumeration is used. -/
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

def epsFifth : ℝ := 1 / (2:ℝ)^80
lemma epsFifth_pos : 0<epsFifth:=by norm_num[epsFifth]
lemma card_H7 : Fintype.card (H 7)=128:=by
  rw[Fintype.card_pi_const];norm_num[ZMod.card]

def fifthV : H 6→ℝ:=circuitV 6
def fifthVp : H 6→ℝ:=circuitFlip 6 0
def fifthG : H 7→ℝ:=liftSorted fifthV
def fifthGp : H 7→ℝ:=liftWith (bankU fifthV) fifthVp
def fifthPerm : Equiv.Perm (H 7):=flipPairPerm (axis (0:Fin 6))
def fifthAmplitudes : H 7→ℝ:=perturbed fifthG epsFifth

lemma fifthV_nonneg (x:H 6):0≤fifthV x:=circuitV_nonneg _ (by norm_num) _
lemma fifthV_sum : ∑x:H 6,fifthV x=13:=by
  have h:=walsh_circuit (n:=6) 6 (0:H 6)
  simp [vectorWalsh] at h
  norm_num at h
  exact h
lemma fifthG_bounds (x:H 7):0≤fifthG x ∧ fifthG x≤32:=by
  constructor
  · exact liftSorted_nonneg fifthV fifthV_nonneg x
  · change liftWith (bankU fifthV) fifthV x≤32
    apply (lift_bounds _ _ fifthV_nonneg x).2.trans
    rw[bankU_plus]
    have h : (∑y∈Finset.univ.filter (fun y:H 6=>label (Fin.tail x)≤label y),fifthV y)≤
        ∑y:H 6,fifthV y:=Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun y _ _=>fifthV_nonneg y)
    rw[fifthV_sum] at h
    linarith
lemma fifthGp_perm : fifthGp=fifthG∘fifthPerm:=liftCircuit_permute 6 (by decide) (0:Fin 6)
lemma fifthGp_bounds (x:H 7):0≤fifthGp x ∧ fifthGp x≤32:=by
  rw[fifthGp_perm];exact fifthG_bounds (fifthPerm x)

lemma char_abs_one {n}(a x:H n):|char a x|=1:=bitChar_abs _
lemma real_abs_sum_bound {ι:Type*}[Fintype ι](f:ι→ℝ)(B:ℝ)(h:∀i,|f i|≤B):
    |∑i:ι,f i|≤(Fintype.card ι:ℝ)*B:=by
  classical
  have hs:= (Finset.abs_sum_le_sum_abs f Finset.univ).trans (Finset.sum_le_sum (fun i _=>h i))
  simpa [nsmul_eq_mul] using hs
lemma leading_bound_7 (g:H 7→ℝ)(hg:∀x,0≤g x ∧ g x≤32)(a h:H 7):|lead g a h|≤8192:=by
  have hv:|vectorWalsh g h|≤4096:=by
    unfold vectorWalsh
    have hb:=real_abs_sum_bound (fun x:H 7=>g x*char h x) 32 (fun x=>by
      rw[abs_mul,char_abs_one,mul_one,abs_of_nonneg (hg x).1];exact (hg x).2)
    rw[card_H7] at hb
    norm_num at hb
    exact hb
  have hc:|1+char h a|≤2:=by
    exact (abs_add_le 1 _).trans (by rw[abs_one,char_abs_one];norm_num)
  unfold lead
  rw[abs_mul]
  exact (mul_le_mul hc hv (abs_nonneg _) (by norm_num)).trans (by norm_num)
lemma walsh_bound_7 (g:H 7→ℝ)(hg:∀x,0≤g x ∧ g x≤32)(a h:H 7):|walshAF g a h|≤131072:=by
  unfold walshAF
  have hb:=real_abs_sum_bound (fun x:H 7=>g x*g (x+a)*char h x) 1024 (fun x=>by
    rw[abs_mul,char_abs_one,mul_one,abs_mul,abs_of_nonneg (hg x).1,abs_of_nonneg (hg (x+a)).1]
    exact (mul_le_mul (hg x).2 (hg (x+a)).2 (hg (x+a)).1 (by norm_num)).trans (by norm_num))
  rw[card_H7] at hb
  norm_num at hb
  exact hb

lemma fifth_perturb_single (x y:ℝ)(hx:|x|≤8192)(hy:|y|≤131072):
    abs (|x+epsFifth*y|^5-|x|^5)≤1:=by
  have he:|epsFifth*y|≤1/(2:ℝ)^63:=by
    rw[abs_mul,abs_of_pos epsFifth_pos]
    apply (mul_le_mul_of_nonneg_left hy epsFifth_pos.le).trans
    norm_num[epsFifth]
  have hxy:|x+epsFifth*y|≤16384 := (abs_add_le _ _).trans (by linarith[show (1:ℝ)/2^63≤1 by norm_num])
  have hmax : max |x+epsFifth*y| |x|≤16384:=by
    exact max_le_iff.mpr ⟨hxy,by linarith⟩
  have hdiff:abs (|x+epsFifth*y|-|x|)≤1/(2:ℝ)^63:=by
    apply (abs_abs_sub_abs_le_abs_sub (x+epsFifth*y) x).trans
    rw[show x+epsFifth*y-x=epsFifth*y by ring]
    exact he
  have h := abs_pow_sub_pow_le |x+epsFifth*y| |x| 5
  norm_num [abs_abs] at h
  refine h.trans ?_
  have hP:=pow_le_pow_left₀ (le_trans (abs_nonneg _) (le_max_left _ _)) hmax 4
  calc
    abs (|x+epsFifth*y|-|x|)*5*(max |x+epsFifth*y| |x|)^4≤
        ((1:ℝ)/2^63)*5*16384^4:=by
      exact mul_le_mul (mul_le_mul_of_nonneg_right hdiff (by norm_num)) hP
        (pow_nonneg (le_trans (abs_nonneg _) (le_max_left _ _)) _) (by positivity)
    _≤1:=by norm_num

lemma scaled_fifth_error (g:H 7→ℝ)(hg:∀x,0≤g x ∧ g x≤32):
    |scaledNonDC g 5 epsFifth - scaledNonDC g 5 0|≤16384:=by
  classical
  unfold scaledNonDC
  rw[←Finset.sum_sub_distrib]
  have hs:=real_abs_sum_bound (fun h:H 7=>
      (if h=0 then 0 else ∑a:H 7,|lead g a h+epsFifth*walshAF g a h|^(5:ℝ))-
      (if h=0 then 0 else ∑a:H 7,|lead g a h+0*walshAF g a h|^(5:ℝ))) 128 (fun h=>by
    by_cases hh:h=0
    · simp[hh]
    · rw[ite_eq_right hh,ite_eq_right hh,←Finset.sum_sub_distrib]
      have hcast:(5:ℝ)=((5:ℕ):ℝ):=by norm_num
      simp only[zero_mul,add_zero,hcast,Real.rpow_natCast]
      have hS:=real_abs_sum_bound
        (fun a:H 7=>|lead g a h+epsFifth*walshAF g a h|^5-|lead g a h|^5) 1
        (fun a=>fifth_perturb_single _ _ (leading_bound_7 g hg a h) (walsh_bound_7 g hg a h))
      simpa[card_H7] using hS)
  norm_num[card_H7] at hs ⊢
  exact hs

lemma fifth_scaled_zero : scaledDiff fifthG fifthGp 5 0=-131072:=by
  change scaledDiff (liftWith (bankU fifthV) fifthV) (liftWith (bankU fifthV) fifthVp) 5 0=_
  rw[scaledDiff_zero_lift_scaled]
  have hd:=circuit_difference (n:=6) 6 (0:Fin 6) (fun x:ℝ=>|x|^(5:ℝ))
  change (∑h:H 6,|vectorWalsh fifthV h|^(5:ℝ))-
    (∑h:H 6,|vectorWalsh fifthVp h|^(5:ℝ))=diffN 7 (fun x:ℝ=>|x|^(5:ℝ)) 6 at hd
  rw[hd,diffN_fifth_rpow,card_H7]
  norm_num [show (5:ℝ)=((5:ℕ):ℝ) by norm_num,Real.rpow_natCast]

theorem explicit_fifth_counterexample :
    (∀x,0<fifthAmplitudes x) ∧ sortedCB fifthAmplitudes ∧
      stabilizerRenyi (fifthAmplitudes∘fifthPerm) (5/2)<stabilizerRenyi fifthAmplitudes (5/2):=by
  have hp:∀x,0<fifthAmplitudes x:=perturbed_pos _ (fun x=>(fifthG_bounds x).1) _ epsFifth_pos.le
  have hsort:sortedCB fifthAmplitudes:=perturbed_sorted _ (liftSorted_sorted _ fifthV_nonneg) _ epsFifth_pos.le
  have hE:=scaled_fifth_error fifthG fifthG_bounds
  have hEp:=scaled_fifth_error fifthGp fifthGp_bounds
  have hzero:=fifth_scaled_zero
  have hneg:scaledDiff fifthG fifthGp 5 epsFifth<0:=by
    unfold scaledDiff at hzero ⊢
    linarith[(abs_le.mp hE).2,(abs_le.mp hEp).1]
  have hf:=absWalshMoment_lift_factor (bankU fifthV) fifthV fifthVp
    (circuit_autocorr_sign (by decide) 6 (0:Fin 6)) 5 epsFifth epsFifth_pos.le
  change absWalshMoment fifthAmplitudes 5-absWalshMoment (perturbed fifthGp epsFifth) 5=
    epsFifth^(5:ℝ)*scaledDiff fifthG fifthGp 5 epsFifth at hf
  have hperm:perturbed fifthGp epsFifth=fifthAmplitudes∘fifthPerm:=by
    rw[fifthGp_perm,perturbed_permute];rfl
  rw[hperm] at hf
  have hmoment:absWalshMoment fifthAmplitudes (2*(5/2))<
      absWalshMoment (fifthAmplitudes∘fifthPerm) (2*(5/2)):=by
    rw[show (2:ℝ)*(5/2)=5 by norm_num]
    exact sub_neg.mp (hf.symm ▸ mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos epsFifth_pos 5) hneg)
  exact ⟨hp,hsort,renyi_lt_of_absWalshMoment_permute _ (normSq_pos _ ⟨0,(hp 0).ne'⟩)
    _ (by norm_num) hmoment⟩

#print axioms fifth_scaled_zero
#print axioms explicit_fifth_counterexample
end E27
end
