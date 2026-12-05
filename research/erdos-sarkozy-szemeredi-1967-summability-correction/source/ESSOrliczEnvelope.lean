module
public import ESSOrliczBandReciprocal
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section
namespace ESS1967
open Finset BenkoskiErdos1974
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 350000

def orliczSeparated (c:ℝ) (x:ℕ→ℝ) : Prop :=
  ∀ i, (1+c)*prescribedL (x i) ≤ prescribedL (x (i+1))

lemma orlicz_loglog_ge_one {x:ℝ}(hx:100≤x) : 1≤prescribedL x := by
  have hlog : 3<Real.log x := by
    have h := Real.log_le_log (by norm_num : (0:ℝ)<2^6) (show (2:ℝ)^6≤x by linarith)
    rw [Real.log_pow] at h
    norm_num at h
    linarith [Real.log_two_gt_d9]
  unfold prescribedL
  have h := Real.log_le_log (Real.exp_pos 1) (show Real.exp 1 ≤ Real.log x by
    linarith [Real.exp_one_lt_three])
  simpa only [Real.log_exp] using h

lemma orlicz_log_ge_one {x:ℝ}(hx:100≤x) : 1≤Real.log x := by
  have h := Real.log_le_log (Real.exp_pos 1) (show Real.exp 1≤x by
    linarith [Real.exp_one_lt_three])
  simpa only [Real.log_exp] using h

lemma orlicz_prefix_envelope {x:ℝ}(hx:100≤x) :
    prescribedL x-1≤harmMass (orliczPrimePrefix x) ∧
    harmMass (orliczPrimePrefix x)≤prescribedL x+6 ∧
    primeEulerProduct (orliczPrimePrefix x)≤18*Real.log x := by
  let X:=⌈x⌉₊
  have hXge:x≤(X:ℝ):=Nat.le_ceil x
  have hXlt:(X:ℝ)<x+1:=Nat.ceil_lt_add_one (by linarith)
  have hX2:2≤X:=by
    have hh:(2:ℝ)≤(X:ℝ):=by linarith
    exact_mod_cast hh
  have hlog:1≤Real.log x:=orlicz_log_ge_one hx
  have hlg:Real.log x≤Real.log (X:ℝ):=Real.log_le_log (by linarith) hXge
  have hlu:Real.log (X:ℝ)≤2*Real.log x:=by
    have h:=Real.log_le_log (by linarith : (0:ℝ)<X) (show (X:ℝ)≤2*x by linarith)
    rw [Real.log_mul (by norm_num) (by linarith : x≠0)] at h
    linarith [Real.log_two_lt_d9]
  have hlo:=harmonic_full_lower X hX2
  have hhi:=full_prime_reciprocal_upper X hX2
  change harmMass (allPrimeSet X)≤Real.log (Real.log (X:ℝ))+5 at hhi
  have h1:=Real.log_le_log (by linarith : 0<Real.log x) hlg
  have h2:=Real.log_le_log (by linarith : 0<Real.log (X:ℝ)) hlu
  rw [Real.log_mul (by norm_num) (by linarith : Real.log x≠0)] at h2
  have he:=primeEulerProduct_upper X hX2
  change (Real.log (Real.log x)-1≤harmMass (allPrimeSet X)) ∧
    harmMass (allPrimeSet X)≤Real.log (Real.log x)+6 ∧
    primeEulerProduct (allPrimeSet X)≤18*Real.log x
  exact ⟨by linarith [Real.log_two_lt_d9],by linarith [Real.log_two_lt_d9],by linarith⟩

lemma orlicz_seq_mono {c:ℝ}{x:ℕ→ℝ}(hc:0<c) (hx:∀i,100<x i)
    (hg:orliczSeparated c x) : Monotone x := by
  apply monotone_nat_of_le_succ
  intro i
  by_contra! h
  have H:=prescribedL_strict (show 1<x (i+1) by linarith [hx (i+1)]) h
  have hL:=orlicz_loglog_ge_one (hx i).le
  have hp:=mul_pos hc (show 0<prescribedL (x i) by linarith)
  have hs:=hg i
  nlinarith

lemma orlicz_prev_ge {x:ℕ→ℝ}(hx:∀i,100<x i) (i:ℕ) :
    100≤orliczPrev x i := by
  by_cases hi:i=0
  · simp [orliczPrev,hi]
  · simpa [orliczPrev,hi] using (hx (i-1)).le

lemma orlicz_prev_le {x:ℕ→ℝ}(hx:∀i,100<x i) (hm:Monotone x) (i:ℕ) :
    orliczPrev x i≤x i := by
  by_cases hi:i=0
  · simpa [orliczPrev,hi] using (hx i).le
  · simpa [orliczPrev,hi] using hm (show i - 1 ≤ i by omega)

lemma orlicz_prev_ge_old {x:ℕ→ℝ}(hm:Monotone x){i j:ℕ}(hij:i<j) :
    x i≤orliczPrev x j := by
  have hj:j≠0:=by omega
  simpa [orliczPrev,hj] using hm (show i ≤ j - 1 by omega)

lemma orlicz_new_large {x:ℕ→ℝ}(hx:∀i,100<x i) (i p:ℕ)
    (hp:p∈orliczBand x i) : 100<p := by
  have hpp:=orlicz_prefix_prime _ _ (Finset.mem_sdiff.mp hp).1
  have hn: p∉orliczPrimePrefix (orliczPrev x i):=(Finset.mem_sdiff.mp hp).2
  by_contra! h
  have hge: (100:ℝ)≤(⌈orliczPrev x i⌉₊:ℕ):=
    (orlicz_prev_ge hx i).trans (Nat.le_ceil _)
  have hnat:100≤⌈orliczPrev x i⌉₊:=by exact_mod_cast hge
  exact hn (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.le_trans (by decide : 1 ≤ 2) hpp.two_le,h.trans hnat⟩,hpp⟩)

lemma orlicz_prev_log_bound {c:ℝ}{x:ℕ→ℝ}
    (hc:0<c) (hx:∀i,100<x i) (hg:orliczSeparated c x) (i:ℕ) :
    prescribedL (orliczPrev x i)≤prescribedL (x i)/(1+c)+prescribedL 100 := by
  have hp:0<1+c:=by linarith
  have h100:=orlicz_loglog_ge_one (show (100:ℝ)≤100 by rfl)
  by_cases hi:i=0
  · simp only [orliczPrev,hi,ite_true]
    have hd:0≤prescribedL (x 0)/(1+c):=
      div_nonneg (by linarith [orlicz_loglog_ge_one (hx 0).le]) hp.le
    linarith
  · have hh:=hg (i-1)
    have he:i-1+1=i:=by omega
    rw [he] at hh
    have hh':prescribedL (x (i-1))≤prescribedL (x i)/(1+c):=
      (le_div_iff₀ hp).2 (by simpa [mul_comm] using hh)
    simp only [orliczPrev,hi,ite_false]
    linarith

lemma orlicz_band_harmonic {x:ℕ→ℝ}(hx:∀i,100<x i) (hm:Monotone x) (i:ℕ) :
    harmMass (orliczBand x i)≥prescribedL (x i)-prescribedL (orliczPrev x i)-7 := by
  have hQP:=orlicz_prefix_mono (orlicz_prev_le hx hm i)
  have hs: harmMass (orliczBand x i)+harmMass (orliczPrimePrefix (orliczPrev x i))=
      harmMass (orliczPrimePrefix (x i)) := by
    unfold orliczBand harmMass
    exact Finset.sum_sdiff hQP
  have h1:=(orlicz_prefix_envelope (hx i).le).1
  have h2:=(orlicz_prefix_envelope (orlicz_prev_ge hx i)).2.1
  linarith

#print axioms orlicz_prefix_envelope
#print axioms orlicz_band_harmonic
end
end ESS1967
