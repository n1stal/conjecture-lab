module

public import NaturalHarmonicExact
public import PairHarmonicBounds

@[expose] public section

-- These seven options govern style-only diagnostics, not kernel or axiom checking.
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.style.haveILetI false
namespace Pancake
open scoped BigOperators
open Finset
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 1000000

def cNeg : ℝ:=623/1000
def negS (n:ℕ):ℝ:=exactS (n-2)
def negEPS (n:ℕ):ℝ:=1/((n:ℝ)-negS n)
def negLambda (n:ℕ):ℝ:=1-negEPS n
def negDen (n:ℕ)(c:ℝ):ℝ:=(n:ℝ)-2-c+negEPS n
def negTerm (n:ℕ)(d:ℕ):ℝ:=
    ((n-d-1:ℕ):ℝ)^2 / (((d:ℝ)-negLambda n)*((n-d:ℕ):ℝ))
def negTailSum (n:ℕ):ℝ:=∑d∈Ico 2 (n-1),negTerm n d
def negA (n:ℕ)(c:ℝ):ℝ:=
  ((n:ℝ)-1)*negEPS n-c-((n:ℝ)-2)*c^2/negDen n c-
    (c*(1+c)/negDen n c)^2*negTailSum n

theorem harmonic_le_n (n:ℕ):harmonic n≤(n:ℝ):=by
  unfold harmonic
  have h:(∑i:Fin n,1/(i.val+1:ℝ))≤∑_i:Fin n,(1:ℝ):=sum_le_sum (fun i _=>by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith [show 0≤(i.val:ℝ) by positivity])
  simpa using h

theorem neg_den_pos {n:ℕ}(hn:2≤ n):0<(n:ℝ)-negS n:=by
  unfold negS
  have h:exactS (n-2)≤((n-2:ℕ):ℝ):=(exactS_le_harmonic _).trans (harmonic_le_n _)
  rw [Nat.cast_sub hn,Nat.cast_ofNat] at h
  linarith

theorem neg_eps_pos {n:ℕ}(hn:2≤ n):0< negEPS n:=one_div_pos.mpr (neg_den_pos hn)
theorem neg_eps_identity {n:ℕ}(hn:2≤ n):negEPS n*((n:ℝ)-negS n)=1:=by
  unfold negEPS
  field_simp [ne_of_gt (neg_den_pos hn)]

theorem neg_beta_lower {n:ℕ}(hn:2≤ n):negLambda n≤ beta2 n:=by
  obtain ⟨l,rfl⟩:=Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 2 l]
  have h:0<(l+2:ℝ)-exactS l:=by
    have hh:=neg_den_pos (n:=l+2) (by omega)
    simpa [negS,Nat.add_sub_cancel] using hh
  have hL:=beta2_exact_schur h
  simpa [negLambda,negEPS,negS,Nat.cast_add,Nat.cast_ofNat,Nat.add_sub_cancel] using hL

theorem neg_N_pos {n:ℕ}(hn:3≤ n)(c:ℝ)(hc:c< 1):0< negDen n c:=by
  unfold negDen
  have hnR:(3:ℝ)≤ n:=by exact_mod_cast hn
  linarith [neg_eps_pos (by omega :2≤ n)]

theorem negS_le_H {n:ℕ}(hn:4≤ n):negS n≤ harmonic (n-3):=by
  let l:=n-3
  have hl:1≤ l:=by dsimp[l];omega
  have hH:1≤ harmonic l:=by
    have h:=harmonic_mono hl
    simpa [harmonic,Fin.sum_univ_succ] using h
  have he:n-2=l+1:=by dsimp[l];omega
  unfold negS
  rw [he]
  unfold exactS
  rw [harmonic_succ,Nat.cast_add,Nat.cast_one]
  have hp:0<(l:ℝ)+1:=by positivity
  have hh:((l:ℝ)+1)*(harmonic l+1/((l:ℝ)+1))=((l:ℝ)+1)*harmonic l+1:=by field_simp
  rw [hh]
  change (((l:ℝ)+1)*harmonic l+1)/((l:ℝ)+1+1)≤ harmonic l
  apply (div_le_iff₀ (by positivity)).mpr
  nlinarith only [hH]

theorem harmonic64_sharp : harmonic 64≤ 5:=by
  have h:(∑i∈range 64,(1:ℚ)/(i+1:ℚ))≤ 5:=by
    decide +kernel
  rw [harmonic_range]
  have hR:((∑i∈range 64,(1:ℚ)/(i+1:ℚ)):ℝ)≤ 5:=by exact_mod_cast h
  push_cast at hR
  exact hR

theorem harmonic_ratio64 {n:ℕ}(hn:64≤ n):harmonic n/(n:ℝ)≤ 5/64:=by
  have h:=harmonic_ratio_mono (by omega :0< 64) hn
  have hh:=div_le_div_of_nonneg_right harmonic64_sharp (by norm_num :0≤(64:ℝ))
  norm_num at h hh ⊢
  linarith

theorem negative_large_bounds {n:ℕ}(hn:64≤ n):
    1≤ harmonic (n-3) ∧ harmonic (n-3)≤(5/64:ℝ)*(n:ℝ) ∧
    negS n≤ harmonic (n-3) ∧ negEPS n*(n:ℝ)≤ 64/59 ∧
    negEPS n≤ cNeg ∧ 0< negEPS n:=by
  have hnR:(64:ℝ)≤ n:=by exact_mod_cast hn
  have hpos:0<(n:ℝ):=by positivity
  have h1:1≤ harmonic (n-3):=by
    have h:=harmonic_mono (show 1≤ n-3 by omega)
    simpa [harmonic,Fin.sum_univ_succ] using h
  have h2: harmonic (n-3)≤(5/64:ℝ)*(n:ℝ):=
    (harmonic_mono (show n-3≤ n by omega)).trans ((div_le_iff₀ hpos).mp (harmonic_ratio64 hn))
  have h3:=negS_le_H (show 4≤ n by omega)
  have h4:negEPS n*(n:ℝ)≤ 64/59:=by
    have hD:(59/64:ℝ)*(n:ℝ)≤(n:ℝ)-negS n:=by linarith
    have hE:=neg_eps_identity (by omega :2≤ n)
    have hmul:=mul_le_mul_of_nonneg_left hD (neg_eps_pos (by omega :2≤ n)).le
    nlinarith only [hmul,hE]
  have h5:negEPS n≤ cNeg:=by
    have hm:=mul_le_mul_of_nonneg_left hnR (neg_eps_pos (by omega :2≤ n)).le
    unfold cNeg
    linarith
  exact ⟨h1,h2,h3,h4,h5,neg_eps_pos (by omega)⟩

theorem reciprocal_lower (j:ℝ)(e:ℝ)(hj:0< j)(he:0≤ e):
    1/j-e/j^2≤ 1/(j+e):=by
  have hpos:0< j+e:=by linarith
  apply (le_div_iff₀ hpos).mpr
  have hEq:(1/j-e/j^2)*(j+e)=1-e^2/j^2:=by field_simp;ring
  rw [hEq]
  linarith [show 0≤ e^2/j^2 by positivity]

theorem reciprocal_sq_sum_sharp (k:ℕ)(hk:0< k):
    (∑i∈Ico 1 (k+1),1/(i:ℝ)^2)≤ 2-1/(k:ℝ):=by
  obtain ⟨u,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hk.ne'
  clear hk
  induction u with
  | zero => norm_num [Finset.sum_Ico_eq_sum_range,Finset.sum_range_succ]
  | succ u ih =>
    simp only [Nat.succ_eq_add_one] at ih ⊢
    rw [sum_Ico_succ_top (by omega)]
    have h : (1:ℝ)/((u:ℝ)+2)^2≤ 1/((u:ℝ)+1)-1/((u:ℝ)+2):=by
      field_simp
      nlinarith [show 0≤(u:ℝ) by positivity]
    have hnat:u+1+1=u+2:=by omega
    rw [hnat] at ih
    push_cast at ih ⊢
    have hreal:(u:ℝ)+1+1=(u:ℝ)+2:=by ring
    rw [hreal]
    linarith only [h,ih]

theorem reciprocal_sq_sum_le (k:ℕ):
    (∑i∈Ico 1 (k+1),1/(i:ℝ)^2)≤ 2:=by
  by_cases hk:k=0
  · subst k;norm_num
  · have hs:=reciprocal_sq_sum_sharp k (Nat.pos_of_ne_zero hk)
    linarith [show 0≤ 1/(k:ℝ) by positivity]

end
end Pancake
