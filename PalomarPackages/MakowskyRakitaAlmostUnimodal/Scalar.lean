module
public import Model
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
namespace RandomIndependent
open Finset
noncomputable section

def muExpected (n k:ℕ):ℝ:=(n.choose k:ℝ)/(2:ℝ)^(k.choose 2)

def meanRatio (n k:ℕ):ℝ:=((n-k:ℕ):ℝ)/((k+1:ℕ):ℝ)/(2:ℝ)^k

theorem muExpected_pos (n k:ℕ)(h:k≤n):0<muExpected n k:=by
  unfold muExpected
  exact div_pos (by exact_mod_cast Nat.choose_pos h) (by positivity)

theorem meanRatio_nonneg (n k:ℕ):0≤meanRatio n k:=by unfold meanRatio;positivity

theorem choose_two_succ (k:ℕ):(k+1).choose 2=k.choose 2+k:=by
  cases k with
  | zero=>decide
  | succ k=>rw[Nat.choose_succ_succ];simp;omega

theorem muExpected_succ (n k:ℕ):muExpected n (k+1)=muExpected n k*meanRatio n k:=by
  unfold muExpected meanRatio
  have h:=Nat.choose_succ_right_eq n k
  have hR:((n.choose (k+1):ℕ):ℝ)*((k+1:ℕ):ℝ)=(n.choose k:ℝ)*((n-k:ℕ):ℝ):=by exact_mod_cast h
  rw[choose_two_succ,pow_add]
  have ha:((k+1:ℕ):ℝ)≠0:=by positivity
  have hb:(2:ℝ)^(k.choose 2)≠0:=by positivity
  have hc:(2:ℝ)^k≠0:=by positivity
  field_simp [ha,hb,hc]
  nlinarith only [hR]

theorem meanRatio_step (n k:ℕ)(_hk:k<n):meanRatio n (k+1)≤meanRatio n k/2:=by
  unfold meanRatio
  rw[pow_succ]
  have h₂:0<((k+1+1:ℕ):ℝ):=by positivity
  have h₁:0<((k+1:ℕ):ℝ):=by positivity
  have hpow:0<(2:ℝ)^k:=by positivity
  have hh:((n-(k+1:ℕ):ℕ):ℝ)/((k+1+1:ℕ):ℝ) ≤ ((n-k:ℕ):ℝ)/((k+1:ℕ):ℝ):=by
    apply (div_le_div_iff₀ h₂ h₁).2
    have hN:((n-(k+1:ℕ):ℕ):ℝ)≤((n-k:ℕ):ℝ):=by exact_mod_cast Nat.sub_le_sub_left (show k≤k+1 by omega) n
    have hK:((k+1:ℕ):ℝ)≤((k+1+1:ℕ):ℝ):=by exact_mod_cast (show k+1≤k+1+1 by omega)
    exact mul_le_mul hN hK (by positivity) (by positivity)
  calc
    _ ≤ (((n-k:ℕ):ℝ)/((k+1:ℕ):ℝ))/((2:ℝ)^k*2) := div_le_div_of_nonneg_right hh (by positivity)
    _ = _ := by ring

theorem meanRatio_later (n i j:ℕ)(hij:i<j)(hj:j≤n):
    meanRatio n j≤meanRatio n i/2:=by
  obtain ⟨d,hd⟩:=Nat.exists_eq_add_of_le (show i+1≤j by omega)
  rw[hd]
  have H:∀d:ℕ,i+1+d≤n→meanRatio n (i+1+d)≤meanRatio n i/2:=by
    intro d
    induction d with
    | zero=>
      intro hh
      simpa using meanRatio_step n i (by omega)
    | succ d ih=>
      intro hh
      have hStep:=meanRatio_step n (i+1+d) (by omega)
      have hNonneg:=meanRatio_nonneg n (i+1+d)
      rw[show i+1+(d+1)=i+1+d+1 by omega]
      exact hStep.trans (by linarith [ih (by omega)])
  exact H d (by omega)

theorem prefix_descent_forces_later {V:Type*}[Fintype V][DecidableEq V](G:SimpleGraph V)(K:ℕ)
    (hK:K≤Fintype.card V)
    (hclose:∀k ≤ K,|(indepCount G k:ℝ)-muExpected (Fintype.card V) k|≤muExpected (Fintype.card V) k/10)
    {i j:ℕ}(hi:i<j)(hj:j<K)(hfall:indepCount G (i+1) ≤ indepCount G i):
    indepCount G (j+1) < indepCount G j:=by
  let n:=Fintype.card V
  let μ:=muExpected n
  have hi1:=hclose i (by omega)
  have hi2:=hclose (i+1) (by omega)
  have hj1:=hclose j (by omega)
  have hj2:=hclose (j+1) (by omega)
  change |(indepCount G i:ℝ)-μ i| ≤ μ i/10 at hi1
  change |(indepCount G (i+1):ℝ)-μ (i+1)| ≤ μ (i+1)/10 at hi2
  change |(indepCount G j:ℝ)-μ j| ≤ μ j/10 at hj1
  change |(indepCount G (j+1):ℝ)-μ (j+1)| ≤ μ (j+1)/10 at hj2
  rw[abs_le] at hi1 hi2 hj1 hj2
  have hfallR:(indepCount G (i+1):ℝ) ≤ indepCount G i:=by exact_mod_cast hfall
  have hm: (9/10:ℝ)*μ (i+1)≤(11/10:ℝ)*μ i:=by linarith
  have hmI:μ (i+1)=μ i*meanRatio n i:=muExpected_succ n i
  rw[hmI] at hm
  have hμi:0<μ i:=muExpected_pos n i (by omega)
  have hRatio:meanRatio n i≤11/9:=by
    by_contra! hh
    have hp:=mul_pos hμi (show 0<meanRatio n i-11/9 by linarith)
    nlinarith
  have hRatioJ:=meanRatio_later n i j hi (by omega)
  have hRatioJ':meanRatio n j≤11/18:=by linarith
  have hμj:0<μ j:=muExpected_pos n j (by omega)
  have hmJ:μ (j+1)=μ j*meanRatio n j:=muExpected_succ n j
  have hM:μ (j+1)≤(11/18:ℝ)*μ j:=by rw[hmJ,mul_comm];exact mul_le_mul_of_nonneg_right hRatioJ' hμj.le
  have hstrict:(indepCount G (j+1):ℝ) < indepCount G j:=by linarith
  exact_mod_cast hstrict

theorem prefix_tail_unimodal {V:Type*}[Fintype V][DecidableEq V](G:SimpleGraph V)(K:ℕ)
    (hK:K≤Fintype.card V)
    (hclose:∀k ≤ K,|(indepCount G k:ℝ)-muExpected (Fintype.card V) k|≤muExpected (Fintype.card V) k/10)
    (htail:∀k≥K,k<Fintype.card V→indepCount G (k+1) ≤ indepCount G k):Unimodal G:=by
  classical
  by_cases hAny:∃i<K,indepCount G (i+1) ≤ indepCount G i
  · let i:=Nat.find hAny
    have hi: i<K∧indepCount G (i+1) ≤ indepCount G i:=Nat.find_spec hAny
    refine ⟨i,by omega,?_,?_⟩
    · intro k hk
      by_contra! h
      have hm:=Nat.find_min hAny hk
      exact hm ⟨by omega,h.le⟩
    · intro k hk hkn
      by_cases hki:k=i
      · simpa[hki] using hi.2
      · by_cases hkK:k<K
        · exact (prefix_descent_forces_later G K hK hclose (show i<k by omega) hkK hi.2).le
        · exact htail k (by omega) hkn
  · refine ⟨K,hK,?_,htail⟩
    intro k hk
    by_contra! hn
    exact hAny ⟨k,hk,hn.le⟩

#print axioms prefix_tail_unimodal

end
end RandomIndependent
