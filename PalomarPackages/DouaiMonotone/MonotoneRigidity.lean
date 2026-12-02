module
public import MonotoneCut
@[expose] public section
namespace DouaiSharp
open Finset
theorem small_largest_cut {d n:ℕ}(hn:2≤n)(b:ℕ→ℝ)(hp:∀i≤d,0≤b i)(ht:pref b (d+1)=1)(hm:∀i≤d,b i≤1/3):
  (∑i∈range (d+1),(b i)^2)≤cut n:=by
  calc _ ≤ (∑ i∈range (d+1),b i)*(1/3):=by
              rw [sum_mul];apply sum_le_sum;intro i hi
              have I:=Nat.le_of_lt_succ (mem_range.mp hi)
              nlinarith [mul_nonneg (hp i I) (sub_nonneg.mpr (hm i I))]
       _ = cut 2:=by change pref b (d+1)*(1/3)=_;rw [ht];norm_num [cut,pref,sum_range_succ,term,den]
       _ ≤ _:=cut_mono hn
/-- If the finite threshold is exceeded then either the weights are exactly the greedy circuit,
or the support has full dimension and all but the last two weights lie in their narrow Sylvester windows. -/
theorem cut_rigidity {d n:ℕ}(hd:1≤d)(hn:2≤n)(hdn:d≤n)(b:ℕ→ℝ)(hb:∀i≤d,0<b i)
    (ho:∀i<d,b (i+1)≤b i)(ht:pref b (d+1)=1)(hround:RoundingLaw d b)
    (high:cut n < ∑i∈range (d+1),(b i)^2):
    (∀i≤d,b i=model d i) ∨ (d=n ∧ (∀i<n-1, b i≤term i ∧ 
       ((den (n-1):ℝ)*term i)<((den (n-1):ℝ)+1)*b i)) :=by
  have hstart : b 0 ≤ term 0 := by
    by_contra! h
    norm_num [term,den] at h
    let m : ℕ→ℕ:= fun i => if i=0 then 1 else 0
    have hr := hround m 1 (by simp [m]) (by
      intro i hi; by_cases eq:i=0
      · subst i; simp [m]; linarith
      · simp [m,eq]; linarith [hb i hi]) 1 hd
    norm_num [m] at hr; linarith [hb 1 hd]

  have nofail (k:ℕ)(hk:1≤k)(hkd:k≤d)(hkn:k<n)(base:∀i<k,b i≤term i):
      ¬∃ j<k,((den k:ℝ)+1)*b j≤(den k:ℝ)*term j :=by
    rintro ⟨j,hj,hf⟩
    by_cases last:k=1
    · subst k
      have eje:j=0:=by omega
      subst j;norm_num [den,term] at hf
      exact (not_lt_of_ge (small_largest_cut hn b (fun i hi=>(hb i hi).le) ht
        (fun i hi=>by linarith [sorted_prefix b ho i hi]))) high
    · exact (not_lt_of_ge ((prefix_failure_cut (by omega) hkd hj b (fun i hi=>(hb i hi).le) ho ht base hf).trans
           (cut_mono (by omega)))) high
  have next (k:ℕ)(hk:1≤k)(hkd:k≤d)(hkn:k<n)(base:∀i<k,b i≤term i):
      (∀i≤d,b i=padded k i) ∨ b k≤term k:=by
    have sn:=nofail k hk hkd hkn base
    push Not at sn
    by_cases large : b k ≤ term k
    · exact Or.inr large
    left
    have hkreal : 0<(den k:ℝ) := by exact_mod_cast den_pos k
    have hr := hround (rounded k) (den k) (rounded_sum hkd) (by
      intro i hi
      by_cases pre:i<k
      · rw [rounded_real]
        simp [padded,model,pre,pre.le]; exact sn i pre
      by_cases eq:i=k
      · subst i
        simp [rounded]
        have hx := (div_lt_iff₀ (show (0:ℝ)<den k+1 by positivity)).mp (lt_of_not_ge large)
        linarith
      · simp [rounded,pre,eq]; exact mul_pos (by positivity) (hb i hi))
    intro i hi
    have H:=hr i hi; rw [rounded_real] at H
    exact (mul_left_cancel₀ hkreal.ne' H).symm
  have base:∀k,k≤d → k≤n → ∀i<k,b i≤term i:=by
    intro k;induction k with
    | zero=>simp
    | succ k ih=>
      intro hkd hkn i hi
      by_cases iz:i<k
      · exact ih (by omega) (by omega) i iz
      have ie:i=k:=by omega
      subst i
      by_cases kz:k=0
      · simpa [kz] using hstart
      rcases next k (by omega) (by omega) (by omega) (ih (by omega) (by omega)) with eq|small
      · have eo:=eq (k+1) (by omega)
        simp [padded] at eo
        linarith [hb (k+1) (by omega)]
      · exact small
  by_cases full:d=n
  · right;refine ⟨full,?_⟩
    intro i hi
    have pre:=base (n-1) (by omega) (by omega)
    have nof:=nofail (n-1) (by omega) (by omega) (by omega) pre
    exact ⟨pre i hi,lt_of_not_ge (fun h=>nof ⟨i,hi,h⟩)⟩
  left
  rcases next d hd (le_refl d) (by omega) (base d (le_refl d) hdn) with eq|small
  · intro i hi;simpa [padded,hi] using eq i hi
  · have hs:=sum_le_sum (s:=range d) (f:=b) (g:=term)
       (fun i hi=>base d (le_refl d) hdn i (mem_range.mp hi))
    change pref b d≤pref term d at hs
    rw [term_pref] at hs
    rw [pref_succ] at ht
    dsimp [term] at small
    have hdpos : 0<(den d:ℝ):=by exact_mod_cast den_pos d
    have hh : 1/((den d:ℝ)+1)<1/(den d:ℝ):=one_div_lt_one_div_of_lt hdpos (by linarith)
    linarith
end DouaiSharp
#print axioms DouaiSharp.cut_rigidity
