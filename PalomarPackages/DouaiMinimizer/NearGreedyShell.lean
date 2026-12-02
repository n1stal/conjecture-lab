module
public import SlackShell
public import MonotoneRigidity
@[expose] public section
namespace DouaiSharp
open Finset

theorem high_prefix {d n:ℕ}(hd:1≤d)(hn:2≤n)(hdn:n≤d)(b:ℕ→ℝ)(hb:∀i≤d,0<b i)
    (ho:∀i<d,b (i+1)≤b i)(ht:pref b (d+1)=1)(hround:RoundingLaw d b)
    (high:cut n < ∑i∈range (d+1),(b i)^2): ∀i<n,b i≤term i:=by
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
  exact base n hdn le_rfl

theorem high_tail_shell_strengthened {d k:ℕ}(hk:3≤k)(hkd:k≤d)(b:ℕ→ℝ)(hb:∀i≤d,0<b i)
    (ho:∀i<d,b (i+1)≤b i)(ht:pref b (d+1)=1)
    (base:∀i<k,b i≤term i)
    (high:cut k < ∑i∈range (d+1),(b i)^2):
    (∀i<k,((den k:ℝ)+2)*b i>(den k:ℝ)*term i) ∧
    pref term k-pref b k < 1/((den k:ℝ)*((den (k-1):ℝ)-2)) ∧
    (2/((den (k-1):ℝ)+1)-(pref term k-pref b k))*(pref term k-pref b k) ≤
    (∑i∈range k,(term i)^2)-(∑i∈range k,(b i)^2):=by
  let L:ℝ:=den (k-1)
  let H:ℝ:=den k
  let D:ℝ:=pref term k-pref b k
  let R:ℝ:=1-pref b k
  have hL:0<L:=by dsimp [L];exact_mod_cast den_pos (k-1)
  have hH:0<H:=by dsimp [H];exact_mod_cast den_pos k
  have hL6:6≤L:=by
    dsimp [L];exact_mod_cast den_mono (show 2≤k-1 by omega)
  have hrec:H=L*(L+1):=by
    obtain ⟨m,rfl⟩ : ∃m,k=m+1:=⟨k-1,by omega⟩
    simp [H,L,den]
  have hD:0≤D:=sub_nonneg.mpr (sum_le_sum (fun i hi=>base i (mem_range.mp hi)))
  have hR:R=D+1/H:=by
    dsimp [R,D,H];rw [term_pref];ring
  have maj (i:ℕ)(hi:i<d):pref b (i+1)≤pref (padded (k-1)) (i+1):=by
    by_cases hh:i+1≤k-1
    · rw [padded_pref_le (by omega),model_pref hh]
      exact sum_le_sum (fun j hj=>base j (by have:=mem_range.mp hj;omega))
    · rw [padded_total (by omega),←ht]
      exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
        (fun j hj _=>(hb j (by have:=mem_range.mp hj;omega)).le)
  have hg:=square_gap d (k-1) b (padded (k-1)) (by omega)
    (by rw [ht,padded_total (by omega)]) maj ho (fun i _=>padded_antitone (by omega))
  have Hk:k-1+1=k:=by omega
  rw [Hk,padded_total (by omega),padded_sq_total (by omega)] at hg
  have hgap:padded (k-1) (k-1)-padded (k-1) k=1/L:=by simp [padded,model,L,show ¬k≤k-1 by omega]
  rw [hgap] at hg
  change R*(1/L)≤(∑i∈range (k-1),(term i)^2)+1/L^2-∑i∈range (d+1),(b i)^2 at hg
  have hcut:cut k=(∑i∈range (k-1),(term i)^2)+1/(L+1)^2-1/H^2:=by
    unfold cut;rw [←Hk,pref_succ,Hk];simp only [pref];rw [show term (k-1)=1/(L+1) by rfl,div_pow,one_pow]
  have hgap2:1/L^2-1/(L+1)^2+1/H^2=2/(L*H):=by
    rw [hrec];field_simp;ring
  have Rlt:R<2/H:=by
    apply (lt_of_mul_lt_mul_right _ (show 0≤1/L by positivity))
    calc R*(1/L) ≤ _:=hg
         _ < 1/L^2-1/(L+1)^2+1/H^2:=by linarith
         _ = (2/H)*(1/L):=by rw [hgap2];ring
  have Dlt:D<1/H:=by
    rw [hR,show 2/H=2*(1/H) by ring] at Rlt
    linarith only [Rlt]
  let S:=range (d+1) \ range k
  have hs:∑i∈S,b i=R:=by
    have e:=sum_sdiff (range_mono (show k≤d+1 by omega)) (f:=b)
    change (∑i∈S,b i)+pref b k=pref b (d+1) at e
    rw [ht] at e;dsimp [R];linarith
  have tail_sq:∑i∈S,(b i)^2≤R^2:=by
    rw [pow_two,←hs,mul_sum]
    apply sum_le_sum;intro i hi
    have hi':i≤d:=Nat.le_of_lt_succ (mem_range.mp (mem_sdiff.mp hi).1)
    have Hs:b i≤∑j∈S,b j:=single_le_sum
      (fun j hj=>(hb j (Nat.le_of_lt_succ (mem_range.mp (mem_sdiff.mp hj).1))).le) hi
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right Hs (hb i hi').le
  have tot:=sum_sdiff (range_mono (show k≤d+1 by omega)) (f:=fun i=>(b i)^2)
  change (∑i∈S,(b i)^2)+(∑i∈range k,(b i)^2)=_ at tot
  have highloss:(∑i∈range k,(term i)^2)-(∑i∈range k,(b i)^2)<R^2+1/H^2:=by
    change (∑i∈range k,(term i)^2)-1/H^2 < _ at high
    linarith
  have delta_sum:∑i∈range k,(term i-b i)=D:=by simp [D,pref,sum_sub_distrib]
  have low (i:ℕ)(hi:i<k):1/(L+1)≤term i:=term_antitone (show i≤k-1 by omega)
  have delta_le (i:ℕ)(hi:i<k):term i-b i≤D:=by
    rw [←delta_sum]
    exact single_le_sum (fun j hj=>sub_nonneg.mpr (base j (mem_range.mp hj))) (mem_range.mpr hi)
  have lowerloss:(2/(L+1)-D)*D≤(∑i∈range k,(term i)^2)-(∑i∈range k,(b i)^2):=by
    rw [←sum_sub_distrib,←delta_sum,mul_sum]
    apply sum_le_sum;intro i hi
    have I:=mem_range.mp hi
    calc _ ≤ (term i+b i)*(term i-b i):=by
           apply mul_le_mul_of_nonneg_right
           · rw [delta_sum,show 2/(L+1)=2*(1/(L+1)) by ring]
             linarith only [low i I,delta_le i I]
           · exact sub_nonneg.mpr (base i I)
         _ = _:=by ring
  have q:1/(L+1)=L/H:=by rw [hrec];field_simp
  have hsmall:D<1/(H*(L-2)):=by
    by_contra! h
    have hL2:0<L-2:=by linarith
    have h1:(L-2)*D≥1/H:=by
      apply (div_le_iff₀ hH).2
      have hh := (div_le_iff₀ (mul_pos hH hL2)).mp h
      nlinarith only [hh]
    have h2:0≤D*(1/H-D):=mul_nonneg hD (sub_nonneg.mpr Dlt.le)
    rw [show 2/(L+1)=2*(L/H) by rw [←q];ring] at lowerloss
    rw [hR] at highloss
    have h3: ((L-2)*D)*(1/H)≥(1/H)*(1/H):=mul_le_mul_of_nonneg_right h1 (by positivity)
    have e:1/H^2=(1/H)^2:=by ring
    rw [e] at highloss
    rw [show L/H=L*(1/H) by ring] at lowerloss
    nlinarith only [h2,h3,lowerloss,highloss]
  refine ⟨?_,hsmall,lowerloss⟩
  intro i hi
  have hratio:1/(H*(L-2))≤(2/(H+2))*(1/(L+1)):=by
    rw [div_mul_div_comm];norm_num only [mul_one]
    apply (div_le_div_iff₀ (show 0<H*(L-2) by exact mul_pos hH (by linarith)) (show 0<(H+2)*(L+1) by positivity)).mpr
    rw [hrec]
    nlinarith [mul_nonneg (show 0≤L-6 by linarith) (show 0≤L^2+L+1 by positivity)]
  have hdel:term i-b i<2/(H+2)*term i:=calc
    _ ≤ D:=delta_le i hi
    _ < 1/(H*(L-2)):=hsmall
    _ ≤ _:=hratio
    _ ≤ _:=mul_le_mul_of_nonneg_left (low i hi) (by positivity)
  have hd2: (H+2)*(term i-b i)<2*term i:=by
    calc _ < (H+2)*(2/(H+2)*term i):=mul_lt_mul_of_pos_left hdel (by positivity)
         _ = _:=by field_simp
  linarith
theorem high_tail_shell {d k:ℕ}(hk:3≤k)(hkd:k≤d)(b:ℕ→ℝ)(hb:∀i≤d,0<b i)
    (ho:∀i<d,b (i+1)≤b i)(ht:pref b (d+1)=1)
    (base:∀i<k,b i≤term i)
    (high:cut k < ∑i∈range (d+1),(b i)^2):
    ∀i<k,((den k:ℝ)+2)*b i>(den k:ℝ)*term i:=
  (high_tail_shell_strengthened hk hkd b hb ho ht base high).1

theorem weighted_slack_shell {k:ℕ}(b:ℕ→ℝ)(z:ℕ→ℕ)
    (hwin:∀i<k,((den k:ℝ)+2)*b i>(den k:ℝ)*term i)
    (hslacks:∑i∈range k,b i*(z i:ℝ)≤1):
    slackNum k z<den k+2:=by
  have hsum:(slackNum k z:ℝ)=∑i∈range k,(den k:ℝ)*term i*(z i:ℝ):=by
    unfold slackNum
    push_cast
    apply sum_congr rfl
    intro i hi
    rw [coef_eq k i (mem_range.mp hi)]
  by_cases allzero:∀i<k,z i=0
  · have hz:slackNum k z=0:=by
      unfold slackNum
      apply sum_eq_zero
      intro i hi
      rw [allzero i (mem_range.mp hi),mul_zero]
    omega
  push Not at allzero
  obtain ⟨i,hi,hn⟩:=allzero
  have hstrict: (∑j∈range k,(den k:ℝ)*term j*(z j:ℝ))<
      ∑j∈range k,((den k:ℝ)+2)*b j*(z j:ℝ):=by
    apply sum_lt_sum
    · intro j hj
      exact mul_le_mul_of_nonneg_right (hwin j (mem_range.mp hj)).le (Nat.cast_nonneg _)
    · exact ⟨i,mem_range.mpr hi,mul_lt_mul_of_pos_right (hwin i hi) (by exact_mod_cast Nat.pos_of_ne_zero hn)⟩
  rw [←hsum] at hstrict
  have he:(∑j∈range k,((den k:ℝ)+2)*b j*(z j:ℝ))=
      ((den k:ℝ)+2)*(∑j∈range k,b j*(z j:ℝ)):=by
    rw [mul_sum]
    apply sum_congr rfl
    intro j hj
    ring
  rw [he] at hstrict
  have bound:=hstrict.trans_le (mul_le_mul_of_nonneg_left hslacks (by positivity))
  rw [mul_one] at bound
  exact_mod_cast bound
#print axioms high_tail_shell_strengthened
#print axioms weighted_slack_shell
end DouaiSharp
