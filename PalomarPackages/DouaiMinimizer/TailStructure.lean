module
public import TwoTailShell
@[expose] public section
namespace DouaiSharp
open Finset

theorem syl_last {k:ℕ}(_hk:1≤k): (syl (k-1):ℝ)=(den (k-1):ℝ)+1:=by simp [syl]
theorem syl_bound {k i:ℕ}(hi:i<k):(syl i:ℝ)≤(den (k-1):ℝ)+1:=by
  simp only [syl,Nat.cast_add,Nat.cast_one,add_le_add_iff_right]
  exact_mod_cast den_mono (show i≤k-1 by omega)

theorem syl_earlier {k i:ℕ}(hk:3≤k)(hi:i<k-1): 2*(syl i:ℝ)≤(den (k-1):ℝ):=by
  have h:=den_mono (show i+1≤k-1 by omega)
  by_cases iz:i=0
  · subst i
    have hh:=den_mono (show 2≤k-1 by omega)
    norm_num [den,syl] at hh ⊢
    exact_mod_cast (show 4≤den (k-1) by omega)
  · have I:2 ≤ den i:=den_mono (show 1 ≤ i by omega)
    have e:den (i+1)=den i*syl i:=rfl
    rw [e] at h
    have g:2*syl i≤den (k-1):=(Nat.mul_le_mul_right _ I).trans h
    exact_mod_cast g

theorem term_syl (i:ℕ): (syl i:ℝ)*term i=1:=by
  simp only [syl,term,Nat.cast_add,Nat.cast_one]
  field_simp

theorem head_delta_le {k i:ℕ}(hi:i<k)(b:ℕ→ℝ)(base:∀j<k,b j≤term j):
    term i-b i≤pref term k-pref b k:=by
  rw [show pref term k-pref b k=∑j∈range k,(term j-b j) by simp [pref,sum_sub_distrib]]
  exact single_le_sum (fun j hj=>sub_nonneg.mpr (base j (mem_range.mp hj))) (mem_range.mpr hi)

theorem two_tail_large_integer {k i z:ℕ}(hk:3≤k)(hi:i<k)(b:ℕ→ℝ)
    (hb:0<b k)(base:∀j<k,b j≤term j)
    (small:pref term k-pref b k < 2*b k/((den (k-1):ℝ)+1))
    (hslack:b k*(z:ℝ)≤(syl i:ℝ)*(term i-b i)):
    z≤1 ∧ (i<k-1→z=0):=by
  have hD:0≤pref term k-pref b k:=sub_nonneg.mpr (sum_le_sum (fun j hj=>base j (mem_range.mp hj)))
  have diff:=head_delta_le hi b base
  have sp:0<(syl i:ℝ):=by exact_mod_cast syl_pos i
  have dp:0<(den (k-1):ℝ)+1:=by positivity
  have h1:b k*(z:ℝ)<2*b k:=calc
    _ ≤ _:=hslack
    _ ≤ (syl i:ℝ)*(pref term k-pref b k):=mul_le_mul_of_nonneg_left diff sp.le
    _ ≤ ((den (k-1):ℝ)+1)*(pref term k-pref b k):=mul_le_mul_of_nonneg_right (syl_bound hi) hD
    _ < _:=by linarith [(lt_div_iff₀ dp).mp small]
  have h2:(z:ℝ)<2:=by
    by_contra! h
    have e:=mul_le_mul_of_nonneg_left h hb.le
    nlinarith only [e,h1]
  have hz2:z<2:=by exact_mod_cast h2
  refine ⟨by omega,?_⟩
  intro early
  have hh:syl i*2≤den (k-1):=by exact_mod_cast (show (syl i:ℝ)*2≤den (k-1) by linarith [syl_earlier hk early])
  have h3:b k*(z:ℝ)<b k:=calc
    _ ≤ _:=hslack
    _ ≤ (syl i:ℝ)*(pref term k-pref b k):=mul_le_mul_of_nonneg_left diff sp.le
    _ < (syl i:ℝ)*(2*b k/((den (k-1):ℝ)+1)):=mul_lt_mul_of_pos_left small sp
    _ ≤ _:=by
      rw [←mul_div_assoc]
      apply (div_le_iff₀ dp).2
      have h4:2*(syl i:ℝ)≤(den (k-1):ℝ)+1:=by linarith [syl_earlier hk early]
      nlinarith [mul_le_mul_of_nonneg_right h4 hb.le]
  have h4:(z:ℝ)<1:=by
    by_contra! h
    have e:=mul_le_mul_of_nonneg_left h hb.le
    nlinarith only [e,h3]
  have h5:z<1:=by exact_mod_cast h4
  omega

theorem single_tail_shape {k:ℕ}(hk:3≤k)(b:ℕ→ℝ)(hb:∀i≤k,0<b i)
    (base:∀i<k,b i≤term i)(ht:pref b (k+1)=1)
    (Dsmall:pref term k-pref b k<1/((den k:ℝ)*((den (k-1):ℝ)-2)))
    (z:ℕ→ℕ)(heq:∀i<k,b k*(z i:ℝ)=(syl i:ℝ)*(term i-b i)):
    (∀i<k-1,b i=term i) ∧
    ((b (k-1)=term (k-1) ∧ b k=1/(den k:ℝ)) ∨
     (b (k-1)=((den (k-1):ℝ)-1)/(den (k-1):ℝ)^2 ∧ b k=1/(den (k-1):ℝ)^2)):=by
  let L:ℝ:=den (k-1)
  let H:ℝ:=den k
  let D:=pref term k-pref b k
  let t:ℝ:=1/H
  have hp:0<b k:=hb _ le_rfl
  have hL:6≤L:=by dsimp [L];exact_mod_cast den_mono (show 2≤k-1 by omega)
  have hH:H=L*(L+1):=by
    obtain ⟨m,rfl⟩ : ∃m,k=m+1:=⟨k-1,by omega⟩
    simp [H,L,den]
  have Hpos:0<H:=by rw [hH];positivity
  have htpos:0<t:=by dsimp [t];positivity
  have hD:0≤D:=sub_nonneg.mpr (sum_le_sum (fun i hi=>base i (mem_range.mp hi)))
  have htail:b k=t+D:=by
    dsimp [t,D,H];rw [term_pref,pref_succ] at *
    linarith
  have hsmall:D*(L-2)<t:=by
    apply (lt_div_iff₀ Hpos).2
    have h:1/(H*(L-2))>D:=Dsmall
    have g:0<L-2:=by linarith
    have :=(lt_div_iff₀ (mul_pos Hpos g)).mp h
    nlinarith only [this]
  have h2:D<2*b k/(L+1):=by
    apply (lt_div_iff₀ (show 0<L+1 by linarith)).2
    have E:0≤D*(L-3):=mul_nonneg hD (by linarith)
    nlinarith only [hsmall,htail,hD,E]
  have hq (i:ℕ)(hi:i<k):z i≤1 ∧ (i<k-1→z i=0):=
    two_tail_large_integer hk hi b hp base h2 (heq i hi).le
  have early (i:ℕ)(hi:i<k-1):b i=term i:=by
    have I:i<k:=by omega
    have hz: z i=0:=(hq i I).2 hi
    have E:=heq i I
    rw [hz,Nat.cast_zero,mul_zero] at E
    have sp:0<(syl i:ℝ):=by exact_mod_cast syl_pos i
    exact (sub_eq_zero.mp ((mul_eq_zero.mp E.symm).resolve_left sp.ne')).symm
  refine ⟨early,?_⟩
  have K:k-1<k:=by omega
  have E:=heq (k-1) K
  have last:=hq (k-1) K
  have hDlast:D=term (k-1)-b (k-1):=by
    dsimp [D]
    have ee:k-1+1=k:=by omega
    conv_lhs => rw [←ee,pref_succ,pref_succ]
    have hpre:pref b (k-1)=pref term (k-1):=sum_congr rfl (fun i hi=>early i (mem_range.mp hi))
    rw [hpre]
    ring
  by_cases hz:z (k-1)=0
  · rw [hz,Nat.cast_zero,mul_zero,show (syl (k-1):ℝ)=L+1 by simp [syl,L]] at E
    have hL1:0<L+1:=by linarith
    have hh:term (k-1)=b (k-1):=sub_eq_zero.mp ((mul_eq_zero.mp E.symm).resolve_left hL1.ne')
    left;refine ⟨hh.symm,?_⟩
    linarith [hDlast,htail]
  · have hz1:z (k-1)=1:=by omega
    rw [hz1,Nat.cast_one,mul_one,show (syl (k-1):ℝ)=L+1 by simp [syl,L],←hDlast] at E
    have bt:b k=1/L^2:=by
      apply (eq_div_iff (show L^2≠0 by positivity)).2
      dsimp [t] at htail
      have ht':H*(b k-D)=1:=by
        have Hn:H≠0:=Hpos.ne'
        field_simp [Hn] at htail
        nlinarith only [htail]
      rw [hH] at ht'
      nlinarith only [ht',congrArg (fun y:ℝ=>L*y) E]
    right
    refine ⟨?_,bt⟩
    have hlast:term (k-1)=1/(L+1):=rfl
    rw [hlast] at hDlast
    rw [bt] at E
    have eq : (1/L^2)/(L+1)=D:=by
      apply (div_eq_iff (show L+1≠0 by positivity)).2
      linarith only [E]
    rw [←eq] at hDlast
    apply (eq_div_iff (show L^2≠0 by positivity)).2
    have hh : 1/(L+1) - (1/L^2)/(L+1)=(L-1)/L^2:=by field_simp;ring
    have : b (k-1)=(L-1)/L^2:=by linarith only [hDlast,hh]
    change b (k-1)*L^2=L-1
    rw [this]
    field_simp

#print axioms two_tail_large_integer
#print axioms single_tail_shape
end DouaiSharp
