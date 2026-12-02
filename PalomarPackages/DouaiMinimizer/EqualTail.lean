module
public import TailStructure
@[expose] public section
namespace DouaiSharp
open Finset

theorem equal_tail_deficit_or_pure {k:ℕ}(b:ℕ→ℝ)(qa qb:ℕ→ℕ)
    (hb:0<b k)(base:∀i<k,b i≤term i)(heq:b k=b (k+1))
    (hcorner:∀i<k,b k*(qa i:ℝ)+b (k+1)*(qb i:ℝ)=(syl i:ℝ)*(term i-b i)):
    b k/((den (k-1):ℝ)+1)≤pref term k-pref b k ∨
      ((∀i<k,b i=term i)∧(∀i<k,qa i=0∧qb i=0)):=by
  by_cases zero:∀i<k,qa i=0∧qb i=0
  · right
    refine ⟨?_,zero⟩
    intro i hi
    have H:=hcorner i hi
    rw [(zero i hi).1,(zero i hi).2,Nat.cast_zero,mul_zero,mul_zero,add_zero] at H
    have p:0<(syl i:ℝ):=by exact_mod_cast syl_pos i
    exact (sub_eq_zero.mp ((mul_eq_zero.mp H.symm).resolve_left p.ne')).symm
  push Not at zero
  obtain ⟨i,hi,hn⟩:=zero
  left
  have H:=hcorner i hi
  rw [←heq,←mul_add] at H
  have nz:1≤qa i+qb i:=by
    by_contra! h
    have e1:qa i=0:=by omega
    have e2:qb i=0:=by omega
    exact hn e1 e2
  have e:(1:ℝ)≤(qa i:ℝ)+(qb i:ℝ):=by exact_mod_cast nz
  have q:b k≤(syl i:ℝ)*(term i-b i):=by
    rw [←H]
    nlinarith only [mul_le_mul_of_nonneg_left e hb.le]
  have D:0≤pref term k-pref b k:=sub_nonneg.mpr (sum_le_sum (fun i hi=>base i (mem_range.mp hi)))
  have p:0<(syl i:ℝ):=by exact_mod_cast syl_pos i
  apply (div_le_iff₀ (show 0<(den (k-1):ℝ)+1 by positivity)).2
  calc
    _≤_:=q
    _≤(syl i:ℝ)*(pref term k-pref b k):=mul_le_mul_of_nonneg_left (head_delta_le hi b base) p.le
    _≤_:=by rw [mul_comm (pref term k-pref b k)];exact mul_le_mul_of_nonneg_right (syl_bound hi) D

theorem pure_equal_tails_score {k n:ℕ}(_hk:1≤k)(b:ℕ→ℝ)(u:ℕ→Fin n→ℤ)
    (hb:∀i≤k+1,0<b i)(ht:pref b (k+2)=1)
    (pure:∀i<k,b i=term i)(heq:b k=b (k+1)) (parity:residue u k=residue u (k+1)):
    penalty (range (k+2)) (residue u) b-cut k≤1/(den k:ℝ)^2:=by
  have hpre:pref b k=pref term k:=sum_congr rfl (fun i hi=>pure i (mem_range.mp hi))
  have htail:b k=1/(2*(den k:ℝ)):=by
    rw [pref_succ,pref_succ,hpre,term_pref,←heq] at ht
    have e:1/(2*(den k:ℝ))=(1/(den k:ℝ))/2:=by ring
    rw [e]
    linarith
  have hsum:(∑i∈range (k+2),(b i)^2)=∑i∈range k,(term i)^2+(b k)^2+(b (k+1))^2:=by
    rw [sum_range_succ,sum_range_succ]
    congr 2
    apply sum_congr rfl
    intro i hi;rw [pure i (mem_range.mp hi)]
  have P:=penalty_pair (A:=range (k+2)) (residue u) b
    (fun i hi=>(hb _ (by have:=mem_range.mp hi;omega)).le)
    (mem_range.mpr (by omega):k∈range (k+2)) (mem_range.mpr (by omega):k+1∈range (k+2))
    (by omega) parity
  rw [hsum,←heq] at P
  unfold cut pref
  nlinarith only [P]

#print axioms equal_tail_deficit_or_pure
#print axioms pure_equal_tails_score
end DouaiSharp
