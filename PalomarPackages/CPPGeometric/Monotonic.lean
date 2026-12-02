module
public import Count
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Tactic.FieldSimp
@[expose] public section
open Finset
namespace CPPGeometric

theorem choose_le_cube (d m:ℕ) (hd:0<d) (hm:0<m) :
    (m+d-1).choose d ≤ (m+1)^d := by
  classical
  have hc : Nat.card (Cube d m)=(m+1)^d := by rw [Nat.card_eq_fintype_card,Fintype.card_fun]; simp
  have hsum:=Nat.card_congr (cubeSplit d m)
  rw [Nat.card_sum,hc] at hsum
  have hb:=Nat.card_congr (badBound d m hd hm)
  rw [bound_card,Fintype.card_fin,show m-1+d=m+d-1 by omega] at hb
  omega

theorem normalized_formula (d t:ℕ) (hd:0<d) (ht:2≤t) :
    normalized d t=1-((t+d-2).choose d:ℚ)/(t:ℚ)^d := by
  have htpos : (0:ℚ)<t := by exact_mod_cast (show 0<t by omega)
  have h := choose_le_cube d (t-1) hd (by omega)
  rw [show t-1+1=t by omega,show t-1+d-1=t+d-2 by omega] at h
  unfold normalized
  rw [ehr_formula d (t-1) hd (by omega),show t-1+1=t by omega,
    show t-1+d-1=t+d-2 by omega,Nat.cast_sub h,Nat.cast_pow,sub_div,div_self (ne_of_gt (pow_pos htpos _))]

theorem power_strict (d:ℕ) (hd:4≤d) (t:ℚ) (ht:2≤t) :
    (t+1)^d*(t-1)>t^d*(t+(d:ℚ)-1) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hd
  induction k with
  | zero =>
    norm_num
    have h0 : 0≤t-2 := sub_nonneg.mpr ht
    have h1 : 0≤(t-2)^3 := pow_nonneg h0 _
    have h2 : (t+1)^4*(t-1)-t^4*(t+4-1)
        =2*(t-2)^3+10*(t-2)^2+13*(t-2)+1 := by ring
    nlinarith [sq_nonneg (t-2)]
  | succ k ih =>
    rw [Nat.add_succ,pow_succ,pow_succ,Nat.cast_succ]
    have ht' : 0<t := by linarith
    have hpos : 0<t^ (4+k) := pow_pos ht' _
    have hprod := mul_lt_mul_of_pos_right (ih (by omega)) (show 0<t+1 by linarith)
    have hcross : t*(t+((4+k:ℕ):ℚ)+1-1) < (t+1)*(t+((4+k:ℕ):ℚ)-1) := by
      have hk : (4:ℚ)≤(4+k:ℕ) := by exact_mod_cast (show 4≤4+k by omega)
      nlinarith
    have hh := mul_lt_mul_of_pos_left hcross hpos
    nlinarith

theorem choose_step (d t:ℕ) (ht:2≤t) (hd:0<d) :
    ((t+d-2).choose d:ℚ)*(t+d-1)=((t+d-1).choose d:ℚ)*(t-1) := by
  have h := Nat.choose_mul_succ_eq (t+d-2) d
  rw [show t+d-2+1=t+d-1 by omega,show t+d-1-d=t-1 by omega] at h
  have h' : ((t+d-2).choose d:ℚ)*((t+d-1:ℕ):ℚ)=
        ((t+d-1).choose d:ℚ)*((t-1:ℕ):ℚ) := by exact_mod_cast h
  rw [Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one,Nat.cast_sub (by omega),Nat.cast_one] at h'
  exact h'

theorem normalized_strict (d t:ℕ) (hd:4≤d) (ht:2≤t) :
    normalized d t < normalized d (t+1) := by
  have ht' : (0:ℚ)<t := by exact_mod_cast (show 0<t by omega)
  have htm : (0:ℚ)<(t:ℚ)-1 := by
    have hh : (2:ℚ)≤t := by exact_mod_cast ht
    linarith
  have htd : (2:ℚ)≤t := by exact_mod_cast ht
  have htp : 0<(t:ℚ)+1 := by positivity
  have hp := power_strict d hd (t:ℚ) htd
  have hchoose : 0<((t+d-2).choose d:ℚ) := by
    exact_mod_cast Nat.choose_pos (show d≤t+d-2 by omega)
  have hstep:=choose_step d t ht (by omega)
  rw [normalized_formula d t (by omega) ht,normalized_formula d (t+1) (by omega) (by omega)]
  rw [show t+1+d-2=t+d-1 by omega, Nat.cast_succ]
  apply sub_lt_sub_left
  apply (div_lt_div_iff₀ (pow_pos htp _) (pow_pos ht' _)).2
  apply (lt_of_mul_lt_mul_left ?_ htm.le)
  calc
    ((t:ℚ)-1)*(((t+d-1).choose d:ℚ)*(t:ℚ)^d) =
        ((t+d-2).choose d:ℚ)*((t:ℚ)+d-1)*(t:ℚ)^d := by
      calc
        _ = ((t+d-1).choose d:ℚ)*((t:ℚ)-1)*(t:ℚ)^d := by ring
        _ = _ := by rw [←hstep]
    _ < ((t+d-2).choose d:ℚ)*(((t:ℚ)+1)^d*((t:ℚ)-1)) := by
      have hh := mul_lt_mul_of_pos_left hp hchoose
      simpa [mul_comm,mul_left_comm,mul_assoc] using hh
    _ = _ := by ring

end CPPGeometric
