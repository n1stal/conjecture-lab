module
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
@[expose] public section
namespace OrderedPhylo

def c (n k : ℕ) : ℚ := n.choose k

def R (m k : ℕ) : ℚ := c m k * c (m+1) k / c (2*m+2) k

def T (m k : ℕ) : ℚ := c m k * c (m+2) k / c (2*m+3) k

def q (m : ℕ) : ℚ := (m+2)/(2*(2*m+1))
def r (m : ℕ) : ℚ := m/(2*(2*m+3))

lemma c_pos {n k : ℕ} (h : k≤n) : 0 < c n k := by
  unfold c; exact_mod_cast Nat.choose_pos h
lemma c_ne {n k : ℕ} (h : k≤n) : c n k ≠ 0 := ne_of_gt (c_pos h)
lemma c_zero {n k : ℕ} (h : n<k) : c n k=0 := by simp [c,Nat.choose_eq_zero_of_lt h]

lemma c_up (n k : ℕ) (h : k≤n) : c (n+1) k = ((n:ℚ)+1)/((n:ℚ)+1-k)*c n k := by
  have H : c n k * ((n:ℚ)+1) = c (n+1) k * ((n:ℚ)+1-k) := by
    unfold c
    have H := congrArg (fun a:ℕ => (a:ℚ)) (Nat.choose_mul_succ_eq n k)
    push_cast [Nat.cast_sub (by omega : k≤n+1)] at H
    exact H
  have hp : (0:ℚ)<(n:ℚ)+1-k := by
    have H : (k:ℚ)≤n := by exact_mod_cast h
    linarith
  field_simp [ne_of_gt hp]
  linarith only [H]

lemma c_up_inv (n k : ℕ) (h : k≤n+1) : c n k = ((n:ℚ)+1-k)/((n:ℚ)+1)*c (n+1) k := by
  have H : c n k * ((n:ℚ)+1) = c (n+1) k * ((n:ℚ)+1-k) := by
    have H := congrArg (fun a:ℕ => (a:ℚ)) (Nat.choose_mul_succ_eq n k)
    push_cast [Nat.cast_sub h] at H
    exact H
  field_simp
  linarith only [H]

lemma c_diag_inv (n k : ℕ) : c n k = ((k:ℚ)+1)/((n:ℚ)+1)*c (n+1) (k+1) := by
  have H : ((n:ℚ)+1) * c n k = c (n+1) (k+1) * ((k:ℚ)+1) := by
    unfold c; exact_mod_cast Nat.add_one_mul_choose_eq n k
  field_simp
  linarith only [H]

lemma c_step_inv (n k : ℕ) (h : k<n) : c n k = ((k:ℚ)+1)/((n:ℚ)-k)*c n (k+1) := by
  have H : c n (k+1)*((k:ℚ)+1)=c n k*((n:ℚ)-k) := by
    unfold c
    have H := congrArg (fun a:ℕ => (a:ℚ)) (Nat.choose_succ_right_eq n k)
    push_cast [Nat.cast_sub h.le] at H
    exact H
  have hp : (0:ℚ)<(n:ℚ)-k := by
    have H : (k:ℚ)<n := by exact_mod_cast h
    linarith
  field_simp [ne_of_gt hp]
  linarith only [H]

lemma R_zero_k (m : ℕ) : R m 0=1 := by simp [R,c]
lemma T_zero_k (m : ℕ) : T m 0=1 := by simp [T,c]
lemma R_zero (m k : ℕ) (h : m<k) : R m k=0 := by simp [R,c_zero h]
lemma T_zero (m k : ℕ) (h : m<k) : T m k=0 := by simp [T,c_zero h]
lemma q_nonneg (m : ℕ) : 0≤q m := by unfold q; positivity
lemma r_nonneg (m : ℕ) : 0≤r m := by unfold r; positivity

lemma T_rec (m k : ℕ) (hm : 0<m) :
    T m (k+1) = R m (k+1) + r m * T (m-1) k := by
  by_cases hk : k<m
  · have h1 := c_up (m+1) (k+1) (by omega)
    have h2 := c_up (2*m+2) (k+1) (by omega)
    have h3 := c_diag_inv (m-1) k
    have h4 := c_step_inv (m+1) k (by omega)
    have h5 := c_diag_inv (2*m+1) k
    have hm1 : m-1+1=m := by omega
    have hm2 : m-1+2=m+1 := by omega
    have hm3 : 2*(m-1)+3=2*m+1 := by omega
    have hp : (0:ℚ)<m := by exact_mod_cast hm
    have hkq : (k:ℚ)<m := by exact_mod_cast hk
    have hpk : (0:ℚ)<(m:ℚ)+1-k := by linarith
    have hpk' : (0:ℚ)<(m:ℚ)+1+1-((k:ℚ)+1) := by linarith
    have hpk'' : (0:ℚ)<2*(m:ℚ)+2+1-((k:ℚ)+1) := by linarith
    have hden := c_ne (n:=2*m+2) (k:=k+1) (by omega)
    unfold T R r
    rw [h1, h2, hm2, hm3, h3, hm1, h4, h5]
    -- Normalize Nat casts and the rational factors.
    push_cast [Nat.cast_sub (by omega : 1≤m)]
    field_simp [hden, ne_of_gt hp, ne_of_gt hpk, ne_of_gt hpk', ne_of_gt hpk'']
    ring
  · have H : m<k+1 := by omega
    rw [T_zero _ _ H,R_zero _ _ H,T_zero _ _ (by omega)]
    simp

lemma R_rec (m k : ℕ) : R (m+1) (k+1) = T m (k+1) + q (m+1)*R m k := by
  by_cases hk : k≤m
  · have h1 := c_up_inv m (k+1) (by omega)
    have h2 := c_up_inv (2*m+3) (k+1) (by omega)
    have h3 := c_diag_inv m k
    have h4 := c_diag_inv (m+1) k
    have h5 := c_diag_inv (2*m+2) k
    have hden := c_ne (n:=2*m+4) (k:=k+1) (by omega)
    have hkq : (k:ℚ)≤m := by exact_mod_cast hk
    have hpos : (0:ℚ)<2*(m:ℚ)+3+1-((k:ℚ)+1) := by linarith
    unfold R T q
    rw [show m+1+1=m+2 by omega, show 2*(m+1)+2=2*m+4 by omega]
    rw [h1,h3,h4,h5,h2]
    push_cast
    field_simp [hden, ne_of_gt hpos]
    ring_nf
    have hpos2 : (0:ℚ)<3+(m:ℚ)*2-k := by linarith
    field_simp [ne_of_gt hpos2]
    ring
  · rw [R_zero _ _ (by omega),T_zero _ _ (by omega),R_zero _ _ (by omega)]
    simp
end OrderedPhylo
