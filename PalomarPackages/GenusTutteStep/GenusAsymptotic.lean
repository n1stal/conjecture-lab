module
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
@[expose] public section
namespace GenusTutteStep

def reconGenus (m:ℕ) : ℕ := m+4+Nat.log2 m.factorial

theorem reconGenus_pos (m:ℕ):0<reconGenus m := by unfold reconGenus; omega

theorem reconGenus_factorial (m:ℕ) : m.factorial<2^(reconGenus m-(m+3)) := by
  have he:reconGenus m-(m+3)=Nat.log2 m.factorial+1:=by unfold reconGenus; omega
  rw [he]
  exact Nat.lt_log2_self

theorem factorial_log2_upper (m:ℕ):Nat.log2 m.factorial≤2*m*(Nat.sqrt m+1) := by
  let s:=Nat.sqrt m+1
  have hm:m≤s^2 := (Nat.lt_succ_sqrt' m).le
  have hs:s≤2^s := Nat.lt_two_pow_self.le
  have hp:m≤2^(2*s):=calc
    m≤s^2:=hm
    _≤(2^s)^2:=Nat.pow_le_pow_left hs _
    _=2^(2*s):=by rw [←pow_mul]; congr 1; omega
  have hfac:m.factorial≤2^(2*m*s):=calc
    m.factorial≤m^m:=Nat.factorial_le_pow m
    _≤(2^(2*s))^m:=Nat.pow_le_pow_left hp _
    _=2^(2*m*s):=by rw [←pow_mul]; congr 1; ring
  have hh:2^(Nat.log2 m.factorial)≤2^(2*m*s):=(Nat.log2_self_le (Nat.factorial_ne_zero m)).trans hfac
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp hh

theorem reconGenus_quartic (m b:ℕ)(hb:1≤b)(hmb:m^2≤16*b):
    (reconGenus m)^4≤2000000000*b^3:=by
  let s:=Nat.sqrt m+1
  have hs:1≤s:=by dsimp [s]; omega
  have hs2:s^2≤2*(m+1):=by
    have h:=Nat.sqrt_le' m
    have h' : 2*(Nat.sqrt m)≤(Nat.sqrt m)^2+1 := by
      have : (Nat.sqrt m:ℤ)≥0:=by positivity
      have sq:=sq_nonneg ((Nat.sqrt m:ℤ)-1)
      exact_mod_cast (show 2*(Nat.sqrt m:ℤ)≤(Nat.sqrt m:ℤ)^2+1 by nlinarith)
    dsimp [s]
    nlinarith only [h,h']
  have hmp:(m+1)^2≤34*b := by
    have hm : 2*m≤m^2+1:=by
      have sq:=sq_nonneg ((m:ℤ)-1)
      exact_mod_cast (show 2*(m:ℤ)≤(m:ℤ)^2+1 by nlinarith)
    nlinarith only [hm,hmb,hb]
  have hg:reconGenus m≤6*(m+1)*s:=by
    have h:=factorial_log2_upper m
    change Nat.log2 m.factorial≤2*m*s at h
    have hs' := Nat.mul_le_mul_left (4*(m+1)) hs
    unfold reconGenus
    nlinarith only [h,hs',Nat.zero_le s]
  calc
    (reconGenus m)^4≤(6*(m+1)*s)^4:=Nat.pow_le_pow_left hg _
    _=6^4*(m+1)^4*(s^2)^2:=by ring
    _≤6^4*(m+1)^4*(2*(m+1))^2:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs2 _)
    _= (6^4*4)*((m+1)^2)^3:=by ring
    _≤ (6^4*4)*(34*b)^3:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hmp _)
    _= (6^4*4*34^3)*b^3:=by ring
    _≤2000000000*b^3:=Nat.mul_le_mul_right _ (by decide)

theorem reconGenus_times_le (m b q:ℕ)(hq:1≤q)(hb:2000000000*q^4≤b)(hmb:m^2≤16*b):
    reconGenus m*q≤b:=by
  have hb1:1≤b:=by
    have hp:1≤q^4:=Nat.one_le_pow _ _ (by omega)
    have hh:=Nat.mul_le_mul_left 2000000000 hp
    omega
  apply (Nat.pow_le_pow_iff_left (by decide : 4≠0)).mp
  calc
    (reconGenus m*q)^4=(reconGenus m)^4*q^4:=by ring
    _≤(2000000000*b^3)*q^4:=Nat.mul_le_mul_right _ (reconGenus_quartic m b hb1 hmb)
    _=(2000000000*q^4)*b^3:=by ring
    _≤b*b^3:=Nat.mul_le_mul_right _ hb
    _=b^4:=by ring

theorem reconGenus_uniform_little_o : ∀ ε:ℝ,0<ε→∃ B:ℕ,∀ b m:ℕ,
    B≤b→m^2≤16*b→(reconGenus m:ℝ)≤ε*b := by
  intro ε hε
  obtain ⟨q,hq⟩:=exists_nat_gt (1/ε)
  have hqpos:0<(q:ℝ):=lt_trans (by positivity) hq
  have hq1:1≤q:=by exact_mod_cast hqpos
  refine ⟨2000000000*q^4,?_⟩
  intro b m hb hmb
  have hn:=reconGenus_times_le m b q hq1 hb hmb
  have hn' : (reconGenus m:ℝ)*q≤b:=by exact_mod_cast hn
  have hεq : 1≤(q:ℝ)*ε:=((div_lt_iff₀ hε).mp hq).le
  have hmul:=mul_le_mul_of_nonneg_left hεq (show (0:ℝ)≤b by positivity)
  apply (le_of_mul_le_mul_right ?_ hqpos)
  nlinarith only [hn',hmul]

#print axioms reconGenus_factorial
#print axioms reconGenus_uniform_little_o
end GenusTutteStep
