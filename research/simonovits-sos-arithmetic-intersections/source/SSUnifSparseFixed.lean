module
public import SSExtStrong

@[expose] public section

namespace SimonovitsSos
open Finset Erdos272Prior
open scoped Classical

theorem fixed_direction_strong_scaled {k n m B L K w : ℕ} {F : Finset (Finset ℕ)}
    (hF : AdmissibleK k n F) (hw : 1≤w) (hK : 1≤K) (hm : m≤n)
    (hmL : m≤L*w) (hdef : deficit n F≤B*n*w)
    (hn : (4*K*K*(4*(L+2)+B)+K+2)*w≤n) :
    K∈strongSteps n m F := by
  let q:=w
  let V:=4*K*K*(4*(L+2)+B)
  have hq : 1≤q := by dsimp [q];omega
  change (V+K+2)*q≤n at hn
  have hsum := Nat.le_trans (Nat.le_mul_of_pos_right (V+K+2) (by omega : 0<q)) hn
  have hKn : K≤n := by omega
  have hnpos : 0<n := by omega
  by_contra hno
  have hcard := nonstrong_upper hF hK hKn hm hno
  have hm' : m/K+2≤(L+2)*q := by
    calc
      m/K+2 ≤ m+2 := Nat.add_le_add_right (Nat.div_le_self _ _) _
      _ ≤ L*q+2*q := Nat.add_le_add hmL (Nat.mul_le_mul_left 2 hq)
      _ = _ := by ring
  have hn' : n/K+1≤2*n := by have:=Nat.div_le_self n K;omega
  have ha : (apDir F K).card≤4*(L+2)*n*q := by
    calc
      _ ≤ 2*(m/K+2)*(n/K+1) := hcard
      _ ≤ (2*((L+2)*q))*(2*n) := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hm') hn'
      _ = _ := by ring
  have hU : upperCell n K≤(4*(L+2)+B)*n*q := by
    have hh:=(deficit_term (F:=F) hK hKn).trans hdef
    change upperCell n K-(apDir F K).card≤B*n*q at hh
    have hU' : upperCell n K≤(apDir F K).card+B*n*q := by omega
    calc
      _ ≤ (apDir F K).card+B*n*q := hU'
      _ ≤ 4*(L+2)*n*q+B*n*q := Nat.add_le_add_right ha _
      _ = _ := by ring
  have hlower := upperCell_lower (n:=n) hK
  have hmul : n*n≤V*n*q := by
    calc
      _ ≤ 4*K*K*upperCell n K := hlower
      _ ≤ (4*K*K)*((4*(L+2)+B)*n*q) := Nat.mul_le_mul_left _ hU
      _ = V*n*q := by dsimp [V];ring
  have hlt : V*q<n := by
    have hh : V*q+q≤(V+K+2)*q := by
      calc
        V*q+q = (V+1)*q := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
    omega
  have hcontr := Nat.mul_lt_mul_of_pos_right hlt hnpos
  have hb0 : n*n≤(V*q)*n := hmul.trans_eq (by ring)
  omega


end SimonovitsSos
