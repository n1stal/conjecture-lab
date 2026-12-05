module
public import SSPhaseTwoCount

@[expose] public section
namespace SimonovitsSos
open Finset
open scoped Classical

lemma phase_balance_squares (h : ℕ) :
    h^2 ≤ 4*((h+2)/2*((h+3)/2)) ∧ 4*((h+2)/2*((h+3)/2)) ≤ (h+2)^2 := by
  let a:=(h+2)/2
  let b:=(h+3)/2
  have ha : h≤2*a := by dsimp [a];omega
  have hb : h≤2*b := by dsimp [b];omega
  have hu : a+b=h+2 := by dsimp [a,b];omega
  have hl:=Nat.mul_le_mul ha hb
  have ham : 4*(a*b)≤(a+b)^2 := by
    zify
    nlinarith only [sq_nonneg ((a:ℤ)-(b:ℤ))]
  change h^2≤4*(a*b) ∧ 4*(a*b)≤(h+2)^2
  exact ⟨by nlinarith only [hl],by simpa only [hu] using ham⟩

lemma phase_outside_small_numeric {n X s h f : ℕ} (hn:100000≤n)
    (hX:X+1=n) (hs:s+h=X) (hcut:100*s≤17*X)
    (hlo:4*h^2+(X-3*s)^2≤16*f+8*s^2+100*n) :
    (h+2)/2*((h+3)/2)<f := by
  by_contra ht
  have hf : f≤(h+2)/2*((h+3)/2) := by omega
  have hI := (phase_balance_squares h).2
  have hy : 49*X≤100*(X-3*s) := by omega
  have hyy:=Nat.pow_le_pow_left hy 2
  have hss:=Nat.pow_le_pow_left hcut 2
  have hh:n≤2*X := by omega
  have hh2:=Nat.pow_le_pow_left hh 2
  have hbig:=Nat.mul_le_mul_right n hn
  have hhn : h≤n := by omega
  nlinarith only [hf,hI,hlo,hyy,hss,hh2,hbig,hhn,hn]

lemma phase_outside_two_only {n X s h f:ℕ} (hn:100000≤n)
    (hX:X+1=n) (hs:s+h=X) (hspan:2*s≤X)
    (hbal:h^2≤4*f) (hhi:8*f≤(X-2*s)^2+512*n) : False := by
  have ht:X-2*s≤h := by omega
  have ht2:=Nat.pow_le_pow_left ht 2
  have hsmall : h^2≤512*n := by omega
  have ht3:n≤3*h := by omega
  have ht4:=Nat.pow_le_pow_left ht3 2
  have hbig:=Nat.mul_le_mul_right n hn
  nlinarith only [hsmall,ht4,hbig,hn]

lemma phase_outside_large_numeric {n X s h f:ℕ} (hn:100000≤n)
    (hX:X+1=n) (hs:s+h=X) (hcut:18*X≤100*s) (hspan:2*s≤X)
    (hbal:h^2≤4*f) (hhi:16*f+3*(X-3*s)^2≤8*(X-2*s)^2+100*n) : False := by
  let y:=X-3*s
  let t:=X-2*s
  have ht:t+2*s=X := by dsimp [t];omega
  change 16*f+3*y^2≤8*t^2+100*n at hhi
  have hbig:=Nat.mul_le_mul_right n hn
  by_cases h3:3*s≤X
  · have hy:y+3*s=X := by dsimp [y];omega
    have hc : 100*s≤582*X := by omega
    have hprod:=Int.mul_nonneg (show 0≤100*(s:ℤ)-18*(X:ℤ) by omega)
      (show 0≤582*(X:ℤ)-100*(s:ℤ) by omega)
    have hnx:n≤2*X := by omega
    have hsq:=Nat.pow_le_pow_left hnx 2
    zify at hhi hbal ht hy hs hsq hbig hn ⊢
    have hid : 4*(h:ℤ)^2+3*(y:ℤ)^2-8*(t:ℤ)^2 =
        -(X:ℤ)^2+6*X*s-s^2 := by
      linear_combination 4*((h:ℤ)+X-s)*hs + 3*((y:ℤ)+X-3*s)*hy - 8*((t:ℤ)+X-2*s)*ht
    nlinarith only [hhi,hbal,hprod,hid,hsq,hbig,hn]
  · have htt:2*t≤h := by omega
    have hs2:=Nat.pow_le_pow_left htt 2
    have hsmall : h^2≤100*n := by
      nlinarith only [hhi,hbal,hs2,Nat.zero_le (y^2)]
    have hh:n≤3*h := by omega
    have hsq:=Nat.pow_le_pow_left hh 2
    nlinarith only [hsmall,hsq,hbig,hn]

end SimonovitsSos
