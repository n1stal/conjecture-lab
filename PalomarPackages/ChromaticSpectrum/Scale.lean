module
public import SpectrumInject
@[expose] public section
namespace ChromaticSpectrum

theorem le_pow2 (s : ℕ) : s≤2^s := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [pow_succ]
    have hp : 0<(2:ℕ)^s := by positivity
    omega

theorem pow_two_large (s : ℕ) (hs : 8≤s) : 24*s≤2^s := by
  induction s with
  | zero => omega
  | succ s ih =>
    by_cases h : s=7
    · subst s
      decide
    · have hi := ih (by omega)
      rw [pow_succ]
      omega

theorem scale_pool (s d : ℕ) (hd : 1≤d) (hs : 8≤s) (hd' : d+5≤s) :
    (4^s)^2*2^s ≤ (goodPrimes (4^s) d).card := by
  let r := 4^s
  have hrs : r=2^(2*s) := by
    dsimp [r]
    rw [show (4:ℕ)=2^2 by rfl,←pow_mul]
  have hs2 : d+5≤2^s := (show d+5≤s from hd').trans (le_pow2 s)
  have hr : d+2≤r := by
    have h : 2^s≤r := by rw [hrs]; exact Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hpow := pow_two_large s hs
  have hneed : 12*s*(2^s+d+5)≤r := by
    calc
      _≤12*s*(2*2^s) := Nat.mul_le_mul_left _ (by omega)
      _=(24*s)*2^s := by ring
      _≤2^s*2^s := Nat.mul_le_mul_right _ hpow
      _=r := by rw [hrs,←pow_add]; congr 1; omega
  let n := 2^(6*s-1)
  have hcube : r^3=2^(6*s) := by rw [hrs,←pow_mul]; congr 1; omega
  have h2n : 2*n=r^3 := by
    rw [hcube,show 6*s=6*s-1+1 by omega,pow_succ]
    dsimp [n]
    ring
  have hnp : 0<n := by dsimp [n]; positivity
  have hp := prime_count_power n hnp
  rw [h2n] at hp
  have hp' : 2^n≤2^(6*s*(primesLE (r^3)).card) := hp.trans_eq (by rw [pow_mul,←hcube])
  have hP : n≤6*s*(primesLE (r^3)).card := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp hp'
  have hm := Nat.mul_le_mul_left (r^2) hneed
  have hm' : 2*(6*s*(r^2*(2^s+d+5)))≤2*n := by
    rw [h2n]
    convert hm using 1 <;> ring
  have hN : 6*s*(r^2*(2^s+d+5))≤n := by omega
  have hPC : r^2*(2^s+d+5)≤(primesLE (r^3)).card :=
    Nat.le_of_mul_le_mul_left (hN.trans hP) (by omega)
  have hgood := good_prime_card r d hr hd
  have hfinal : r^2*2^s≤(goodPrimes r d).card := by nlinarith only [hPC,hgood]
  exact hfinal

theorem scale_spectrum (s d w : ℕ) (hd : 1≤d) (hs : 8≤s) (hd' : d+5≤s) :
    (2^s)^((4^s)^2)≤spectrumCard (3*(4^s)^2+w) d := by
  apply spectrum_from_prime_pool (4^s) d (2^s) w ?_ hd (scale_pool s d hd hs hd')
  have h : s≤4^s := (le_pow2 s).trans (Nat.pow_le_pow_left (by decide : 2≤4) s)
  omega

end ChromaticSpectrum
