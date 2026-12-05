/- Independent scalar arithmetic for the exact eventual nonstar bound. -/
module
public import SecondMaxIntervalGeometry

@[expose] public section
namespace Erdos272Eventual
open Finset Erdos272Prior

private lemma fourth_gap_dvd_left (w m : ℕ) : w.gcd m∣m-4*w := by
  exact Nat.dvd_sub (Nat.gcd_dvd_right w m) ((Nat.gcd_dvd_left w m).mul_left 4)

private lemma fourth_gap_dvd_right (w m : ℕ) : w.gcd m∣4*w-m := by
  exact Nat.dvd_sub ((Nat.gcd_dvd_left w m).mul_left 4) (Nat.gcd_dvd_right w m)

private lemma coprime_gap_one {w m : ℕ} (h : w.gcd m∣1) : w.Coprime m :=
  Nat.dvd_one.mp h

private lemma coprime_gap_eight {w m : ℕ} (ho : w%2=1) (h : w.gcd m∣8) : w.Coprime m := by
  have hodd : Odd w := ⟨w/2,by omega⟩
  have h2 : w.Coprime 2 := Nat.coprime_two_right.mpr hodd
  have h8 : w.Coprime 8 := by
    simpa using (Nat.coprime_pow_right_iff (by decide:0<(3:ℕ)) w 2).mpr h2
  have hd : w.gcd m∣w.gcd 8 := Nat.dvd_gcd (Nat.gcd_dvd_left w m) h
  change w.gcd 8=1 at h8
  rw [h8] at hd
  exact Nat.dvd_one.mp hd

/-- Every sufficiently large integer has a coprime integer within two of
one quarter. This is exact and requires no estimate on prime gaps. -/
theorem exists_coprime_quarter (m : ℕ) (hm : 16≤m) :
    ∃w:ℕ,0<w ∧ w.Coprime m ∧ m≤4*w+8 ∧ 4*w≤m+8 := by
  let h:=m/4
  have hmod : m%4<4 := Nat.mod_lt _ (by decide)
  have hrep : m=4*h+m%4 := by dsimp [h];omega
  have hh : 0<h := by dsimp [h];omega
  by_cases h1:m%4=1
  · refine ⟨h,hh,?_,by omega,by omega⟩
    have hd:=fourth_gap_dvd_left h m
    rw [show m-4*h=1 by omega] at hd
    exact coprime_gap_one hd
  by_cases h3:m%4=3
  · refine ⟨h+1,by omega,?_,by omega,by omega⟩
    have hd:=fourth_gap_dvd_right (h+1) m
    rw [show 4*(h+1)-m=1 by omega] at hd
    exact coprime_gap_one hd
  by_cases h2:m%4=2
  · by_cases ho:h%2=1
    · refine ⟨h,hh,?_,by omega,by omega⟩
      have hd:=fourth_gap_dvd_left h m
      rw [show m-4*h=2 by omega] at hd
      exact coprime_gap_eight ho (hd.trans (by decide:2∣8))
    · refine ⟨h+1,by omega,?_,by omega,by omega⟩
      have hd:=fourth_gap_dvd_right (h+1) m
      rw [show 4*(h+1)-m=2 by omega] at hd
      exact coprime_gap_eight (by omega) (hd.trans (by decide:2∣8))
  · have h0:m%4=0:=by omega
    by_cases ho:(h+1)%2=1
    · refine ⟨h+1,by omega,?_,by omega,by omega⟩
      have hd:=fourth_gap_dvd_right (h+1) m
      rw [show 4*(h+1)-m=4 by omega] at hd
      exact coprime_gap_eight ho (hd.trans (by decide:4∣8))
    · refine ⟨h+2,by omega,?_,by omega,by omega⟩
      have hd:=fourth_gap_dvd_right (h+2) m
      rw [show 4*(h+2)-m=8 by omega] at hd
      exact coprime_gap_eight (by omega) hd

/-- Relative-coordinate quarter witness lying inside the actual common core
and before the midpoint of its right endpoint. -/
theorem quarter_grid_point {n c a b d z s : ℕ}
    (hc:1≤c)(hca:c<a)(hab:a≤b)(hbz:b<z)(hzn:z≤n)
    (hs:s=(c-1)+(a-c-1)+(n-b))(hd:0<d)(hds:d≤s)
    (hlarge:200*max 1 s≤n)(hdiv:d∣z-c) :
    ∃w m:ℕ,0<w ∧ w.Coprime m ∧ z-c=m*d ∧ a≤c+w*d ∧ 2*(w*d)≤b-c := by
  obtain ⟨m,hm⟩:=hdiv
  rw [Nat.mul_comm d m] at hm
  have hspos:0<s:=by omega
  have hlarge':200*s≤n:=by
    have hh:=Nat.mul_le_mul_left 200 (le_max_right 1 s)
    omega
  have hm16:16≤m:=by
    by_contra hno
    have hle: m≤15:=by omega
    have hmul: m*d≤15*s:=Nat.mul_le_mul hle hds
    omega
  obtain ⟨w,hw,hcop,hlo,hhi⟩:=exists_coprime_quarter m hm16
  have hL:=Nat.mul_le_mul_right d hlo
  have hR:=Nat.mul_le_mul_right d hhi
  rw [Nat.add_mul,Nat.mul_assoc] at hL
  rw [Nat.add_mul,Nat.mul_assoc] at hR
  exact ⟨w,m,hw,hcop,hm,by omega,by omega⟩

end Erdos272Eventual
