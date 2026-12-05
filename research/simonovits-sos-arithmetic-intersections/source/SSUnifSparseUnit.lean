module
public import SSExtUnit

@[expose] public section

namespace SimonovitsSos
open Finset Erdos272Prior
open scoped Classical

theorem unit_dense_frame_scaled {k n B w : ℕ} {F : Finset (Finset ℕ)}
    (hF : AdmissibleK k n F) (hk : 2≤k) (hw : 1≤w)
    (hdef : upperCell n 1 - (apDir F 1).card ≤ B*n*w)
    (hn : 1048576*(B+1)*w≤n) :
    ∃ c : ℕ, 1≤c ∧ c<n ∧ n≤3*c ∧ 3*c≤2*n ∧
      (unitMissing n c F).card ≤ B*n*w := by
  let a := (apDir F 1).card
  let q := w
  have hlarge : 1048576≤n := by
    exact (show 1048576≤1048576*(B+1)*w by
      calc 1048576 ≤ 1048576*(B+1) := Nat.le_mul_of_pos_right _ (by omega)
           _ ≤ 1048576*(B+1)*w := Nat.le_mul_of_pos_right _ hw).trans hn
  have hnpos : 0<n := by omega
  have hmajor := unitCell_major (n:=n)
  have hlost : upperCell n 1≤a+B*n*q := by
    change upperCell n 1-(apDir F 1).card≤B*n*q at hdef
    change upperCell n 1 ≤ (apDir F 1).card+B*n*q
    omega
  have hnb : 1048576*(B+1)*q≤n := hn
  have hsmall : 1048576*(B*n*q)≤n*n := by
    have ht:=Nat.mul_le_mul_right n hnb
    nlinarith
  have hap : 0<a := by
    by_contra hh
    have ha0 : a=0 := by omega
    rw [ha0,zero_add] at hlost
    nlinarith [Nat.zero_le (n*n)]
  obtain ⟨c,hc,hcn,hframe,hpresent⟩:=unit_common_frame hF hk (card_pos.mp hap)
  have hpres : (unitPresent n c F).card≤c*(n-c) := by
    rw [←unitRect_card hcn.le]
    exact card_le_card (filter_subset _ _)
  have hsum : c+(n-c)=n := by omega
  have hsumZ : (c:ℤ)+((n-c:ℕ):ℤ)=n := by exact_mod_cast hsum
  have hrect : 4*(c*(n-c))≤n*n := by
    have h : (4:ℤ)*(c:ℤ)*((n-c:ℕ):ℤ)≤(n:ℤ)*(n:ℤ) := by
      rw [←hsumZ]
      nlinarith [sq_nonneg ((c:ℤ)-((n-c:ℕ):ℤ))]
    have hN : 4*c*(n-c)≤n*n := by exact_mod_cast h
    simpa only [Nat.mul_assoc] using hN
  have hrectlo : n*n ≤ 4*(c*(n-c)+B*n*q) := by
    exact hmajor.trans (Nat.mul_le_mul_left _ (hlost.trans (by
      change a+B*n*q≤c*(n-c)+B*n*q
      exact Nat.add_le_add_right (hpresent.trans hpres) _)))
  have hc3 : n≤3*c := by
    by_contra hh
    have hz : (2:ℤ)*(c:ℤ)≤((n-c:ℕ):ℤ) := by
      exact_mod_cast (show 2*c≤n-c by omega)
    have hprod := mul_nonneg (sub_nonneg.mpr hz)
      (sub_nonneg.mpr (show (c:ℤ)≤2*((n-c:ℕ):ℤ) by omega))
    have hboundZ : (9:ℤ)*(c:ℤ)*((n-c:ℕ):ℤ)≤2*(n:ℤ)*(n:ℤ) := by
      rw [←hsumZ]
      nlinarith [hprod]
    have hbound : 9*c*(n-c)≤2*n*n := by exact_mod_cast hboundZ
    nlinarith
  have hc3' : 3*c≤2*n := by
    by_contra hh
    have hz : (2:ℤ)*((n-c:ℕ):ℤ)≤(c:ℤ) := by
      exact_mod_cast (show 2*(n-c)≤c by omega)
    have hprod := mul_nonneg (sub_nonneg.mpr hz)
      (sub_nonneg.mpr (show ((n-c:ℕ):ℤ)≤2*(c:ℤ) by omega))
    have hboundZ : (9:ℤ)*(c:ℤ)*((n-c:ℕ):ℤ)≤2*(n:ℤ)*(n:ℤ) := by
      rw [←hsumZ]
      nlinarith [hprod]
    have hbound : 9*c*(n-c)≤2*n*n := by exact_mod_cast hboundZ
    nlinarith
  have hcard : (unitPresent n c F).card+(unitMissing n c F).card=c*(n-c) := by
    rw [←unitRect_card hcn.le]
    exact Finset.card_filter_add_card_filter_not (s:=unitRect n c) (fun p=>Icc p.1 p.2∈F)
  have hmissing : (unitMissing n c F).card≤B*n*q := by
    have hu : c*(n-c)≤upperCell n 1 := by omega
    change a≤(unitPresent n c F).card at hpresent
    omega
  exact ⟨c,hc,hcn,hc3,hc3',hmissing⟩


end SimonovitsSos
