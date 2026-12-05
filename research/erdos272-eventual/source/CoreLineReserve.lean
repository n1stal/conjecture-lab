/- Sharp actual line accounting, including the exceptional step-one line. -/
module
public import CoreLineGeometry

@[expose] public section
namespace Erdos272Eventual
open Finset Erdos272Prior

def exteriorWidth (n c a b : ℕ) : ℕ := (c-1)+(a-c-1)+(n-b)

lemma crossMissing_subset {n c a b : ℕ} {J : Finset (Finset ℕ)} :
    crossMissingPairs n c a b J⊆missingPairs n c J := by
  classical
  exact Finset.filter_subset _ _

lemma pairLayer_mono {c d : ℕ} {Q R : Finset (Finset ℕ)} (hQR : Q⊆R) :
    pairLayer c d Q⊆pairLayer c d R := by
  classical
  intro P hP
  obtain ⟨hP',hs⟩ := Finset.mem_filter.mp hP
  exact Finset.mem_filter.mpr ⟨hQR hP',hs⟩

lemma pairStep_gcd_of_sorted {c d u v : ℕ} (huv : u<v)
    (h : PairStep c d ({u,v}:Finset ℕ)) : Int.gcd ((u:ℤ)-c) ((v:ℤ)-c)=d :=
  PairStep_unique ⟨u,v,huv,rfl,rfl⟩ h

namespace APModels
variable {n c : ℕ} {F : Finset (Finset ℕ)} (M : APModels n c F)

/-- If a primitive pair overlaps the avoider-charge pool, its line extends
    nearly the entire positive range and has small step. -/
lemma crossOverlap_wide {d a b : ℕ} {J : Finset (Finset ℕ)}
    (hc : c∈Icc 1 n) (hca : c<a) (hab : a≤b) (hbn : b≤n)
    (hov : ¬Disjoint (M.linePairs d) (pairLayer c d (crossMissingPairs n c a b J))) :
    d≤exteriorWidth n c a b ∧ n-exteriorWidth n c a b≤d*M.rightMax d := by
  classical
  obtain ⟨Q,hP,hH⟩ := Finset.not_disjoint_iff.mp hov
  obtain ⟨hH',hstep⟩ := Finset.mem_filter.mp hH
  obtain ⟨_,u,v,hcu,hua,hbv,hvn,rfl⟩ := Finset.mem_filter.mp hH'
  have huv : u<v := by omega
  have hg := pairStep_gcd_of_sorted huv hstep
  have hcast : ((u:ℤ)-c).natAbs=u-c := by
    rw [←Int.ofNat_sub hcu.le,Int.natAbs_natCast]
  have hdvd : d∣u-c := by
    rw [←hcast,←hg]
    exact Nat.gcd_dvd_left _ _
  have hdsmall := Nat.le_of_dvd (by omega : 0<u-c) hdvd
  have hw := M.linePair_positive_extent hP huv
  have hvc : v≤c+d*M.rightMax d := by exact_mod_cast hw
  unfold exteriorWidth
  have hc0 := (Finset.mem_Icc.mp hc).1
  omega

/-- Wide-line payment is robust against all missing pairs; in this case
    there is a positive surplus beyond every charged interval-avoider pair. -/
theorem wide_line_reserve {d a b : ℕ} {J : Finset (Finset ℕ)}
    (hc : c∈Icc 1 n) (hca : c<a) (hab : a≤b) (hbn : b≤n)
    (hd : 0<d) (hdsmall : d≤max 1 (exteriorWidth n c a b))
    (hwide : n-exteriorWidth n c a b≤d*M.rightMax d)
    (hsize : 200*max 1 (exteriorWidth n c a b)≤n)
    (hsub : ∀ S∈F,S⊆Icc 1 n) (hcore : ∀ T∈J,Icc a b⊆T) :
    ((M.linePairs d∪pairLayer c d (missingPairs n c J)).card:ℝ)-
      ((pairLayer c d (crossMissingPairs n c a b J)).card:ℝ)-
      (M.lineMembers d).card ≥ (M.rightMax d:ℝ)^2/5 := by
  classical
  let s := exteriorWidth n c a b
  let X := M.rightMax d
  let L := M.leftMax d
  let Q := pairLayer c d (missingPairs n c J)
  let H := pairLayer c d (crossMissingPairs n c a b J)
  let T := M.positiveAxisLift d
  have hs : 200*max 1 s≤n := hsize
  have hw : n-s≤d*X := hwide
  have hds : d≤max 1 s := hdsmall
  have hX : 100≤X := by
    by_contra hnX
    have hp := Nat.mul_le_mul (show d≤max 1 s from hds) (show X≤99 by omega)
    have hss : s≤max 1 s := le_max_right _ _
    omega
  have hratioN : 100*s≤d*X := by
    have hss : s≤max 1 s := le_max_right _ _
    omega
  have hratio : (s:ℝ)/(d:ℝ)≤(X:ℝ)/100 := by
    apply (div_le_iff₀ (by positivity : (0:ℝ)<d)).mpr
    have hh : 100*(s:ℝ)≤(d:ℝ)*X := by exact_mod_cast hratioN
    linarith
  have hLbound := (M.maxima_sharp hsub hd).1
  have hLratio : (L:ℝ)≤(X:ℝ)/100 := by
    have hLd : L*d≤c-1 := (Nat.le_div_iff_mul_le hd).mp hLbound
    have hcs : c-1≤s := by unfold s exteriorWidth;omega
    have hLr : (L:ℝ)≤(s:ℝ)/(d:ℝ) := by
      apply (le_div_iff₀ (by positivity : (0:ℝ)<d)).mpr
      exact_mod_cast hLd.trans hcs
    linarith
  have htail : ((a-c-1:ℕ):ℝ)/(d:ℝ)+((n-b:ℕ):ℝ)/(d:ℝ)+2≤(X:ℝ)/100+2 := by
    have hsum : (a-c-1)+(n-b)≤s := by unfold s exteriorWidth;omega
    have hsumr : ((a-c-1:ℕ):ℝ)+((n-b:ℕ):ℝ)≤s := by exact_mod_cast hsum
    have hh := div_le_div_of_nonneg_right hsumr (by positivity : (0:ℝ)≤d)
    rw [add_div] at hh
    linarith
  have hne : (M.cells d).Nonempty := by
    by_contra hnot
    have he := Finset.not_nonempty_iff_eq_empty.mp hnot
    have : X=0 := by simp [X,rightMax,he]
    omega
  have hTsub : T⊆M.linePairs d := M.positiveAxisLift_subset hne
  have hHsub : H⊆Q := pairLayer_mono crossMissing_subset
  have hCsub : T∩Q⊆T∩missingPairs n c J := Finset.inter_subset_inter
    (fun _ h=>h) (pairLayer_subset _)
  have hC : ((T∩Q).card:ℝ)≤
      (((a-c-1:ℕ):ℝ)/(d:ℝ)+((n-b:ℕ):ℝ)/(d:ℝ)+2)^2/2 := by
    exact (by exact_mod_cast Finset.card_le_card hCsub :
      ((T∩Q).card:ℝ)≤(T∩missingPairs n c J).card).trans
      (M.positiveAxis_collision hca hab hbn hd hsub hcore)
  have hTlower : (37/144:ℝ)*(X:ℝ)^2-2≤T.card := M.positiveAxisLift_lower hd
  have hD : ((M.lineMembers d).card:ℝ)≤((L:ℝ)+1)*((X:ℝ)+1) := by
    exact_mod_cast M.lineMembers_rect d
  have hpayment := wide_line_budget_arithmetic
    (X:=(X:ℝ)) (L:=(L:ℝ))
    (T:=((a-c-1:ℕ):ℝ)/(d:ℝ)+((n-b:ℕ):ℝ)/(d:ℝ)+2)
    (D:=(M.lineMembers d).card) (P:=T.card) (C:=(T∩Q).card)
    (by exact_mod_cast hX) (by positivity) hLratio (by positivity) htail hD hTlower hC
  have hdis : Disjoint H (T\Q) := by
    rw [Finset.disjoint_left]
    intro P hPH hPT
    exact (Finset.mem_sdiff.mp hPT).2 (hHsub hPH)
  have hsubUnion : H∪(T\Q)⊆M.linePairs d∪Q := by
    apply Finset.union_subset
    · exact hHsub.trans Finset.subset_union_right
    · exact (show T\Q⊆T from Finset.sdiff_subset).trans (hTsub.trans Finset.subset_union_left)
  have hcard := Finset.card_le_card hsubUnion
  rw [Finset.card_union_of_disjoint hdis] at hcard
  have hsplit : (T\Q).card+(T∩Q).card=T.card := by
    have he : T\Q∪(T∩Q)=T := by ext P; simp
    have hdis' : Disjoint (T\Q) (T∩Q) := by
      rw [Finset.disjoint_left]
      intro P hP hP'
      exact (Finset.mem_sdiff.mp hP).2 (Finset.mem_inter.mp hP').2
    rw [←Finset.card_union_of_disjoint hdis',he]
  have hcardR : (H.card:ℝ)+(T\Q).card≤(M.linePairs d∪Q).card := by exact_mod_cast hcard
  have hsplitR : ((T\Q).card:ℝ)+(T∩Q).card=T.card := by exact_mod_cast hsplit
  change ((M.linePairs d∪Q).card:ℝ)-H.card-(M.lineMembers d).card≥_
  linarith only [hpayment,hcardR,hsplitR]

/-- All nonunit directions can pay their demand and their own charged
    cross-pair list, with at most the original one-unit defect. -/
theorem nonunit_line_reserve {d a b : ℕ} {J : Finset (Finset ℕ)}
    (hc : c∈Icc 1 n) (hca : c<a) (hab : a≤b) (hbn : b≤n)
    (hd : 0<d) (hsize : 200*max 1 (exteriorWidth n c a b)≤n)
    (hsub : ∀ S∈F,S⊆Icc 1 n) (hcore : ∀ T∈J,Icc a b⊆T) :
    ((M.linePairs d∪pairLayer c d (missingPairs n c J)).card:ℝ)-
      ((pairLayer c d (crossMissingPairs n c a b J)).card:ℝ)-
      (M.lineMembers d).card ≥ -(M.defect d:ℝ) := by
  classical
  let Q := pairLayer c d (missingPairs n c J)
  let H := pairLayer c d (crossMissingPairs n c a b J)
  have hHsub : H⊆Q := pairLayer_mono crossMissing_subset
  by_cases hdis : Disjoint (M.linePairs d) H
  · have hsub' : M.linePairs d∪H⊆M.linePairs d∪Q :=
      Finset.union_subset_union (fun _ h=>h) hHsub
    have hh := Finset.card_le_card hsub'
    rw [Finset.card_union_of_disjoint hdis] at hh
    have hhR : ((M.linePairs d).card:ℝ)+H.card≤(M.linePairs d∪Q).card := by exact_mod_cast hh
    have hdef : ((M.lineMembers d).card:ℝ)≤(M.linePairs d).card+M.defect d := by
      exact_mod_cast M.line_defect d
    change ((M.linePairs d∪Q).card:ℝ)-H.card-(M.lineMembers d).card≥_
    linarith
  · have hw := M.crossOverlap_wide hc hca hab hbn hdis
    have hh := M.wide_line_reserve hc hca hab hbn hd
      (hw.1.trans (le_max_right _ _)) hw.2 hsize hsub hcore
    have hpos : 0≤(M.rightMax d:ℝ)^2/5 := by positivity
    have hdef : 0≤(M.defect d:ℝ) := by positivity
    linarith only [hh,hpos,hdef]

end APModels

end Erdos272Eventual
