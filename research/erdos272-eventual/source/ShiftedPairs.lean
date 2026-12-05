/- Uniform primitive-pair bound
   in translated integer bands. This is the only translated density needed. -/
module
public import ArithmeticBudget

@[expose] public section
namespace Erdos272Eventual
open Finset Erdos272Prior

/-- Two-element set whose elements are coprime. -/
def CoprimePair (Q : Finset ℕ) : Prop :=
  ∃ x y : ℕ,Q={x,y} ∧ x.Coprime y

/-- A finite positive band of prescribed width, with arbitrary starting point. -/
def band (a w : ℕ) : Finset ℕ := Ico a (a+w)

noncomputable def badBandPairs (a w : ℕ) : Finset (Finset ℕ) := by
  classical
  exact ((band a w).powersetCard 2).filter (fun Q=>¬CoprimePair Q)
noncomputable def goodBandPairs (a w : ℕ) : Finset (Finset ℕ) := by
  classical
  exact ((band a w).powersetCard 2).filter CoprimePair
noncomputable def bandDivPairs (a w d : ℕ) : Finset (Finset ℕ) := by
  classical
  exact ((band a w).filter (fun x=>d∣x)).powersetCard 2

lemma bandDivPairs_card_real_le {a w d : ℕ} (hd : 0<d) :
    ((bandDivPairs a w d).card:ℝ)≤((w:ℝ)/(d:ℝ)+1)^2/2 := by
  classical
  let S := (band a w).filter (fun x=>d∣x)
  have hsub : S⊆Icc a (a+w) := by
    intro x hx
    have hh := Finset.mem_Ico.mp (Finset.mem_filter.mp hx).1
    exact Finset.mem_Icc.mpr ⟨hh.1,hh.2.le⟩
  have hmod : ∀ x∈S,Nat.ModEq d 0 x := by
    intro x hx
    exact (Nat.modEq_iff_dvd' (Nat.zero_le x)).mpr (by simpa using (Finset.mem_filter.mp hx).2)
  have hn := residue_interval_card_le hsub hmod
  rw [Nat.add_sub_cancel_left] at hn
  have hR : (S.card:ℝ)≤((w/d:ℕ):ℝ)+1 := by exact_mod_cast hn
  have hdiv : ((w/d:ℕ):ℝ)≤(w:ℝ)/d := by
    apply (le_div_iff₀ (by exact_mod_cast hd : (0:ℝ)<d)).mpr
    exact_mod_cast Nat.div_mul_le_self w d
  have hS : (S.card:ℝ)≤(w:ℝ)/d+1 := by linarith only [hR,hdiv]
  have hSq := (sq_le_sq₀ (Nat.cast_nonneg S.card)
    (by positivity : (0:ℝ)≤(w:ℝ)/d+1)).mpr hS
  unfold bandDivPairs
  change ((S.powersetCard 2).card:ℝ)≤_
  rw [Finset.card_powersetCard,Nat.cast_choose_two]
  nlinarith only [hSq,Nat.cast_nonneg (α:=ℝ) S.card]

lemma badBandPairs_cover {a w : ℕ} (ha : 0<a) :
    badBandPairs a w ⊆ bandDivPairs a w 2 ∪
      (Finset.range w).biUnion (fun k=>bandDivPairs a w (2*k+3)) := by
  classical
  intro Q hQ
  obtain ⟨hQpair,hbad⟩ := Finset.mem_filter.mp hQ
  obtain ⟨hQsub,hQcard⟩ := Finset.mem_powersetCard.mp hQpair
  obtain ⟨x,y,hxy,rfl⟩ := Finset.card_eq_two.mp hQcard
  have hx := Finset.mem_Ico.mp (hQsub (by simp : x∈({x,y}:Finset ℕ)))
  have hy := Finset.mem_Ico.mp (hQsub (by simp : y∈({x,y}:Finset ℕ)))
  have hcop : ¬x.Coprime y := fun hc=>hbad ⟨x,y,rfl,hc⟩
  let g := x.gcd y
  have hgpos : 0<g := Nat.gcd_pos_of_pos_left y (by omega)
  have hgne : g≠1 := hcop
  have hgle : g≤w := by
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · have hd : g∣y-x := Nat.dvd_sub (Nat.gcd_dvd_right x y) (Nat.gcd_dvd_left x y)
      exact (Nat.le_of_dvd (by omega : 0<y-x) hd).trans (by omega)
    · have hd : g∣x-y := Nat.dvd_sub (Nat.gcd_dvd_left x y) (Nat.gcd_dvd_right x y)
      exact (Nat.le_of_dvd (by omega : 0<x-y) hd).trans (by omega)
  have hBlock (d : ℕ) (hd : d∣g) : ({x,y}:Finset ℕ)∈bandDivPairs a w d := by
    apply Finset.mem_powersetCard.mpr
    refine ⟨?_,by simp [hxy]⟩
    intro t ht
    simp only [Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with htx|hty
    · subst t
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr hx,hd.trans (Nat.gcd_dvd_left x y)⟩
    · subst t
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr hy,hd.trans (Nat.gcd_dvd_right x y)⟩
  by_cases hEven : 2∣g
  · exact Finset.mem_union_left _ (hBlock 2 hEven)
  · have hmod : g%2=1 := by
      have hne : g%2≠0 := by simpa [Nat.dvd_iff_mod_eq_zero] using hEven
      have hh := Nat.mod_lt g (by decide : 0<2)
      omega
    have hdiv := Nat.mod_add_div g 2
    let k := g/2-1
    have heq : 2*k+3=g := by dsimp [k];omega
    have hk : k<w := by dsimp [k];omega
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨k,Finset.mem_range.mpr hk,
      by rw [heq];exact hBlock g dvd_rfl⟩)

lemma odd_reciprocal_sum_le_harmonic (w : ℕ) :
    (∑ k∈Finset.range w,1/(2*(k:ℝ)+3))≤reciprocalSum w := by
  have hsum : (∑ k∈Finset.range w,1/((k:ℝ)+1))=reciprocalSum w := by
    unfold reciprocalSum
    apply Finset.sum_bij (fun k _=>k+1)
    · intro k hk
      exact Finset.mem_Icc.mpr ⟨by omega,by have := Finset.mem_range.mp hk;omega⟩
    · intro k hk j hj heq
      omega
    · intro j hj
      refine ⟨j-1,Finset.mem_range.mpr ?_,?_⟩
      · have hh:=Finset.mem_Icc.mp hj;omega
      · have hh:=Finset.mem_Icc.mp hj;omega
    · intro k hk
      push_cast
      ring
  rw [←hsum]
  apply Finset.sum_le_sum
  intro k hk
  apply one_div_le_one_div_of_le (by positivity : (0:ℝ)<(k:ℝ)+1)
  nlinarith [Nat.cast_nonneg (α:=ℝ) k]

/-- Uniform finite lower bound in any translated positive band, obtained
    from common even or odd divisors; no asymptotic density premise. -/
theorem shifted_coprime_pair_lower {a w : ℕ} (ha : 0<a) :
    (37:ℝ)/144*(w:ℝ)^2-(w:ℝ)*reciprocalSum w-2*(w:ℝ)-1 ≤
      (goodBandPairs a w).card := by
  classical
  have hcover := Finset.card_le_card (badBandPairs_cover (w:=w) ha)
  have hu := Finset.card_union_le (bandDivPairs a w 2)
    ((Finset.range w).biUnion (fun k=>bandDivPairs a w (2*k+3)))
  have hbi := Finset.card_biUnion_le (s:=Finset.range w) (t:=fun k=>bandDivPairs a w (2*k+3))
  have hc : (badBandPairs a w).card ≤(bandDivPairs a w 2).card+
      ∑ k∈Finset.range w,(bandDivPairs a w (2*k+3)).card := by omega
  have hcR : ((badBandPairs a w).card:ℝ)≤((bandDivPairs a w 2).card:ℝ)+
      ∑ k∈Finset.range w,((bandDivPairs a w (2*k+3)).card:ℝ) := by exact_mod_cast hc
  have h2 := bandDivPairs_card_real_le (a:=a) (w:=w) (by decide : 0<(2:ℕ))
  have hOdd : (∑ k∈Finset.range w,((bandDivPairs a w (2*k+3)).card:ℝ))≤
      ∑ k∈Finset.range w,((w:ℝ)/(2*(k:ℝ)+3)+1)^2/2 := by
    apply Finset.sum_le_sum
    intro k hk
    have hh := bandDivPairs_card_real_le (a:=a) (w:=w) (by omega : 0<2*k+3)
    push_cast at hh
    exact hh
  have hExpand : (∑ k∈Finset.range w,((w:ℝ)/(2*(k:ℝ)+3)+1)^2/2)=
      (w:ℝ)^2/2*(∑ k∈Finset.range w,1/(2*(k:ℝ)+3)^2)+
      (w:ℝ)*(∑ k∈Finset.range w,1/(2*(k:ℝ)+3))+(w:ℝ)/2 := by
    calc
      _ = ∑ k∈Finset.range w,((w:ℝ)^2/2*(1/(2*(k:ℝ)+3)^2)+
          (w:ℝ)*(1/(2*(k:ℝ)+3))+1/2) := by
        apply Finset.sum_congr rfl
        intro k hk
        field_simp [show 2*(k:ℝ)+3 ≠ 0 by positivity] <;> ring
      _ = _ := by
        simp [Finset.sum_add_distrib,Finset.mul_sum,div_eq_mul_inv,nsmul_eq_mul]
  rw [hExpand] at hOdd
  have hSq := odd_reciprocal_sq_sum w
  have hH := odd_reciprocal_sum_le_harmonic w
  have hbadBound : ((badBandPairs a w).card:ℝ)≤(35:ℝ)/144*(w:ℝ)^2+
      (w:ℝ)*reciprocalSum w+(w:ℝ)+1/2 := by
    nlinarith only [hcR,h2,hOdd,
      mul_le_mul_of_nonneg_left hSq (by positivity : (0:ℝ)≤(w:ℝ)^2/2),
      mul_le_mul_of_nonneg_left hH (Nat.cast_nonneg w)]
  have hpart : (goodBandPairs a w).card+(badBandPairs a w).card=w.choose 2 := by
    have hh := Finset.card_filter_add_card_filter_not (s:=(band a w).powersetCard 2) CoprimePair
    simpa [goodBandPairs,badBandPairs,band,Finset.card_powersetCard,Nat.card_Ico] using hh
  have hpartR : ((goodBandPairs a w).card:ℝ)+(badBandPairs a w).card=(w.choose 2:ℝ) := by exact_mod_cast hpart
  rw [Nat.cast_choose_two] at hpartR
  nlinarith only [hbadBound,hpartR,Nat.cast_nonneg (α:=ℝ) w]

end Erdos272Eventual
