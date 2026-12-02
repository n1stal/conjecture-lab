module
public import GeoAggregateBase
public import ChainBoundHalf
public import GeoPlaneOtherFlags
public import Mathlib.Data.Nat.Choose.Bounds
@[expose] public section
namespace ChainChar
open Finset
open scoped BigOperators
variable {α:Type*} [Fintype α] [DecidableEq α]
variable {Ls Hs : Set (Set α)}

theorem sum_union_upper {ι:Type*} [DecidableEq ι] (S T:Finset ι) (f:ι→ℤ) (hf:∀x,0≤f x) :
    ∑ x∈S∪T,f x ≤ (∑ x∈S,f x)+(∑ x∈T,f x) := by
  have he : S ∪ T = S ∪ (T \ S) := by ext x; simp
  rw [he,sum_union (disjoint_sdiff_self_right)]
  have hle := sum_le_sum_of_subset_of_nonneg (f:=f) (show T \ S ⊆ T from sdiff_subset) (fun x _ _ => hf x)
  omega

theorem sum_upper_card {ι:Type*} (S:Finset ι) (f:ι→ℤ) (b c:ℤ)
    (hb:∀x∈S,f x≤b) (hc:(S.card:ℤ)≤c) (hn:0≤b) : ∑ x∈S,f x ≤ c*b := by
  calc
    _ ≤ ∑ x∈S,b := sum_le_sum hb
    _ = (S.card:ℤ)*b := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hc hn

theorem incidence_disproof_aggregate (D : LWW.Incidence4 Ls Hs)
    (hr:(LWW.incidenceMatroid D).eRank.toNat=4)
    (L0 L1 P0 P1 P2:Finset (Finset α))
    (hL:familyFinset Ls=L0∪L1) (hH:familyFinset Hs=P0∪(P1∪P2))
    (hL0:L0.card≤2*q^6) (hL1:L1.card≤q^6+(q^2).choose 2)
    (hP0lo:q^6≤P0.card) (hP0hi:P0.card≤2*q^6) (hP1:P1.card≤2*q^6)
    (hP2lo:q^4*(q^2).choose 2≤P2.card) (hP2hi:P2.card≤q^4*(q^2).choose 2+(q^2).choose 3)
    (hL0card:∀L∈L0,L.card≤q) (hL1card:∀L∈L1,L.card≤2)
    (hP0lines:∀H∈P0,((familyFinset Ls).filter (·⊆H)).card≤2*q^2+q)
    (hP1lines:∀H∈P1,((familyFinset Ls).filter (·⊆H)).card≤q+1)
    (hP2lines:∀H∈P2,((familyFinset Ls).filter (·⊆H)).card≤3)
    (hP0diff:∀ H∈P0, (q:ℤ)^3≤2*((∑ L∈(familyFinset Ls).filter (·⊆H),(L.card:ℤ))-(H.card:ℤ))) :
    chainCoeff (LWW.incidenceMatroid D) 2 ^ 2 <
      chainCoeff (LWW.incidenceMatroid D) 1*chainCoeff (LWW.incidenceMatroid D) 3 := by
  classical
  let M := LWW.incidenceMatroid D
  have hE : M.E=Set.univ := by simp [M]
  have h3 := incidence_rankFlats_three D
  have h2 := incidence_rankFlats_two D
  have hchoose3 := Nat.choose_le_pow (q^2) 3
  set C3 := (q^2).choose 3
  have hP2simple : P2.card ≤ q^8 := by
    norm_num [q,Nat.choose_two_right] at hchoose3 hP2hi ⊢
    omega
  have hHlo : (q:ℤ)^8 ≤ 3*flatCount M 3 := by
    have h := card_le_card (show P2 ⊆ familyFinset Hs from by rw [hH]; exact subset_union_right.trans subset_union_right)
    change (q:ℤ)^8 ≤ 3*flatCount (LWW.incidenceMatroid D) 3
    rw [flatCount,h3]
    norm_num [q,Nat.choose_two_right] at hP2lo ⊢
    omega
  have hHhi : flatCount M 3 ≤ 2*(q:ℤ)^8 := by
    have hu := card_union_le P0 (P1∪P2)
    have hu' := card_union_le P1 P2
    change flatCount (LWW.incidenceMatroid D) 3 ≤ _
    rw [flatCount,h3,hH]
    norm_num [q,Nat.choose_two_right] at hP0hi hP1 hP2hi hchoose3 ⊢
    omega
  have hLhi : flatCount M 2 ≤ 3*(q:ℤ)^8 := by
    have hu := card_union_le L0 L1
    change flatCount (LWW.incidenceMatroid D) 2 ≤ _
    rw [flatCount,h2,hL]
    norm_num [q,Nat.choose_two_right] at hL0 hL1 ⊢
    omega
  have hI12 : flagCount M 1 2 ≤ 3*(q:ℤ)^7 := by
    change flagCount (LWW.incidenceMatroid D) 1 2 ≤ _
    unfold flagCount
    rw [h2,hL]
    simp_rw [incidence_point_filter_card D]
    have hu := sum_union_upper L0 L1 (fun L=>(L.card:ℤ)) (fun _=>Int.natCast_nonneg _)
    have h0 := sum_upper_card L0 (fun L=>(L.card:ℤ)) q (2*(q:ℤ)^6)
      (fun L hL => by exact_mod_cast hL0card L hL) (by exact_mod_cast hL0) (by positivity)
    have h1 := sum_upper_card L1 (fun L=>(L.card:ℤ)) 2 ((q:ℤ)^6+((q^2).choose 2:ℕ))
      (fun L hL => by exact_mod_cast hL1card L hL) (by exact_mod_cast hL1) (by positivity)
    norm_num [q,Nat.choose_two_right] at h0 h1 ⊢
    omega
  have hI23 : flagCount M 2 3 ≤ 8*(q:ℤ)^8 := by
    change flagCount (LWW.incidenceMatroid D) 2 3 ≤ _
    unfold flagCount
    rw [h2,h3,hH]
    let f (H:Finset α):ℤ := ((familyFinset Ls).filter (·⊆H)).card
    change ∑ H∈P0∪(P1∪P2), f H ≤ _
    have hn : ∀ H,0≤f H := fun _ => Int.natCast_nonneg _
    have hu := sum_union_upper P0 (P1∪P2) f hn
    have hu' := sum_union_upper P1 P2 f hn
    have h0 := sum_upper_card P0 f (2*(q:ℤ)^2+q) (2*(q:ℤ)^6)
      (fun H hh => by unfold f; exact_mod_cast hP0lines H hh) (by exact_mod_cast hP0hi) (by positivity)
    have h1 := sum_upper_card P1 f ((q:ℤ)+1) (2*(q:ℤ)^6)
      (fun H hh => by unfold f; exact_mod_cast hP1lines H hh) (by exact_mod_cast hP1) (by positivity)
    have hsmall := sum_upper_card P2 f 3 ((q:ℤ)^8)
      (fun H hh => by unfold f; exact_mod_cast hP2lines H hh) (by exact_mod_cast hP2simple) (by positivity)
    norm_num [q,Nat.choose_two_right] at h0 h1 hsmall ⊢
    omega
  have hI123 : (q:ℤ)^9 ≤ 2*(flagCount3 M 1 2 3-flagCount M 1 3) := by
    change (q:ℤ)^9 ≤ 2*(flagCount3 (LWW.incidenceMatroid D) 1 2 3-flagCount (LWW.incidenceMatroid D) 1 3)
    unfold flagCount3 flagCount
    rw [h2,h3]
    simp_rw [incidence_point_filter_card D]
    rw [←sum_sub_distrib, mul_sum]
    let f (H:Finset α):ℤ := 2*((∑ L∈(familyFinset Ls).filter (·⊆H),(L.card:ℤ))-(H.card:ℤ))
    change (q:ℤ)^9 ≤ ∑ H∈familyFinset Hs,f H
    have hs : P0⊆familyFinset Hs := by rw [hH]; exact subset_union_left
    have ht := sum_le_sum_of_subset_of_nonneg (f:=f) hs (fun H hH _ => by
      unfold f
      have := plane_card_le_sum_generic_int D H hH
      omega)
    calc
      _ = (q:ℤ)^6 * (q:ℤ)^3 := by ring
      _ ≤ (P0.card:ℤ) * (q:ℤ)^3 := mul_le_mul_of_nonneg_right (by exact_mod_cast hP0lo) (by positivity)
      _ = ∑ H∈P0,(q:ℤ)^3 := by simp
      _ ≤ ∑ H∈P0,f H := sum_le_sum hP0diff
      _ ≤ _ := ht
  exact disproof_from_half_flag_bounds M hE hr hHlo hHhi hLhi hI12 hI23 hI123

#print axioms incidence_disproof_aggregate
end ChainChar
