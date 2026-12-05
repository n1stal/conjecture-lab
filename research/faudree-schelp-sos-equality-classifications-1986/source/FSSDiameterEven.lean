module
public import FSSDiameterKatona
public import FSSDiameterInverse

@[expose] public section
namespace FSS1986.DiameterProof
open Finset
open scoped BigOperators Classical
variable {α:Type*} [DecidableEq α]

theorem stable_even_bound {S:Finset α} {F:Finset (Finset α)} {r:ℕ}
    (hr:2*r+2≤S.card)(hS:Supported S F)(hF:DownStable S F)(hD:SDiameter (2*r) F) :
    F.card≤(LowBall S r).card ∧ (F.card=(LowBall S r).card → F=LowBall S r) := by
  classical
  let G:=F.image (fun A=>S\A)
  have hG:Supported S G:=by
    intro A hA
    obtain ⟨B,hB,rfl⟩:=mem_image.mp hA
    exact sdiff_subset
  have hg:TIntersect (S.card-2*r) G := by
    intro A hA B hB
    obtain ⟨A',hA',rfl⟩:=mem_image.mp hA
    obtain ⟨B',hB',rfl⟩:=mem_image.mp hB
    have he:(S\A')∩(S\B')=S\(A'∪B'):=by
      ext x
      simp only [mem_inter,mem_sdiff,mem_union]
      tauto
    rw [he,card_sdiff_of_subset (union_subset (hS A' hA') (hS B' hB'))]
    have h:=downStable_union hS hF hD A' hA' B' hB'
    omega
  obtain ⟨hC,hE⟩:=katona_even (show 2*r<S.card by omega) hG hg
  have hGc:G.card=F.card:=complement_card hS
  have hCard:=top_low_card S r
  refine ⟨by omega,?_⟩
  intro hEq
  have hG' : G=TopBall S r:=hE hr (by omega)
  ext A
  constructor
  · intro hA
    have he:S\A∈G:=mem_image.mpr ⟨A,hA,rfl⟩
    rw [hG'] at he
    have h:A∈(TopBall S r).image (fun B=>S\B):=mem_image.mpr ⟨S\A,he,complement_twice (hS A hA)⟩
    rwa [complement_top_low] at h
  · intro hA
    have hs: A⊆S:=(mem_lowBall.mp hA).1
    have hc: A.card≤r:=(mem_lowBall.mp hA).2
    have he:S\A∈TopBall S r:=mem_topBall.mpr ⟨sdiff_subset,by
      rw [card_sdiff_of_subset hs]
      have h:=card_le_card hs
      omega⟩
    rw [←hG'] at he
    obtain ⟨B,hB,hE'⟩:=mem_image.mp he
    have hh:=congrArg (fun A:Finset α=>S\A) hE'
    rw [complement_twice (hS B hB),complement_twice hs] at hh
    exact hh ▸ hB

/-- Kleitman's even diameter theorem and Frankl's 2017 equality theorem.
The source derives both directly from Katona's even intersection theorem
and inversion of down-compressions via Kneser connectivity.
No stability theorem is assumed. -/
theorem even_diameter_finsets {S:Finset α} {r:ℕ}
    (hr:2*r+2≤S.card)(F:Finset (Finset α))(hS:Supported S F)(hD:SDiameter (2*r) F) :
    F.card≤(LowBall S r).card ∧
      (F.card=(LowBall S r).card→∃C:Finset α,C⊆S∧F=Ball S r C) := by
  classical
  let P:=fun n:ℕ=>∀F:Finset (Finset α),weight F≤n→Supported S F→SDiameter (2*r) F→
    F.card≤(LowBall S r).card ∧
      (F.card=(LowBall S r).card→∃C:Finset α,C⊆S∧F=Ball S r C)
  have hp:∀n:ℕ,P n := by
    intro n
    induction n with
    | zero =>
      intro F hN hS hD
      have hF:DownStable S F:=by
        intro A hA z hz
        by_contra hh
        have hlt:=down_weight_lt hA hh
        omega
      obtain ⟨h,he⟩:=stable_even_bound hr hS hF hD
      exact ⟨h,fun hc=>⟨∅,empty_subset _,by rw [he hc,ball_zero]⟩⟩
    | succ n ih =>
      intro F hN hS hD
      by_cases hF:DownStable S F
      · obtain ⟨h,he⟩:=stable_even_bound hr hS hF hD
        exact ⟨h,fun hc=>⟨∅,empty_subset _,by rw [he hc,ball_zero]⟩⟩
      · unfold DownStable at hF
        push Not at hF
        obtain ⟨A,hA,z,hz,hh⟩:=hF
        have hlt:=down_weight_lt hA hh
        obtain ⟨hBound,hE⟩:=ih (Down.compression z F) (by omega)
          (down_supported hS z) (down_diameter hD z)
        rw [Down.card_compression] at hBound
        refine ⟨hBound,?_⟩
        intro hc
        have hc':(Down.compression z F).card=(LowBall S r).card:=by rw [Down.card_compression,hc]
        obtain ⟨C,hCS,hBall⟩:=hE hc'
        exact inverse_down_ball hr hz hS hD hCS hBall
  exact hp _ F le_rfl hS hD

end FSS1986.DiameterProof

namespace FSS1986
open Finset
open scoped BigOperators Classical

theorem even_cube_diameter {l r:ℕ}(h:2*r+2≤l)
    (A:Finset (Fin l→Bool))(hA:CubeDiam (2*r) A) :
    A.card≤diamBallCard l r ∧
      (A.card=diamBallCard l r→∃c:Fin l→Bool,∀a,a∈A↔cubeDist a c≤r) := by
  classical
  let F:=A.image DiameterProof.ones
  have hFcard:F.card=A.card:=card_image_of_injective _ DiameterProof.ones_injective
  have hFS:DiameterProof.Supported (univ:Finset (Fin l)) F:=fun _ _=>subset_univ _
  have hFD:DiameterProof.SDiameter (2*r) F:=by
    intro u hu v hv
    obtain ⟨x,hx,rfl⟩:=mem_image.mp hu
    obtain ⟨y,hy,rfl⟩:=mem_image.mp hv
    rw [←cubeDist_ones]
    exact hA x hx y hy
  have hN:2*r+2≤(univ:Finset (Fin l)).card:=by simpa using h
  obtain ⟨hBound,hEq⟩:=DiameterProof.even_diameter_finsets hN F hFS hFD
  have hCard:(DiameterProof.LowBall (univ:Finset (Fin l)) r).card=diamBallCard l r:=by
    rw [DiameterProof.lowBall_card]; simp [diamBallCard]
  refine ⟨by omega,?_⟩
  intro hAeq
  obtain ⟨C,hCS,hC⟩:=hEq (by omega)
  refine ⟨DiameterProof.indicator C,?_⟩
  intro a
  have hm:a∈A↔DiameterProof.ones a∈F:=by
    constructor
    · exact fun ha=>mem_image.mpr ⟨a,ha,rfl⟩
    · intro h
      obtain ⟨b,hb,he⟩:=mem_image.mp h
      exact (DiameterProof.ones_injective he) ▸ hb
  rw [hm,hC,DiameterProof.mem_ball,cubeDist_ones,DiameterProof.ones_indicator]
  simp

#print axioms even_cube_diameter
#print axioms cube_ball_card

end FSS1986
