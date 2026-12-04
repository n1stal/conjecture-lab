import UCSizeRisingLedger
import UCSizeRootMajority

/-! Two *different* full rising orders are used. First one locates the
minimal-dimensional support of the projection. The second, exterior first,
gives its exact representatives, discarded-row weight, and displacement.
All errors refer to actual input subsets. Source only. -/
namespace UCSizeStability
open Finset FalgasRavry
open EcclesDimensionFree (weight)
open EcclesDimensionFree.Elem (W W_eq_colex)
open scoped BigOperators
noncomputable section
variable {α : Type*} [DecidableEq α] [Fintype α]

theorem exterior_all (J:Finset α) (i:α) : i∈exteriorFirstOrder J := by
  classical
  by_cases h:i∈J <;> simp [exteriorFirstOrder,h]

omit [Fintype α] in
theorem projected_support (F:Family α) (J:Finset α) : Hered.support (projected F J) J := by
  intro X hx
  obtain ⟨_,_,rfl⟩:=mem_image.mp hx
  exact inter_subset_right

theorem localization {F:Family α} (hF:UnionClosed F) (hn:F.Nonempty) :
    ∃ J:Finset α, F.card≤2^J.card ∧ 2^J.card<2*F.card ∧ 0≤excess F J.card ∧
      F.card-(projected F J).card≤Hered.scale*(excess F J.card).toNat := by
  classical
  let l:=(univ:Finset α).toList
  have hall(i:α):i∈l:=by simp [l]
  let D:=upperComplements F l
  have hDl:=complements_lower F l hall
  have hDc : D.card=F.card:=complements_card hF l
  have hDn:D.Nonempty:=card_pos.mp (by simpa only [hDc] using (card_pos.mpr hn))
  obtain ⟨J,_,h₁,h₂,hout⟩:=Hered.localize univ (D:=D) hDl (fun _ _=>subset_univ _) hDn
  have hdec:=actual_downset_le hF l hall J.card (card_le_univ J)
  have hnon : 0≤excess F J.card := (show (0:ℤ)≤Hered.deficit D by positivity).trans hdec
  have hdn:Hered.deficit D≤(excess F J.card).toNat :=
    Int.ofNat_le.mp (hdec.trans (Int.self_le_toNat _))
  have hg:=good_card_le_projected hF l J
  have hc: (badRows F l J).card+(goodRows F l J).card=F.card :=
    card_sdiff_add_card_eq_card (filter_subset _ _)
  have hB : (badRows F l J).card≤Hered.scale*Hered.deficit D := by
    rw [bad_complements_card hF l J]
    exact hout
  refine ⟨J,hDc ▸ h₁,hDc ▸ h₂,hnon,?_⟩
  exact (show F.card-(projected F J).card≤(badRows F l J).card by omega).trans
    (hB.trans (Nat.mul_le_mul_left _ hdn))

def exteriorSpill (F:Family α) (J:Finset α) : ℕ :=
  ∑ A∈goodRows F (exteriorFirstOrder J) J,(A\J).card

theorem exterior_good_weight {F:Family α} (hF:UnionClosed F) (J:Finset α) :
    weight (goodRows F (exteriorFirstOrder J) J)=weight (projected F J)+exteriorSpill F J := by
  classical
  let l:=exteriorFirstOrder J
  let G:=goodRows F l J
  have hs : (∑ A∈G,(A∩J).card)=weight (projected F J) := by
    rw [←exterior_good_images (F:=F) J]
    unfold weight
    rw [sum_image (fun A hA B hB he=>good_projection_injective hF l J hA hB he)]
  unfold exteriorSpill weight
  change (∑ A∈G,A.card)=(∑ X∈projected F J,X.card)+∑A∈G,(A\J).card
  rw [show (∑ X∈projected F J,X.card)=∑ A∈G,(A∩J).card from hs.symm]
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro A _
  have h:=card_sdiff_add_card_inter A J
  omega

theorem projected_root_loss {F:Family α} (hF:UnionClosed F) (J:Finset α) :
    let C:=projected F J
    let B:=J.powerset\C
    weight C+W C.card+2^J.card=rootLoss B+(J.card+1)*C.card := by
  let C:=projected F J
  let B:=J.powerset\C
  have hs:C⊆J.powerset:=fun _ h=>mem_powerset.mpr (projected_support F J _ h)
  have hroot:=complement_simplyRooted J (projected_unionClosed hF J)
  have hC : B.card+C.card=2^J.card := by
    simpa only [B,card_powerset] using card_sdiff_add_card_eq_card hs
  have hW : weight B+weight C=W (2^J.card) := by
    rw [←Hered.powerset_weight_W J]
    exact sum_sdiff hs
  have hR : weight B+rootLoss B=W B.card+B.card := by
    rw [W_eq_colex];exact rootLoss_add hroot
  have hRefl:=Hered.W_reflect J.card C.card (by omega)
  rw [show 2^J.card-C.card=B.card by omega] at hRefl
  change weight C+W C.card+2^J.card=rootLoss B+(J.card+1)*C.card
  rw [Nat.succ_mul]
  omega

theorem actual_projection_loss {F:Family α} (hF:UnionClosed F) (J:Finset α) :
    let C:=projected F J
    let B:=J.powerset\C
    let h:=F.card-C.card
    (exteriorSpill F J:ℤ)+rootLoss B≤2*excess F J.card+3*h := by
  let l:=exteriorFirstOrder J
  let G:=goodRows F l J
  let H:=badRows F l J
  let C:=projected F J
  let B:=J.powerset\C
  let h:=F.card-C.card
  have hg:G.card=C.card:=exterior_good_card hF J
  have hn : H.card+G.card=F.card:=card_sdiff_add_card_eq_card (filter_subset _ _)
  have hh:H.card=h:=by dsimp [h];omega
  have hf : weight H+weight G=weight F := sum_sdiff (filter_subset _ _)
  have hgood : weight G=weight C+exteriorSpill F J:=exterior_good_weight hF J
  have hbud:=projected_root_loss hF J
  change weight C+W C.card+2^J.card=rootLoss B+(J.card+1)*C.card at hbud
  have hbs:=bad_weight_lower hF l (exterior_all J) J.card (card_le_univ J) J
  change (J.card:ℤ)*H.card-2*(H.card:ℤ)-(W H.card:ℤ)-excess F J.card≤weight H at hbs
  rw [hh,W_eq_colex] at hbs
  have hz : (weight C:ℤ)+W C.card+2^J.card=rootLoss B+((J.card:ℤ)+1)*C.card := by exact_mod_cast hbud
  have hc₀ : F.card=C.card+h := by omega
  have hr : (F.card:ℤ)=C.card+(h:ℤ) := by exact_mod_cast hc₀
  have hw₀ : (weight F:ℤ)=weight H+weight C+exteriorSpill F J := by
    have hnat : weight F=weight H+weight C+exteriorSpill F J := by omega
    exact_mod_cast hnat
  have hW : W F.card=EcclesDimensionFree.colexWeight (C.card+h) := by rw [hc₀,W_eq_colex]
  have hs : (exteriorSpill F J:ℤ)+rootLoss B+weight H=
      excess F J.card+((J.card:ℤ)+1)*h-
        ((EcclesDimensionFree.colexWeight (C.card+h):ℤ)-EcclesDimensionFree.colexWeight C.card) := by
    rw [←hW,←W_eq_colex C.card]
    unfold excess
    rw [hw₀,hr,mul_add]
    linarith only [hz]
  exact projected_loss_ledger J.card C.card h (excess F J.card) (exteriorSpill F J)
    (rootLoss B) (weight H) hbs hs

theorem projection_missing {F:Family α} (hF:UnionClosed F) (J:Finset α) :
    (F\projected F J).card≤F.card-(projected F J).card+exteriorSpill F J := by
  classical
  let G:=goodRows F (exteriorFirstOrder J) J
  let C:=projected F J
  have hg:G.card=C.card:=exterior_good_card hF J
  have hGF:G⊆F:=filter_subset _ _
  have ht:=Hered.missing_restrict (D:=F) (D₀:=G) (G:=C) (G₀:=C) hGF Subset.rfl
  have hweight : (G\C).card≤∑ A∈G,(A\J).card := by
    have hrow (A:Finset α) (ha:A∈G\C) : 1≤(A\J).card := by
      obtain ⟨hh,hn⟩:=mem_sdiff.mp ha
      by_contra! h
      have hsub:A⊆J:=sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega))
      exact hn (mem_image.mpr ⟨A,hGF hh,inter_eq_left.mpr hsub⟩)
    have hsmall:=sum_le_sum hrow
    have hbig:=sum_le_sum_of_subset_of_nonneg (show G\C⊆G from sdiff_subset)
      (fun A _ _=>Nat.zero_le (A\J).card)
    have hn : (∑ _A∈G\C,1)=(G\C).card := by simp
    omega
  change (F\C).card≤F.card-C.card+(∑ A∈G,(A\J).card)
  omega

#print axioms localization
#print axioms actual_projection_loss
#print axioms projection_missing
end
end UCSizeStability
