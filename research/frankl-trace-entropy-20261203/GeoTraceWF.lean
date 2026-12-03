import GeoRankProfileWF
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
namespace FranklGeo
open FranklWeighted FranklJoinImage
variable {V : Type} [Fintype V] [DecidableEq V]

def traceRows (F:Finset (Finset V)) (H t:Finset V) := F.filter (fun A=>A∩H=t)
def privateRows (F:Finset (Finset V)) (H t:Finset V) :=
  (traceRows F H t).image (fun A=>A\H)

theorem private_card (F:Finset (Finset V)) (H t:Finset V) :
    (privateRows F H t).card=(traceRows F H t).card := by
  apply Finset.card_image_of_injOn
  intro A hA B hB e
  have ha : A∩H=t := (Finset.mem_filter.mp hA).2
  have hb : B∩H=t := (Finset.mem_filter.mp hB).2
  change A\H=B\H at e
  rw [←Finset.sdiff_union_inter A H,←Finset.sdiff_union_inter B H,ha,hb,e]

theorem private_nonempty (F:Finset (Finset V)) (H:Finset V) (A:↥F) :
    (privateRows F H (A.val∩H)).Nonempty := by
  exact ⟨A.val\H,Finset.mem_image.mpr ⟨A.val,Finset.mem_filter.mpr ⟨A.prop,rfl⟩,rfl⟩⟩

theorem private_uc (F:Finset (Finset V)) (hF:UnionClosed F) (H t:Finset V) :
    UnionClosed (privateRows F H t) := by
  intro A hA B hB
  obtain ⟨C,hC,rfl⟩:=Finset.mem_image.mp hA
  obtain ⟨D,hD,rfl⟩:=Finset.mem_image.mp hB
  obtain ⟨hC,htC⟩:=Finset.mem_filter.mp hC
  obtain ⟨hD,htD⟩:=Finset.mem_filter.mp hD
  refine Finset.mem_image.mpr ⟨C∪D,Finset.mem_filter.mpr ⟨hF _ hC _ hD,?_⟩,?_⟩
  · ext x; simp only [Finset.mem_inter,Finset.mem_union]
    have hc := Finset.ext_iff.mp htC x
    have hd := Finset.ext_iff.mp htD x
    simp only [Finset.mem_inter] at hc hd
    tauto
  · ext x; simp [Finset.mem_sdiff,Finset.mem_union]; tauto

theorem private_cross_cap (F:Finset (Finset V)) (hF:UnionClosed F) (H:Finset V)
    (M:ℕ) (hM:∀ t:Finset V,(privateRows F H t).card≤M)
    (S:Finset ↥F) (hS:S.Nonempty) :
    (cross (fun A:↥F=>privateRows F H (A.val∩H)) S).card≤M := by
  classical
  let t:=S.biUnion (fun A:↥F=>A.val∩H)
  suffices hsub : cross (fun A:↥F=>privateRows F H (A.val∩H)) S ⊆ privateRows F H t from
    (Finset.card_le_card hsub).trans (hM t)
  intro R hR
  obtain ⟨a,ha⟩:=mem_cross.mp hR
  have h (i:↥F) : ∃ B∈traceRows F H (i.val∩H), B\H=(a i).val := Finset.mem_image.mp (a i).prop
  choose B hB hproj using h
  let C:=S.biUnion B
  have hc:C∈F := uc_biUnion F hF S hS B (fun i _=>(Finset.mem_filter.mp (hB i)).1)
  have ht:C∩H=t := by
    ext x
    simp only [C,t,Finset.mem_inter,Finset.mem_biUnion]
    constructor
    · rintro ⟨⟨i,hi,hx⟩,hh⟩
      have htrace := Finset.ext_iff.mp (Finset.mem_filter.mp (hB i)).2 x
      exact ⟨i,hi,Finset.mem_inter.mp (htrace.mp (Finset.mem_inter.mpr ⟨hx,hh⟩))⟩
    · rintro ⟨i,hi,hx,hh⟩
      have htrace := Finset.ext_iff.mp (Finset.mem_filter.mp (hB i)).2 x
      have hb := Finset.mem_inter.mp (htrace.mpr (Finset.mem_inter.mpr ⟨hx,hh⟩))
      exact ⟨⟨i,hi,hb.1⟩,hh⟩
  refine Finset.mem_image.mpr ⟨C,Finset.mem_filter.mpr ⟨hc,ht⟩,?_⟩
  rw [←ha]
  ext x
  simp only [C,Finset.mem_biUnion,Finset.mem_sdiff,←hproj]
  constructor
  · rintro ⟨⟨i,hi,hx⟩,hh⟩; exact ⟨i,hi,hx,hh⟩
  · rintro ⟨i,hi,hx,hh⟩; exact ⟨⟨i,hi,hx⟩,hh⟩

theorem private_occ_card (F:Finset (Finset V)) (H t:Finset V) (x:V) :
    ((privateRows F H t).filter (fun B=>x∈B)).card =
      ((traceRows F H t).filter (fun A=>x∈A\H)).card := by
  have h : (privateRows F H t).filter (fun B=>x∈B) =
      ((traceRows F H t).filter (fun A=>x∈A\H)).image (fun A=>A\H) := by
    ext R
    simp [privateRows,Finset.mem_image]
    constructor
    · rintro ⟨⟨A,hA,rfl⟩,hx⟩
      exact ⟨A,⟨hA,Finset.mem_sdiff.mp hx⟩,rfl⟩
    · rintro ⟨A,⟨hA,hx⟩,rfl⟩
      exact ⟨⟨A,hA,rfl⟩,Finset.mem_sdiff.mpr hx⟩
  rw [h]
  apply Finset.card_image_of_injOn
  intro A hA B hB he
  have htA := (Finset.mem_filter.mp (Finset.mem_filter.mp hA).1).2
  have htB := (Finset.mem_filter.mp (Finset.mem_filter.mp hB).1).2
  change A\H=B\H at he
  rw [←Finset.sdiff_union_inter A H,←Finset.sdiff_union_inter B H,htA,htB,he]

theorem private_profile_sum (F:Finset (Finset V)) (H:Finset V) (x:V) :
    (∑ A:↥F,rate (privateRows F H (A.val∩H)) x) =
      ((F.filter (fun A=>x∈A\H)).card:ℝ) := by
  classical
  let T:=F.image (fun A=>A∩H)
  have hmaps (A:Finset V) (hA:A∈F) : A∩H∈T := Finset.mem_image.mpr ⟨A,hA,rfl⟩
  rw [Finset.sum_coe_sort F (fun A=>rate (privateRows F H (A∩H)) x)]
  rw [←Finset.sum_fiberwise_of_maps_to hmaps (fun A=>rate (privateRows F H (A∩H)) x)]
  have hsum (t:Finset V) (ht:t∈T) : (∑ A∈traceRows F H t,rate (privateRows F H (A∩H)) x) =
      ∑ A∈traceRows F H t,(if x∈A\H then 1 else 0 :ℝ) := by
    have hh : (traceRows F H t).Nonempty := by
      obtain ⟨A,hA,rfl⟩:=Finset.mem_image.mp ht
      exact ⟨A,Finset.mem_filter.mpr ⟨hA,rfl⟩⟩
    have hcard : ((traceRows F H t).card:ℝ)≠0 := by exact_mod_cast (Finset.card_pos.mpr hh).ne'
    have he : ∀ A∈traceRows F H t,rate (privateRows F H (A∩H)) x=rate (privateRows F H t) x := by
      intro A hA; rw [(Finset.mem_filter.mp hA).2]
    rw [Finset.sum_congr rfl he,Finset.sum_const,nsmul_eq_mul,rate,private_card,private_occ_card]
    simp only [Finset.card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
    field_simp
  simp only [traceRows] at hsum
  rw [Finset.sum_congr rfl (fun t ht=>hsum t ht)]
  rw [Finset.sum_fiberwise_of_maps_to hmaps (fun A=>(if x∈A\H then 1 else 0:ℝ))]
  simp only [Finset.card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]

/-- Exact stronger trace entropy inequality: the conditional mean log
private-fibre rank is bounded in terms of its maximum rank M. -/
theorem trace_rank_constraint (noEmpty:Bool) (c p:ℝ) (hc:0<c) (hc1:c<1)
    (hp:0≤p) (hpc:p<c) (hu:UniformBound noEmpty c)
    (F:Finset (Finset V)) (hF:UnionClosed F) (hn:F.Nonempty)
    (H:Finset V) (hrare:∀ x∉H,rate F x≤p)
    (M:ℕ) (hM:∀ t:Finset V,(traceRows F H t).card≤M) :
    (∑ A:↥F,Real.log ((traceRows F H (A.val∩H)).card:ℝ))/F.card ≤
      ((1-c)/(1-p))*Real.log (M:ℝ) := by
  classical
  let W (i:↥F):=privateRows F H (i.val∩H)
  have hI:0<Fintype.card ↥F := by rw [Fintype.card_coe]; exact Finset.card_pos.mpr hn
  have hprof (x:V) : (∑ i:↥F,rate (W i) x) ≤ p*Fintype.card ↥F := by
    change (∑ i:↥F,rate (privateRows F H (i.val∩H)) x) ≤ _
    rw [private_profile_sum,Fintype.card_coe]
    by_cases hx:x∈H
    · have he:F.filter (fun A=>x∈A\H)=∅ := by ext A; simp [Finset.mem_sdiff,hx]
      rw [he,Finset.card_empty,Nat.cast_zero]; positivity
    · have he:F.filter (fun A=>x∈A\H)=F.filter (fun A=>x∈A) := by ext A; simp [Finset.mem_sdiff,hx]
      rw [he]
      have hh := hrare x hx
      unfold rate at hh
      exact (div_le_iff₀ (by exact_mod_cast Finset.card_pos.mpr hn)).mp hh
  have hc' (S:Finset ↥F) (hS:S.Nonempty) : (cross W S).card≤M :=
    private_cross_cap F hF H M (fun t=>by rw [private_card]; exact hM t) S hS
  have h := rank_profile_transfer noEmpty c p hc hc1 hp hpc hu W hI
    (fun i=>private_uc F hF H _) (fun i=>private_nonempty F H i) M hc' hprof
  simpa [W,private_card] using h

#print axioms trace_rank_constraint
end FranklGeo
