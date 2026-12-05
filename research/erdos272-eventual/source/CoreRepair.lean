/- Actual interval-core repair and the final near-bound estimate. -/
module
public import UnitLineReserve

@[expose] public section
namespace Erdos272Eventual
open Finset Filter Erdos272Prior

namespace APModels

/-- Every missing pair and every charged cross pair is counted in precisely
    one primitive gcd layer. Combine the nonunit and unit reserves. -/
theorem total_core_reserve :
    ∃ C : ℝ,0≤C ∧
      ∀ {n c a b : ℕ} {F G J : Finset (Finset ℕ)} (M : APModels n c F),
      c∈Icc 1 n → c<a → a≤b → b≤n →
      200*max 1 (exteriorWidth n c a b)≤n →
      (∀ S∈F,S⊆Icc 1 n) → (∀ T∈J,Icc a b⊆T) →
      Erdos272.IsArithInterSet n G → F⊆G → J⊆G →
      (∃ T∈J,T⊆Icc a n) → (∃ T∈J,T⊆Icc (c+1) b) →
      ((M.totalPairs∪missingPairs n c J).card:ℝ)-
        (crossMissingPairs n c a b J).card-F.card ≥
          (exteriorWidth n c a b:ℝ)^2/1000-centerDefect n c-C := by
  classical
  obtain ⟨C,hC,hunit⟩ := unit_line_reserve
  refine ⟨C,hC,?_⟩
  intro n c a b F G J M hc hca hab hbn hsize hsub hcore hG hFG hJG hJL hJR
  let P := M.totalPairs∪missingPairs n c J
  let Q := missingPairs n c J
  let H := crossMissingPairs n c a b J
  let W (d : ℕ) : Finset (Finset ℕ) := M.linePairs d∪pairLayer c d Q
  let h (d : ℕ) : ℝ := (W d).card-(pairLayer c d H).card-(M.lineMembers d).card
  let I := Icc 1 n
  have hQsub : Q⊆linkPairs n c := Finset.filter_subset _ _
  have hHsub : H⊆linkPairs n c := crossMissing_subset.trans hQsub
  have hP : (P.card:ℝ)=∑ d∈I,((W d).card:ℝ) := by
    exact_mod_cast M.lineUnion_card hc hQsub
  have hH : (H.card:ℝ)=∑ d∈I,((pairLayer c d H).card:ℝ) := by
    exact_mod_cast pairLayers_card hc hHsub
  have hF : (F.card:ℝ)=∑ d∈I,((M.lineMembers d).card:ℝ) := by
    exact_mod_cast M.lineMembers_sum_card.symm
  have hsum : (P.card:ℝ)-H.card-F.card=∑ d∈I,h d := by
    rw [hP,hH,hF]
    simp [h,Finset.sum_sub_distrib]
  have h1I : 1∈I := by exact Finset.mem_Icc.mpr ⟨le_rfl,(Finset.mem_Icc.mp hc).1.trans (Finset.mem_Icc.mp hc).2⟩
  have hrest : ∑ d∈I.erase 1,-(M.defect d:ℝ)≤∑ d∈I.erase 1,h d := by
    apply Finset.sum_le_sum
    intro d hd
    have hdpos := (Finset.mem_Icc.mp (Finset.mem_erase.mp hd).2).1
    exact M.nonunit_line_reserve hc hca hab hbn (by omega : 0<d) hsize hsub hcore
  have hdef : (∑ d∈I.erase 1,(M.defect d:ℝ))≤centerDefect n c := by
    have hh : (∑ d∈I,(M.defect d:ℝ))≤centerDefect n c := by
      exact_mod_cast M.defect_sum_le hsub
    have hpart := Finset.sum_erase_add I (fun d=>(M.defect d:ℝ)) h1I
    have hnon : 0≤(M.defect 1:ℝ) := by positivity
    linarith
  have hunit' := hunit M hc hca hab hbn hsize hsub hcore hG hFG hJG hJL hJR
  change (exteriorWidth n c a b:ℝ)^2/1000-C≤h 1 at hunit'
  rw [Finset.sum_neg_distrib] at hrest
  have hpart := Finset.sum_erase_add I h h1I
  linarith only [hsum,hunit',hdef,hrest,hpart]

/-- Primitive AP pairs actually forbid the corresponding centered triples. -/
lemma totalPairs_forbid {n c : ℕ} {A F : Finset (Finset ℕ)} (M : APModels n c A)
    (hF : Erdos272.IsArithInterSet n F) (hAF : A⊆F)
    (hc : ∀ S∈A,c∈S) (hlarge : ∀ S∈A,4≤S.card) :
    ∀ Q∈M.totalPairs,insert c Q∉F := by
  intro Q hQ hT
  obtain ⟨d,S,hS,q,hQeq,hq⟩ := M.totalPair_spec hQ
  have hTsub : insert c Q⊆S := by
    apply Finset.insert_subset (hc S hS)
    rw [hQeq]
    exact Finset.insert_subset hq.1 (Finset.singleton_subset_iff.mpr hq.2.1)
  have hTcard : (insert c Q).card≤3 := by
    rw [hQeq]
    exact (Finset.card_insert_le _ _).trans (by
      have h := Finset.card_insert_le q.1 ({q.2}:Finset ℕ)
      simp only [Finset.card_singleton] at h;omega)
  have hne : insert c Q≠S := by
    intro heq
    rw [heq] at hTcard
    have := hlarge S hS
    omega
  obtain ⟨l,hl,hAP⟩ := hF.2 hT (hAF hS) hne
  rw [Finset.inter_eq_left.mpr hTsub,hQeq] at hAP
  exact hq.2.2.2.2.2.2 ⟨l,hAP⟩

/-- Any intrinsic crooked witness is disjoint as a pair-token from all
    primitive AP killed pairs, by privacy. -/
lemma witness_outside_AP_pool {n c : ℕ} {A F : Finset (Finset ℕ)} (M : APModels n c A)
    (hF : Erdos272.IsArithInterSet n F) (hAF : A⊆F)
    (hc : ∀ S∈A,c∈S) (hAP : ∀ S∈A,¬IsCrooked S)
    {S Q : Finset ℕ} (hS : S∈F) (hcS : c∈S) (hC : IsCrooked S)
    (hQ : IsWitnessPair S c Q) : Q∉M.totalPairs := by
  intro hQP
  obtain ⟨d,T,hT,q,hEq,hq⟩ := M.totalPair_spec hQP
  have hQT : Q⊆T := by
    rw [hEq]
    exact Finset.insert_subset hq.1 (Finset.singleton_subset_iff.mpr hq.2.1)
  have hEq' := witness_pair_private hF hS (hAF hT) hcS (hc T hT) hQ hQT
  exact hAP T hT (hEq'.symm ▸ hC)

end APModels

/-- The exceptional crooked members pay only a universal polylogarithmic
    loss in the actual exterior width. -/
lemma bad_core_polylog {n c a b : ℕ} {D : Finset (Finset ℕ)}
    (hcI : c∈Icc 1 n) (hca : c<a) (hab : a≤b) (hbn : b≤n)
    (hF : Erdos272.IsArithInterSet n D)
    (hc : ∀ S∈D,c∈S) (hcrooked : ∀ S∈D,IsCrooked S)
    (hmet : ∀ S∈D,(S∩Icc a b).Nonempty)
    (hbad : ∀ S∈D,∀ P,IsWitnessPair S c P→Disjoint P (Icc a b)) :
    (D.card:ℝ)≤40*((exteriorWidth n c a b:ℝ)+1)*
      ((Nat.log 2 (2*exteriorWidth n c a b+2):ℝ)+1)^3 := by
  have h := touching_core_exception_bound hF hca hab hc hcrooked hmet hbad
  let s := exteriorWidth n c a b
  let m := 2*(a-c)
  let K := (Nat.log 2 (2*s+2):ℝ)+1
  have hcs := (Finset.mem_Icc.mp hcI).1
  have hm : m≤2*s+2 := by unfold m s exteriorWidth;omega
  have hmR : (m:ℝ)≤2*(s:ℝ)+2 := by exact_mod_cast hm
  have hsR : ((a-1:ℕ):ℝ)+(n-b:ℕ)=(s:ℝ)+1 := by
    have he : (a-1)+(n-b)=s+1 := by unfold s exteriorWidth;omega
    exact_mod_cast he
  have hlog := Nat.log_mono_right (b:=2) hm
  have hlogR : (Nat.log 2 m:ℝ)≤Nat.log 2 (2*s+2) := by exact_mod_cast hlog
  have hH : reciprocalSum m≤2*K := by
    have hh := reciprocalSum_le_natLog m
    dsimp [K]
    linarith
  have hH0 : 0≤reciprocalSum m := reciprocalSum_nonneg _
  have hK : 1≤K := by
    dsimp [K]
    linarith only [Nat.cast_nonneg (α:=ℝ) (Nat.log 2 (2*s+2))]
  have hK0 : 0≤K := by linarith
  have hpow : reciprocalSum m^3≤8*K^3 := by
    have hh := pow_le_pow_left₀ hH0 hH 3
    nlinarith only [hh]
  have hA := mul_le_mul hmR hpow (by positivity : 0≤reciprocalSum m^3)
    (by positivity : 0≤2*(s:ℝ)+2)
  have hB := mul_le_mul_of_nonneg_left hH (show 0≤(s:ℝ)+1 by positivity)
  have hK3 : K≤K^3 := by
    have hh := one_le_pow₀ hK (n:=2)
    have hm' := mul_le_mul_of_nonneg_right hh hK0
    nlinarith only [hm']
  have h1 := mul_le_mul_of_nonneg_left hK3 (show 0≤(s:ℝ)+1 by positivity)
  have h2 := mul_le_mul_of_nonneg_left hK (show 0≤(s:ℝ)+1 by positivity)
  have h3 : (s:ℝ)+1≤((s:ℝ)+1)*K^3 := by linarith
  change (D.card:ℝ)≤40*((s:ℝ)+1)*K^3
  change (D.card:ℝ)≤(m:ℝ)*reciprocalSum m^3+
    2*((((a-1:ℕ)+(n-b:ℕ):ℝ))*reciprocalSum m+2*(m:ℝ)) at h
  push_cast at h
  rw [hsR] at h
  nlinarith only [h,hA,hB,hmR,h1,h3]

/-- Main core repair theorem: the centered part plus all interval avoiders
    is at most the centered baseline plus center defect and ONE universal
    absolute constant. No asymptotic hypothesis on the exterior is needed
    beyond its displayed finite size restriction. -/
theorem interval_core_repair :
    ∃ C : ℝ,0≤C ∧
      ∀ {n c a b : ℕ} {F J : Finset (Finset ℕ)},
      Erdos272.IsArithInterSet n F → c∈Icc 1 n →
      c<a → a≤b → b≤n →
      200*max 1 (exteriorWidth n c a b)≤n →
      J⊆F →
      (∀ T∈J,∃ u v : ℕ,c<u ∧ u≤a ∧ b≤v ∧ v≤n ∧ T=Icc u v) →
      (∃ v,Icc a v∈J) → (∃ u,Icc u b∈J) →
      ((F.filter (fun S=>c∈S)).card:ℝ)+J.card ≤
        n+((n-1).choose 2:ℝ)+APModels.centerDefect n c+C := by
  classical
  obtain ⟨C₀,hC₀,hreserve⟩ := APModels.total_core_reserve
  obtain ⟨C₁,hC₁,habs⟩ := polylog_absorber 41 (1/1000) (by norm_num) (by norm_num) 3
  refine ⟨C₀+C₁,by positivity,?_⟩
  intro n c a b F J hF hcI hca hab hbn hsize hJF hintervals hleft hright
  let G := F.filter (fun S=>c∈S)
  let A := G.filter (fun S=>4≤S.card ∧ ¬IsCrooked S)
  let K := G.filter (fun S=>4≤S.card ∧ IsCrooked S)
  let C := K.filter (fun S=>∃ P,IsWitnessPair S c P ∧ ∀ T∈J,¬Disjoint P T)
  let D := K.filter (fun S=>¬∃ P,IsWitnessPair S c P ∧ ∀ T∈J,¬Disjoint P T)
  have hGF : G⊆F := Finset.filter_subset _ _
  have hAG : A⊆G := Finset.filter_subset _ _
  have hKG : K⊆G := Finset.filter_subset _ _
  have hCK : C⊆K := Finset.filter_subset _ _
  have hDK : D⊆K := Finset.filter_subset _ _
  have hcG : ∀ S∈G,c∈S := fun S hS=>(Finset.mem_filter.mp hS).2
  have hsubA : ∀ S∈A,S⊆Icc 1 n := fun S hS=>Finset.mem_powerset.mp (hF.1 (hGF (hAG hS)))
  have hAP : ∀ S∈A,¬IsCrooked S := fun S hS=>(Finset.mem_filter.mp hS).2.2
  have hlarge : ∀ S∈A,4≤S.card := fun S hS=>(Finset.mem_filter.mp hS).2.1
  let M := makeAPModels hsubA (fun S hS=>of_not_not (hAP S hS)) hlarge
    (fun S hS=>hcG S (hAG hS))
  let P := M.totalPairs∪missingPairs n c J
  let H := crossMissingPairs n c a b J
  have hcore : ∀ T∈J,Icc a b⊆T := by
    intro T hT x hx
    obtain ⟨u,v,hcu,hua,hbv,hvn,hrep⟩ := hintervals T hT
    rw [hrep]
    exact Finset.mem_Icc.mpr ⟨hua.trans (Finset.mem_Icc.mp hx).1,
      (Finset.mem_Icc.mp hx).2.trans hbv⟩
  have hcJ : ∀ T∈J,c∉T := by
    intro T hT hct
    obtain ⟨u,v,hcu,hua,hbv,hvn,hrep⟩ := hintervals T hT
    rw [hrep] at hct
    exact (not_le_of_gt hcu) (Finset.mem_Icc.mp hct).1
  have hJL : ∃ T∈J,T⊆Icc a n := by
    obtain ⟨v,hv⟩ := hleft
    refine ⟨Icc a v,hv,?_⟩
    intro x hx
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hx).1,
      (Finset.mem_Icc.mp (Finset.mem_powerset.mp (hF.1 (hJF hv)) hx)).2⟩
  have hJR : ∃ T∈J,T⊆Icc (c+1) b := by
    obtain ⟨u,hu⟩ := hright
    refine ⟨Icc u b,hu,?_⟩
    intro x hx
    have hxc : c<x := by
      obtain ⟨i,j,hci,hia,hbj,hjn,hEq⟩ := hintervals (Icc u b) hu
      have hmem : x∈Icc i j := hEq ▸ hx
      exact hci.trans_le (Finset.mem_Icc.mp hmem).1
    exact Finset.mem_Icc.mpr ⟨by omega,(Finset.mem_Icc.mp hx).2⟩
  have hwide : a-c<b-a := by
    have hs := hsize
    unfold exteriorWidth at hs
    have hc := (Finset.mem_Icc.mp hcI).1
    omega
  have hreserve' := hreserve M hcI hca hab hbn hsize hsubA hcore hF
    (hAG.trans hGF) hJF hJL hJR
  have hmet : ∀ S∈D,(S∩Icc a b).Nonempty := by
    intro S hS
    by_contra hno
    have hSG := hKG (hDK hS)
    have htrans := missing_core_transversal_witness (hcG S hSG) hca hab hwide
      (Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hno))
      (fun T hT=>by
        obtain ⟨u,v,hcu,hua,hbv,hvn,hrep⟩ := hintervals T hT
        exact ⟨u,v,hcu,hua,hbv,hrep⟩) hleft hright
      (fun T hT=>arithInter_nonempty hF (hGF hSG) (hJF hT)
        (by intro heq;exact hcJ T hT (heq ▸ hcG S hSG)))
    exact (Finset.mem_filter.mp hS).2 htrans
  have hbad : ∀ S∈D,∀ Q,IsWitnessPair S c Q→Disjoint Q (Icc a b) := by
    intro S hS Q hQ
    rw [Finset.disjoint_left]
    intro x hx hxI
    apply (Finset.mem_filter.mp hS).2
    refine ⟨Q,hQ,?_⟩
    intro T hT hdis
    exact Finset.disjoint_left.mp hdis hx (hcore T hT hxI)
  have hbadcount := bad_core_polylog hcI hca hab hbn
    (admissible_subfamily hF (hDK.trans (hKG.trans hGF)))
    (fun S hS=>hcG S (hKG (hDK hS)))
    (fun S hS=>(Finset.mem_filter.mp (hDK hS)).2.2) hmet hbad
  have hPsub : P⊆linkPairs n c := Finset.union_subset (M.totalPairs_sub hsubA)
    (Finset.filter_subset _ _)
  have hforbid : ∀ Q∈P,insert c Q∉G := by
    intro Q hQ hT
    rcases Finset.mem_union.mp hQ with hQ|hQ
    · exact M.totalPairs_forbid hF (hAG.trans hGF)
        (fun S hS=>hcG S (hAG hS)) hlarge Q hQ (hGF hT)
    · exact missingPairs_forbid hF hJF hcJ hQ (hGF hT)
  have hgood : ∀ S∈C,∃ Q,IsWitnessPair S c Q ∧ Q∉P := by
    intro S hS
    obtain ⟨Q,hQ,hQT⟩ := (Finset.mem_filter.mp hS).2
    refine ⟨Q,hQ,?_⟩
    intro hQP
    rcases Finset.mem_union.mp hQP with hQP|hQP
    · exact M.witness_outside_AP_pool hF (hAG.trans hGF)
        (fun T hT=>hcG T (hAG hT)) hAP (hGF (hKG (hCK hS)))
        (hcG S (hKG (hCK hS))) (Finset.mem_filter.mp (hCK hS)).2.2 hQ hQP
    · obtain ⟨_,T,hT,hdis⟩ := Finset.mem_filter.mp hQP
      exact hQT T hT hdis
  have hCL : C⊆G.filter (fun S=>4≤S.card) := by
    intro S hS
    exact Finset.mem_filter.mpr ⟨hKG (hCK hS),(Finset.mem_filter.mp (hCK hS)).2.1⟩
  have hbudget := centered_forbidden_budget (admissible_subfamily hF hGF)
    hcI hcG hCL hPsub hforbid hgood
  have hrest : (G.filter (fun S=>4≤S.card))\C=A∪D := by
    ext S
    simp only [G,A,K,C,D,Finset.mem_sdiff,Finset.mem_union,Finset.mem_filter]
    by_cases h : IsCrooked S <;>
      by_cases he : ∃ P,IsWitnessPair S c P ∧ ∀ T∈J,¬Disjoint P T <;>
      simp [h,he] <;> tauto
  rw [hrest] at hbudget
  have hcardunion := Finset.card_union_le A D
  have hbudgetR : (G.card:ℝ)+P.card≤n+((n-1).choose 2:ℝ)+A.card+D.card := by
    have hNat : G.card+P.card≤n+(n-1).choose 2+A.card+D.card := by omega
    exact_mod_cast hNat
  have hJcount := interval_avoider_charge hab hintervals
  have hJcountR : (J.card:ℝ)≤H.card+((a-c-1:ℕ):ℝ)+(n-b:ℕ)+1 := by exact_mod_cast hJcount
  let s := exteriorWidth n c a b
  have hs : ((a-c-1:ℕ):ℝ)+((n-b:ℕ):ℝ)+1≤(s:ℝ)+1 := by
    simp [s,exteriorWidth]
  have hLog : 1≤((Nat.log 2 (2*s+2):ℝ)+1)^3 := by
    apply one_le_pow₀
    linarith only [Nat.cast_nonneg (α:=ℝ) (Nat.log 2 (2*s+2))]
  have hmul := mul_le_mul_of_nonneg_left hLog (show 0≤(s:ℝ)+1 by positivity)
  have habs' := habs s
  change (G.card:ℝ)+J.card≤n+((n-1).choose 2:ℝ)+APModels.centerDefect n c+(C₀+C₁)
  nlinarith only [hbudgetR,hreserve',hJcountR,hbadcount,hs,hmul,habs']

end Erdos272Eventual
