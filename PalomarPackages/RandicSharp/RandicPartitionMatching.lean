module
public import RandicPartition
@[expose] public section
namespace AkbariRandic
open Finset
noncomputable section
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [LinearOrder V]
variable (G:SimpleGraph V) [DecidableRel G.Adj]

def lowMatching (M:Finset (V×V)) (L:Finset V) : Finset (V×V) :=
  M.filter fun e=>e.1∈L ∧ e.2∈L

theorem lowMatching_match {M:Finset (V×V)} (hM:IsMatching G M) (L:Finset V) :
    IsMatching G (lowMatching M L) := by
  refine ⟨(filter_subset _ _).trans hM.1,?_⟩
  intro e he f hf hn
  exact hM.2 e (filter_subset _ _ he) f (filter_subset _ _ hf) hn

theorem lowMatching_card {M:Finset (V×V)} (hM:IsMatching G M) (L:Finset V) :
    M.card≤(lowMatching M L).card+(univ \ L).card := by
  let B:=M \ lowMatching M L
  let f : V×V→V := fun e=>if e.1∉L then e.1 else e.2
  have hsub : B.image f ⊆ univ \ L := by
    intro v hv
    obtain ⟨e,he,rfl⟩:=mem_image.mp hv
    obtain ⟨heM,heL⟩:=mem_sdiff.mp he
    simp only [lowMatching,mem_filter,heM,true_and,not_and] at heL
    rw [mem_sdiff]
    refine ⟨mem_univ _,?_⟩
    unfold f
    by_cases h:e.1∈L
    · simp [h,heL h]
    · simp [h]
  have hinj : Set.InjOn f B := by
    intro e he f' hf h
    by_contra hn
    have hdis:=hM.2 e (sdiff_subset he) f' (sdiff_subset hf) hn
    dsimp [f] at h
    split at h <;> split at h
    all_goals
      exact (by tauto : False)
  have hcard:=card_le_card hsub
  have hsub' : lowMatching M L⊆M := filter_subset _ _
  rw [card_image_of_injOn hinj,show B=M\lowMatching M L by rfl,card_sdiff_of_subset hsub'] at hcard
  have hle : (lowMatching M L).card≤M.card := card_le_card (filter_subset _ _)
  omega

theorem low_matching_degree_mass {M:Finset (V×V)} (hM:IsMatching G M) (L:Finset V)
    (hL:∀e∈M,e.1∈L∧e.2∈L) :
    (∑ e∈M,((G.degree e.1:ℝ)+(G.degree e.2:ℝ)))≤mass G L := by
  have hp : ∀ e∈M,e.1≠e.2 := fun e he=>G.ne_of_adj ((mem_edges G e).mp (hM.1 he)).1
  have hdis : ∀ e∈M,∀ f∈M,e≠f→Disjoint ({e.1,e.2}:Finset V) {f.1,f.2} := by
    intro e he f hf hn
    obtain ⟨h11,h12,h21,h22⟩:=hM.2 e he f hf hn
    simp [Ne.symm h11,Ne.symm h12,Ne.symm h21,Ne.symm h22]
  have hsum : (∑ v∈M.biUnion (fun e=>({e.1,e.2}:Finset V)),(G.degree v:ℝ)) =
      ∑ e∈M,((G.degree e.1:ℝ)+(G.degree e.2:ℝ)) := by
    rw [Finset.sum_biUnion hdis]
    apply Finset.sum_congr rfl
    intro e he
    simp [hp e he]
  rw [←hsum]
  unfold mass
  apply sum_le_sum_of_subset_of_nonneg
  · intro v hv
    obtain ⟨e,he,hv'⟩:=mem_biUnion.mp hv
    simp only [mem_insert,mem_singleton] at hv'
    rcases hv' with rfl|rfl
    · exact (hL e he).1
    · exact (hL e he).2
  · intro _ _ _
    positivity

theorem low_matching_weight {M:Finset (V×V)} (hM:IsMatching G M) (L:Finset V)
    (hL:∀e∈M,e.1∈L∧e.2∈L) (hpos:0<mass G L) :
    2*(M.card:ℝ)^2/mass G L≤∑ e∈M,weight G e := by
  have hs : (∑ e∈M,Real.sqrt (productWeight G e))≤mass G L/2 := by
    have h := low_matching_degree_mass G hM L hL
    have hs : (∑ e∈M,Real.sqrt (productWeight G e)) ≤
        ∑ e∈M,((G.degree e.1:ℝ)+(G.degree e.2:ℝ))/2 := by
      apply sum_le_sum
      intro e he
      have h₁ : 0≤((G.degree e.1:ℝ)+(G.degree e.2:ℝ))/2 := by positivity
      apply (Real.sqrt_le_iff).2
      refine ⟨h₁,?_⟩
      unfold productWeight
      nlinarith [sq_nonneg ((G.degree e.1:ℝ)-(G.degree e.2:ℝ))]
    simp only [div_eq_mul_inv,←Finset.sum_mul] at hs
    linarith
  have hc := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul M
      (r:=fun _=> (1:ℝ)) (f:=weight G) (g:=fun e=>Real.sqrt (productWeight G e))
      (fun _ _=>weight_nonneg G _) (fun _ _=>Real.sqrt_nonneg _) (by
        intro e he
        rw [weight_mul_sqrt G (hM.1 he)]
        norm_num)
  simp only [sum_const,nsmul_eq_mul,mul_one] at hc
  have hh:=hc.trans (mul_le_mul_of_nonneg_left hs (sum_nonneg (fun _ _=>weight_nonneg G _)))
  apply (div_le_iff₀ hpos).2
  linarith

def orient (e:V×V) : V×V := if e.1<e.2 then e else e.swap

theorem orient_mem_edges {e:V×V} (he:G.Adj e.1 e.2) : orient e ∈edges G := by
  unfold orient
  by_cases h:e.1<e.2
  · simpa [h,mem_edges] using he
  · have hgt:=lt_of_le_of_ne (le_of_not_gt h) (Ne.symm (G.ne_of_adj he))
    exact (mem_edges G _).mpr (by simpa [h] using And.intro he.symm hgt)

theorem orient_weight (e:V×V) : weight G (orient e)=weight G e := by
  unfold orient
  split
  · rfl
  · simp [weight,productWeight,mul_comm]

theorem orient_between_inj (L H:Finset V) (hdis:Disjoint L H) :
    Set.InjOn orient (↑(between G L H):Set (V×V)) := by
  intro e he f hf h
  obtain ⟨heL,heH,heA⟩:=(mem_between G).mp he
  obtain ⟨hfL,hfH,hfA⟩:=(mem_between G).mp hf
  have hfalse : ∀ v∈L,v∉H := Finset.disjoint_left.mp hdis
  unfold orient at h
  split at h <;> split at h
  · exact h
  · exact False.elim (hfalse e.1 heL (by rw [h]; exact hfH))
  · exact False.elim (hfalse f.1 hfL (by rw [←h]; exact heH))
  · exact Prod.swap_injective h

theorem combined_weight {M:Finset (V×V)} (hM:IsMatching G M) (L H:Finset V)
    (hdis:Disjoint L H) :
    (∑ e∈lowMatching M L,weight G e)+(∑ e∈between G L H,weight G e)≤randic G := by
  let F:=(between G L H).image orient
  have hF:F⊆edges G := by
    intro e he
    obtain ⟨f,hf,rfl⟩:=mem_image.mp he
    exact orient_mem_edges G ((mem_between G).mp hf).2.2
  have hLF: Disjoint (lowMatching M L) F := by
    rw [Finset.disjoint_left]
    intro e he hF
    obtain ⟨_,heL1,heL2⟩:=mem_filter.mp he
    obtain ⟨f,hf,rfl⟩:=mem_image.mp hF
    have hfH:=((mem_between G).mp hf).2.1
    have hn : ∀ v∈L,v∉H := Finset.disjoint_left.mp hdis
    unfold orient at heL1 heL2
    by_cases hp:f.1<f.2
    · rw [ite_eq_left hp] at heL2
      exact hn f.2 heL2 hfH
    · rw [ite_eq_right hp] at heL1
      exact hn f.2 heL1 hfH
  have hsum : (∑ e∈F,weight G e)=∑ e∈between G L H,weight G e := by
    unfold F
    rw [sum_image (orient_between_inj G L H hdis)]
    apply sum_congr rfl
    intro e _
    exact orient_weight G e
  rw [←hsum,←sum_union hLF]
  apply sum_le_sum_of_subset_of_nonneg (union_subset ((lowMatching_match G hM L).1) hF)
  intro e _ _
  exact weight_nonneg G e

end
end AkbariRandic
