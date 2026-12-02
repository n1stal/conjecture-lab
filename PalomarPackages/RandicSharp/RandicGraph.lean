module
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr

@[expose] public section
namespace AkbariRandic
open Finset
noncomputable section
set_option linter.unusedSectionVars false
universe u
variable {V : Type u} [fV : Fintype V] [oV : LinearOrder V]
variable (G : SimpleGraph V) [dAdj : DecidableRel G.Adj]

def edges : Finset (V×V) :=
  univ.filter fun e => G.Adj e.1 e.2 ∧ e.1<e.2

def revEdges : Finset (V×V) :=
  univ.filter fun e => G.Adj e.1 e.2 ∧ e.2<e.1

theorem mem_edges (e:V×V) : e∈edges G ↔ G.Adj e.1 e.2 ∧ e.1<e.2 := by simp [edges]
theorem mem_revEdges (e:V×V) : e∈revEdges G ↔ G.Adj e.1 e.2 ∧ e.2<e.1 := by simp [revEdges]

theorem disjoint_edges_rev : Disjoint (edges G) (revEdges G) := by
  rw [Finset.disjoint_left]
  intro e he hr
  exact ((mem_edges G e).mp he).2.not_gt ((mem_revEdges G e).mp hr).2

theorem edges_union_rev : edges G ∪ revEdges G = univ.filter (fun e:V×V=>G.Adj e.1 e.2) := by
  ext e
  simp only [mem_union,mem_edges,mem_revEdges,mem_filter,mem_univ,true_and]
  constructor
  · rintro (h|h) <;> exact h.1
  · intro h
    rcases lt_or_gt_of_ne (G.ne_of_adj h) with hlt|hlt
    · exact Or.inl ⟨h,hlt⟩
    · exact Or.inr ⟨h,hlt⟩

theorem rev_image : (edges G).image Prod.swap = revEdges G := by
  ext e
  rw [mem_image,mem_revEdges]
  constructor
  · rintro ⟨p,hp,rfl⟩
    obtain ⟨h,hh⟩:=(mem_edges G p).mp hp
    exact ⟨h.symm,hh⟩
  · intro h
    exact ⟨e.swap,(mem_edges G e.swap).mpr ⟨h.1.symm,h.2⟩,Prod.swap_swap _⟩

theorem card_rev : (revEdges G).card=(edges G).card := by
  rw [←rev_image,card_image_of_injective _ Prod.swap_injective]

theorem card_edges : (edges G).card=G.edgeFinset.card := by
  have h:=G.two_mul_card_edgeFinset
  rw [←edges_union_rev,card_union_of_disjoint (disjoint_edges_rev G),card_rev] at h
  omega

theorem degree_sum : (∑ v,(G.degree v:ℝ))=2*((edges G).card:ℝ) := by
  exact_mod_cast (show ∑ v,G.degree v=2*(edges G).card by rw [G.sum_degrees_eq_twice_card_edges,card_edges])

def productWeight (e:V×V) : ℝ := (G.degree e.1:ℝ)*(G.degree e.2:ℝ)
def weight (e:V×V) : ℝ := (Real.sqrt (productWeight G e))⁻¹

def randic : ℝ := ∑ e∈edges G,weight G e

def IsMatching (M:Finset (V×V)) : Prop :=
  M⊆edges G ∧ ∀ e∈M,∀ f∈M,e≠f → e.1≠f.1 ∧ e.1≠f.2 ∧ e.2≠f.1 ∧ e.2≠f.2

theorem prod_nonneg (e:V×V) : 0≤productWeight G e := by unfold productWeight; positivity

theorem weight_nonneg (e:V×V) : 0≤weight G e := by unfold weight; positivity

theorem product_pos {e:V×V} (he:e∈edges G) : 0<productWeight G e := by
  have h := ((mem_edges G e).mp he).1
  have h₁ : 0<G.degree e.1 := h.degree_pos_left
  have h₂ : 0<G.degree e.2 := h.degree_pos_right
  unfold productWeight
  positivity

theorem degree_product_bound :
    (∑ e∈edges G,productWeight G e)≤2*((edges G).card:ℝ)^2 := by
  have hswap : (∑ e∈revEdges G,productWeight G e)=(∑ e∈edges G,productWeight G e) := by
    rw [←rev_image,sum_image (fun _ _ _ _ h=>Prod.swap_injective h)]
    apply Finset.sum_congr rfl
    intro e _
    simp [productWeight,mul_comm]
  have hsum : (∑ e∈edges G∪revEdges G,productWeight G e) ≤ ∑ e:V×V,productWeight G e :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun e _ _=>prod_nonneg G e)
  rw [sum_union (disjoint_edges_rev G),hswap] at hsum
  have htotal : (∑ e:V×V,productWeight G e)=(2*((edges G).card:ℝ))^2 := by
    unfold productWeight
    rw [Fintype.sum_prod_type]
    calc
      _ = ∑ u:V, (G.degree u:ℝ)*(∑ v:V,(G.degree v:ℝ)) := by simp only [Finset.mul_sum]
      _ = _ := by rw [←Finset.sum_mul,degree_sum]; ring
  rw [htotal] at hsum
  nlinarith

theorem matching_degree_sum {M:Finset (V×V)} (hM:IsMatching G M) :
    (∑ e∈M,((G.degree e.1:ℝ)+(G.degree e.2:ℝ)))≤2*((edges G).card:ℝ) := by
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
  rw [←hsum,←degree_sum G]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _=>by positivity)

theorem weight_mul_sqrt {e:V×V} (he:e∈edges G) :
    weight G e * Real.sqrt (productWeight G e)=1 := by
  exact inv_mul_cancel₀ (Real.sqrt_pos.2 (product_pos G he)).ne'

theorem sum_weight_matching {M:Finset (V×V)} (hM:IsMatching G M) (hm:0<(edges G).card) :
    ((M.card:ℝ)^2)/((edges G).card:ℝ)≤∑ e∈M,weight G e := by
  have hs : (∑ e∈M,Real.sqrt (productWeight G e))≤(edges G).card := by
    have h := matching_degree_sum G hM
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
  apply (div_le_iff₀ (by exact_mod_cast hm)).2
  exact hc.trans (mul_le_mul_of_nonneg_left hs (sum_nonneg (fun _ _=>weight_nonneg G _)))

theorem sum_weight_subset {T:Finset (V×V)} (hT:T⊆edges G) (hm:0<(edges G).card) :
    (Real.sqrt (T.card:ℝ))^3/(Real.sqrt 2*((edges G).card:ℝ))≤∑ e∈T,weight G e := by
  by_cases ht:T.card=0
  · simp [Finset.card_eq_zero.mp ht]
  have htpos : 0<(T.card:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero ht
  have hmpos : 0<((edges G).card:ℝ) := by exact_mod_cast hm
  have h2 : 0<Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have h2sq : (Real.sqrt 2)^2=2 := Real.sq_sqrt (by norm_num)
  have hTsq : (Real.sqrt (T.card:ℝ))^2=T.card := Real.sq_sqrt htpos.le
  let A := ∑ e∈T,weight G e
  let B := ∑ e∈T,Real.sqrt (productWeight G e)
  have hA : 0≤A := sum_nonneg (fun e _=>weight_nonneg G e)
  have hB : 0≤B := sum_nonneg (fun _ _=>Real.sqrt_nonneg _)
  have hC : (∑ e∈T,productWeight G e)≤2*((edges G).card:ℝ)^2 :=
    (sum_le_sum_of_subset_of_nonneg hT (fun e _ _=>prod_nonneg G e)).trans (degree_product_bound G)
  have hc1 := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul T
    (r:=fun _=>(1:ℝ)) (f:=weight G) (g:=fun e=>Real.sqrt (productWeight G e))
    (fun e _=>weight_nonneg G e) (fun _ _=>Real.sqrt_nonneg _) (by
      intro e he
      rw [weight_mul_sqrt G (hT he)]
      norm_num)
  simp only [sum_const,nsmul_eq_mul,mul_one] at hc1
  change (T.card:ℝ)^2≤A*B at hc1
  have hc2 := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul T
    (r:=fun e=>Real.sqrt (productWeight G e)) (f:=fun _=>(1:ℝ)) (g:=productWeight G)
    (fun _ _=>by norm_num) (fun e _=>prod_nonneg G e) (by
      intro e _
      rw [Real.sq_sqrt (prod_nonneg G e),one_mul])
  simp only [sum_const,nsmul_eq_mul,mul_one] at hc2
  change B^2≤(T.card:ℝ)*(∑ e∈T,productWeight G e) at hc2
  have hc3 := hc2.trans (mul_le_mul_of_nonneg_left hC htpos.le)
  have hBbd : B≤Real.sqrt (T.card:ℝ)*Real.sqrt 2*((edges G).card:ℝ) := by
    apply (sq_le_sq₀ hB (by positivity)).mp
    rw [mul_pow,mul_pow,hTsq,h2sq]
    convert hc3 using 1; ring
  have hh := hc1.trans (mul_le_mul_of_nonneg_left hBbd hA)
  apply (div_le_iff₀ (mul_pos h2 hmpos)).2
  refine le_of_mul_le_mul_right (a:=Real.sqrt (T.card:ℝ)) ?_ (Real.sqrt_pos.2 htpos)
  calc
    (Real.sqrt (T.card:ℝ))^3 * Real.sqrt (T.card:ℝ) = ((Real.sqrt (T.card:ℝ))^2)^2 := by ring
    _ = (T.card:ℝ)^2 := by rw [hTsq]
    _ ≤ A * (Real.sqrt (T.card:ℝ)*Real.sqrt 2*(↑(edges G).card:ℝ)) := hh
    _ = _ := by ring

theorem split_bound {M:Finset (V×V)} (hM:IsMatching G M) (hm:0<(edges G).card) :
    (M.card:ℝ)^2/(edges G).card + (Real.sqrt (((edges G).card:ℝ)-(M.card:ℝ)))^3/
      (Real.sqrt 2*(edges G).card) ≤ randic G := by
  have h₁:=sum_weight_matching G hM hm
  have h₂:=sum_weight_subset G (T:=edges G \ M) sdiff_subset hm
  have hcard : ((edges G \ M).card:ℝ)=((edges G).card:ℝ)-(M.card:ℝ) := by
    rw [card_sdiff_of_subset hM.1,Nat.cast_sub (card_le_card hM.1)]
  rw [hcard] at h₂
  have hs := sum_sdiff hM.1 (f:=weight G)
  unfold randic
  linarith


def incident (v:V) : Finset (V×V) :=
  (edges G).filter fun e=>e.1=v ∨ e.2=v

theorem card_incident (v:V) : (incident G v).card=G.degree v := by
  rw [←G.card_neighborFinset_eq_degree]
  refine card_bij (fun e he=>if e.1=v then e.2 else e.1) ?_ ?_ ?_
  · intro e he
    obtain ⟨hE,hv⟩:=mem_filter.mp he
    have ha:=((mem_edges G e).mp hE).1
    rcases hv with h|h
    · rw [ite_eq_left h,G.mem_neighborFinset]
      exact h ▸ ha
    · have hne := G.ne_of_adj ha
      have hleft : e.1≠v := h ▸ hne
      rw [ite_eq_right hleft,G.mem_neighborFinset]
      exact h ▸ ha.symm
  · intro e he f hf h
    obtain ⟨hE,hv⟩:=mem_filter.mp he
    obtain ⟨hF,hw⟩:=mem_filter.mp hf
    have hE':= ((mem_edges G e).mp hE).2
    have hF':= ((mem_edges G f).mp hF).2
    rcases hv with h1|h1 <;> rcases hw with h2|h2
    · simp [h1,h2] at h
      exact Prod.ext (h1.trans h2.symm) h
    · have hne : f.1≠v := fun heq=>hF'.ne (heq.trans h2.symm)
      simp [h1,hne] at h
      exfalso
      rw [h1,h] at hE'
      rw [h2] at hF'
      exact hE'.not_gt hF'
    · have hne : e.1≠v := fun heq=>hE'.ne (heq.trans h1.symm)
      simp [hne,h2] at h
      exfalso
      rw [h1] at hE'
      rw [h2,←h] at hF'
      exact hE'.not_gt hF'
    · have hne : e.1≠v := fun heq=>hE'.ne (heq.trans h1.symm)
      have hnf : f.1≠v := fun heq=>hF'.ne (heq.trans h2.symm)
      simp [hne,hnf] at h
      exact Prod.ext h (h1.trans h2.symm)
  · intro w hw
    have ha := (G.mem_neighborFinset v w).mp hw
    rcases lt_or_gt_of_ne (G.ne_of_adj ha) with h|h
    · refine ⟨(v,w),?_,by simp⟩
      exact mem_filter.mpr ⟨(mem_edges G _).mpr ⟨ha,h⟩,Or.inl rfl⟩
    · refine ⟨(w,v),?_,by simp [h.ne]⟩
      exact mem_filter.mpr ⟨(mem_edges G _).mpr ⟨ha.symm,h⟩,Or.inr rfl⟩

theorem incident_union_inter {e:V×V} (he:e∈edges G) :
    incident G e.1 ∩ incident G e.2 = {e} := by
  have hlt:=((mem_edges G e).mp he).2
  ext f
  simp only [mem_inter,incident,mem_filter,mem_singleton]
  constructor
  · rintro ⟨⟨hf,h1|h1⟩,⟨_,h2|h2⟩⟩
    · exact False.elim (hlt.ne (h1.symm.trans h2))
    · exact Prod.ext h1 h2
    · have hlt' := ((mem_edges G f).mp hf).2
      rw [h2,h1] at hlt'
      exact False.elim (hlt'.not_gt hlt)
    · exact False.elim (hlt.ne (h1.symm.trans h2))
  · rintro rfl
    exact ⟨⟨he,Or.inl rfl⟩,⟨he,Or.inr rfl⟩⟩

theorem degree_pair_le {e:V×V} (he:e∈edges G) :
    G.degree e.1+G.degree e.2≤(edges G).card+1 := by
  have h:=card_union_add_card_inter (incident G e.1) (incident G e.2)
  rw [incident_union_inter G he,card_singleton,card_incident,card_incident] at h
  have hb : (incident G e.1 ∪ incident G e.2).card≤(edges G).card :=
    card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  omega

theorem degree_pair_le_matching {M:Finset (V×V)} (hM:IsMatching G M) (hk:2≤M.card)
    {e:V×V} (he:e∈M) : G.degree e.1+G.degree e.2≤(edges G).card := by
  obtain ⟨f,hf,hne⟩ : ∃ f∈M,f≠e := by
    by_contra! h
    have : M⊆{e} := fun x hx=>mem_singleton.mpr (h x hx)
    have hb:=card_le_card this
    simp at hb
    omega
  have hdis:=hM.2 e he f hf (Ne.symm hne)
  have hnot : f∉incident G e.1 ∪ incident G e.2 := by
    simp [incident,Ne.symm hdis.1,Ne.symm hdis.2.1,Ne.symm hdis.2.2.1,Ne.symm hdis.2.2.2]
  have h:=card_union_add_card_inter (incident G e.1) (incident G e.2)
  rw [incident_union_inter G (hM.1 he),card_singleton,card_incident,card_incident] at h
  have hb : (incident G e.1 ∪ incident G e.2).card <(edges G).card := by
    apply card_lt_card
    exact Finset.ssubset_iff_subset_ne.mpr ⟨union_subset (filter_subset _ _) (filter_subset _ _),
      fun hEq=>hnot (by rw [hEq]; exact hM.1 hf)⟩
  omega

theorem weight_of_degree_le {e:V×V} (he:e∈edges G) (t:ℝ) (ht:0<t)
    (hd:(G.degree e.1:ℝ)+G.degree e.2≤t) : 2/t≤weight G e := by
  have hs : Real.sqrt (productWeight G e)≤t/2 := by
    apply (Real.sqrt_le_iff).2
    refine ⟨by positivity,?_⟩
    unfold productWeight
    have ha : 0≤(G.degree e.1:ℝ)+(G.degree e.2:ℝ) := by positivity
    have hb: ((G.degree e.1:ℝ)+(G.degree e.2:ℝ))^2≤t^2 :=
      (sq_le_sq₀ ha ht.le).mpr hd
    nlinarith [sq_nonneg ((G.degree e.1:ℝ)-(G.degree e.2:ℝ))]
  have hp := Real.sqrt_pos.2 (product_pos G he)
  apply (div_le_iff₀ ht).2
  have hmul:=mul_le_mul_of_nonneg_left hs (weight_nonneg G e)
  rw [weight_mul_sqrt G he] at hmul
  linarith

theorem randic_nonneg : 0≤randic G := sum_nonneg (fun e _=>weight_nonneg G e)

theorem elementary_bound :
    2*((edges G).card:ℝ)/((edges G).card+1)≤randic G := by
  have hs : (∑ e∈edges G,(2:ℝ)/((edges G).card+1))≤randic G := by
    apply sum_le_sum
    intro e he
    apply weight_of_degree_le G he _ (by positivity)
    exact_mod_cast degree_pair_le G he
  simp only [sum_const,nsmul_eq_mul] at hs
  convert hs using 1; ring

theorem elementary_matching_bound {M:Finset (V×V)} (hM:IsMatching G M) (hk:2≤M.card) :
    2*(M.card:ℝ)/(edges G).card + 2*(((edges G).card:ℝ)-M.card)/((edges G).card+1) ≤ randic G := by
  have hm : 0<((edges G).card:ℝ) := by
    have := card_le_card hM.1
    exact_mod_cast (show 0<(edges G).card by omega)
  have h₁ : (∑ e∈M,(2:ℝ)/(edges G).card)≤∑ e∈M,weight G e := by
    apply sum_le_sum
    intro e he
    apply weight_of_degree_le G (hM.1 he) _ hm
    exact_mod_cast degree_pair_le_matching G hM hk he
  have h₂ : (∑ e∈edges G \ M,(2:ℝ)/((edges G).card+1))≤∑ e∈edges G \ M,weight G e := by
    apply sum_le_sum
    intro e he
    apply weight_of_degree_le G (sdiff_subset he) _ (by positivity)
    exact_mod_cast degree_pair_le G (sdiff_subset he)
  simp only [sum_const,nsmul_eq_mul] at h₁ h₂
  have hc : ((edges G \ M).card:ℝ)=((edges G).card:ℝ)-(M.card:ℝ) := by
    rw [card_sdiff_of_subset hM.1,Nat.cast_sub (card_le_card hM.1)]
  rw [hc] at h₂
  have hs:=sum_sdiff hM.1 (f:=weight G)
  unfold randic
  have h₁' : 2*(M.card:ℝ)/(edges G).card≤∑ e∈M,weight G e := by convert h₁ using 1; ring
  have h₂' : 2*(((edges G).card:ℝ)-M.card)/((edges G).card+1) ≤∑ e∈edges G \ M,weight G e := by
    convert h₂ using 1; ring
  linarith

end
end AkbariRandic
