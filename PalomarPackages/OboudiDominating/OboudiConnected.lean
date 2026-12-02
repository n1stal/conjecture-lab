module

public import OboudiComponents
public import OboudiMinDom
public import OboudiParity
public import OboudiLeafCount

@[expose] public section

namespace Oboudi
open Finset Polynomial OboudiTrace
variable {V:Type*} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 0
noncomputable section

theorem d_top : d G (Fintype.card V)=1 := by
  rw [d_eq_filter]
  have he : ((Finset.univ:Finset V).powersetCard (Fintype.card V)).filter (Dom G)={Finset.univ} := by
    ext S
    simp only [mem_filter,mem_powersetCard,subset_univ,true_and,mem_singleton]
    constructor
    · intro h
      apply Finset.eq_univ_of_card
      exact h.1
    · rintro rfl
      exact ⟨card_univ,dom_univ G⟩
  rw [he,card_singleton]

theorem D_degree : (D G).natDegree=Fintype.card V := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    rw [coeff_D]
    have he : ((domSets G).filter (fun S:Finset V=>S.card=k))=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro S hS
      have hh := (mem_filter.mp hS).2
      have hle := Finset.card_le_univ S
      omega
    simp [d,he]
  · rw [coeff_D,d_top]; norm_num

theorem D_monic : (D G).Monic := by
  unfold Monic
  rw [leadingCoeff,D_degree,coeff_D,d_top]
  norm_num

theorem min_dom_exists : ∃ γ:ℕ, (∀ S:Finset V, Dom G S→γ≤S.card) ∧
    ∃ S:Finset V,Dom G S ∧ S.card=γ := by
  let A := (domSets G).image Finset.card
  have hA : A.Nonempty := by
    refine ⟨Fintype.card V,mem_image.mpr ⟨Finset.univ,?_ ,card_univ⟩⟩
    exact (mem_domSets G).mpr (dom_univ G)
  refine ⟨A.min' hA,?_ ,?_⟩
  · intro S hS
    apply Finset.min'_le A
    exact mem_image.mpr ⟨S,(mem_domSets G).mpr hS,rfl⟩
  · obtain ⟨S,hS,hEq⟩ := mem_image.mp (Finset.min'_mem A hA)
    exact ⟨S,(mem_domSets G).mp hS,hEq⟩

theorem d_pos_of_exists {γ:ℕ} (h:∃ S:Finset V,Dom G S ∧ S.card=γ) : 0<d G γ := by
  obtain ⟨S,hS,hcard⟩ := h
  exact Finset.card_pos.mpr ⟨S,mem_filter.mpr ⟨(mem_domSets G).mpr hS,hcard⟩⟩

theorem d_low {γ k:ℕ} (hmin:∀ S:Finset V,Dom G S→γ≤S.card) (hk:k<γ) : d G k=0 := by
  apply Finset.card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro S hS
  obtain ⟨hdom,hcard⟩ := mem_filter.mp hS
  have hle := hmin S ((mem_domSets G).mp hdom)
  omega

theorem connected_classification (hC:G.Connected) (hn:3≤Fintype.card V)
    (hs:(overR (D G)).Splits) :
    ∀ w∈nonleafSet G, (pendants G w).card=1 ∨ (pendants G w).card=2 := by
  let n := Fintype.card V
  have hI := connected_no_isolates G hC (by omega)
  have hNA := connected_no_leaf_adj G hC hn
  obtain ⟨γ,hmin,hγex⟩ := min_dom_exists G
  have hγle : γ≤n := by simpa [n] using hmin Finset.univ (dom_univ G)
  have hm := d_pos_of_exists G hγex
  have hcnt := min_dom_lower G hI γ hmin hγex
  obtain ⟨u,v,hγ,hn2,hm2,hfac⟩ :=
    classify_poly (D G) n γ (d G γ) (D_monic G) (D_degree G) (by omega) hγle hs
      (fun i=>by rw [coeff_D]; positivity)
      (fun i hi=>by rw [coeff_D,d_low G hmin hi]; simp)
      (coeff_D G γ) hm
      (by rw [coeff_D,d_pred G hI (by omega)]) (D_eval_neg_one_ne_zero G) hcnt
  have htop2 := d_pred_two G hI hNA (by omega)
  have hcoeff : (D G).coeff (n-2)+((leafSet G).card:ℤ)=(n.choose 2:ℕ) := by
    rw [coeff_D]
    exact_mod_cast htop2
  have hℓ := leaf_count (D G) n γ u v (leafSet G).card (by omega) (D_degree G) hn2 hfac hcoeff
  apply recover_graph G hI hNA u v hn2 hℓ
  · intro S hS
    rw [←hγ]
    exact hmin S hS
  · rw [←hγ]
    exact hm2

#print axioms connected_classification
end
end Oboudi
