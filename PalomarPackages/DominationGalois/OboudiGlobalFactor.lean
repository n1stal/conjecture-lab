module
public import OboudiGlobal

@[expose] public section
namespace Oboudi
open Finset Polynomial OboudiTrace
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
noncomputable section
variable {V:Type*} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj]

theorem D_no_edges (h:∀ x y:V,¬G.Adj x y) : D G=X^Fintype.card V := by
  have he : domSets G={Finset.univ} := by
    ext S
    rw [mem_domSets G,mem_singleton]
    constructor
    · intro hs
      apply Finset.eq_univ_of_forall
      intro v
      rcases hs v with hv|⟨w,hw,ha⟩
      · exact hv
      · exact (h v w ha).elim
    · rintro rfl
      exact dom_univ G
  simp [D,he]

theorem no_isolates_factor (hI:NoIsolates G) (hs:(overR (D G)).Splits) :
    ∃ γ u v:ℕ, D G=X^γ*(X+2)^u*(X^2+3*X+1)^v := by
  let n:=Fintype.card V
  by_cases hn: n=0
  · have hdeg:(D G).natDegree=0 := by rw [D_degree]; exact hn
    have hC : D G=1 := by
      rw [eq_C_of_natDegree_eq_zero hdeg]
      have hm := (D_monic G).leadingCoeff
      rw [leadingCoeff,hdeg] at hm
      simp [hm]
    exact ⟨0,0,0,by simp [hC]⟩
  · have hn':1≤n := by omega
    obtain ⟨γ,hmin,hγex⟩ := min_dom_exists G
    have hγle : γ≤n := by simpa [n] using hmin Finset.univ (dom_univ G)
    have hm := d_pos_of_exists G hγex
    have hcnt := min_dom_lower G hI γ hmin hγex
    obtain ⟨u,v,_,_,_,hfac⟩ :=
      classify_poly (D G) n γ (d G γ) (D_monic G) (D_degree G) hn' hγle hs
       (fun i=>by rw [coeff_D]; positivity)
       (fun i hi=>by rw [coeff_D,d_low G hmin hi]; simp)
       (coeff_D G γ) hm (by rw [coeff_D,d_pred G hI hn'])
       (D_eval_neg_one_ne_zero G) hcnt
    exact ⟨γ,u,v,hfac⟩

theorem global_factor (hs:(overR (D G)).Splits) :
    ∃ a u v:ℕ,D G=X^a*(X+2)^u*(X^2+3*X+1)^v := by
  classical
  let S:Set V := {x|¬Isolated G x}
  letI : Fintype ↑S := Fintype.ofFinite _
  letI : Fintype ↑Sᶜ := Fintype.ofFinite _
  have hCross : ∀ x∈S,∀ y∉S,¬G.Adj x y := by
    intro x hx y hy ha
    have hi : Isolated G y := by
      by_contra h
      exact hy h
    exact hi x (G.adj_symm ha)
  have hD := D_split G S hCross
  have hEmpty : ∀ x y:↑Sᶜ,¬(G.induce Sᶜ).Adj x y := by
    intro x y ha
    have hix : Isolated G x.val := by
      by_contra h
      exact x.property h
    exact hix y.val ha
  have hI : NoIsolates (G.induce S) := by
    intro x
    have hx : ¬Isolated G x.val := x.property
    unfold Isolated at hx
    push Not at hx
    obtain ⟨y,hy⟩ := hx
    have hyS : y∈S := by
      intro hi
      exact hi x.val (G.adj_symm hy)
    exact ⟨⟨y,hyS⟩,hy⟩
  have hdiv : overR (D (G.induce S))∣overR (D G) := by
    refine ⟨overR (D (G.induce Sᶜ)),?_⟩
    rw [hD]
    exact Polynomial.map_mul _
  have hsS := hs.of_dvd ((D_monic G).map _).ne_zero hdiv
  obtain ⟨γ,u,v,h⟩ := no_isolates_factor (G.induce S) hI hsS
  refine ⟨γ+Fintype.card ↑Sᶜ,u,v,?_⟩
  rw [hD,h,D_no_edges _ hEmpty,pow_add]
  ring

#print axioms global_factor
end
end Oboudi
