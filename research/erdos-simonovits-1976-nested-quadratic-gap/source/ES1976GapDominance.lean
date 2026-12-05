module
public import ES1976GapBase
public import ES1976GapKST
public import ES1976GapRandomLower
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section
noncomputable section
namespace ErdosSimonovits1976
open Finset Set Function Filter SimpleGraph
open scoped BigOperators Classical Topology SimpleGraph

/-- Isolate a finite set of vertices by deleting only edges, keeping the
original native vertex type. At most |S|·|V| edges are lost. -/
theorem isolate_vertices {V : Type*} [Fintype V] (G : SimpleGraph V)
    (S : Finset V) :
    ∃ G' : SimpleGraph V, G' ≤ G ∧
      (∀ v ∈ S, ∀ w, ¬ G'.Adj v w) ∧
      G.edgeFinset.card ≤ G'.edgeFinset.card + S.card * Fintype.card V := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨G, le_rfl, by simp, by simp⟩
  | @insert v S hv ih =>
    obtain ⟨G', hG', hi, hc⟩ := ih
    let J := G'.deleteIncidenceSet v
    have hJ : J ≤ G' := G'.deleteIncidenceSet_le v
    have hdegree : G'.degree v ≤ Fintype.card V := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_le_univ _
    have hdegree' : G'.degree v ≤ G'.edgeFinset.card :=
      G'.degree_le_card_edgeFinset v
    have hcard : J.edgeFinset.card = G'.edgeFinset.card - G'.degree v :=
      G'.card_edgeFinset_deleteIncidenceSet v
    have hcost : G'.edgeFinset.card ≤ J.edgeFinset.card + Fintype.card V := by omega
    refine ⟨J,hJ.trans hG',?_,?_⟩
    · intro u hu w hadj
      rcases Finset.mem_insert.mp hu with huv | hu
      · subst u
        exact (SimpleGraph.deleteIncidenceSet_adj.mp hadj).2.1 rfl
      · exact hi u hu w (hJ hadj)
    · rw [Finset.card_insert_of_notMem hv, Nat.add_mul, one_mul]
      simp only [SimpleGraph.edgeFinset_card,Set.fintypeCard_eq_ncard] at hc hcost ⊢
      omega

/-- A strict extremal-number gap makes adjoining a smaller component
irrelevant to the exact extremal number. The smaller graph must have no
isolated vertices so that it cannot use the vertices just isolated. -/
theorem disjoint_ex_eq_of_gap {U V : Type*} [Fintype U] [Fintype V]
    (C : SimpleGraph U) (H : SimpleGraph V) (hH : NoIsolated H)
    {n : ℕ}
    (hgap : SimpleGraph.extremalNumber n H + Fintype.card U*n <
      SimpleGraph.extremalNumber n C) :
    SimpleGraph.extremalNumber n (C ⊕g H) =
      SimpleGraph.extremalNumber n C := by
  classical
  have hcont : C ⊑ C ⊕g H :=
    ⟨(SimpleGraph.Embedding.sumInl : C ↪g C ⊕g H).toCopy⟩
  apply le_antisymm _ hcont.extremalNumber_le
  have hall : ∀ ⦃G : SimpleGraph (Fin n)⦄ [DecidableRel G.Adj],
      (C ⊕g H).Free G → G.edgeFinset.card ≤ SimpleGraph.extremalNumber n C := by
    intro G _ hfree
    by_contra h
    have hgt : SimpleGraph.extremalNumber n C < G.edgeFinset.card :=
      lt_of_not_ge h
    have hcopy : C ⊑ G := SimpleGraph.IsContained.of_extremalNumber_lt_card_edgeFinset
      (by simpa only [Fintype.card_fin] using hgt)
    obtain ⟨f⟩ := hcopy
    let S : Finset (Fin n) := Finset.univ.image (fun u : U => f u)
    have hS : S.card = Fintype.card U := by
      dsimp only [S]
      have hf : Function.Injective (fun u : U => f u) := f.injective
      rw [Finset.card_image_of_injective _ hf, Finset.card_univ]
    obtain ⟨J,hJG,hiso,hcost⟩ := isolate_vertices G S
    rw [hS,Fintype.card_fin] at hcost
    have hmore : SimpleGraph.extremalNumber n H < J.edgeFinset.card := by
      simp only [SimpleGraph.edgeFinset_card,Set.fintypeCard_eq_ncard] at hcost hgt ⊢
      omega
    have hcopy' : H ⊑ J := SimpleGraph.IsContained.of_extremalNumber_lt_card_edgeFinset
      (by simpa only [Fintype.card_fin] using hmore)
    obtain ⟨g⟩ := hcopy'
    have hnon (v : V) : g v ∉ S := by
      intro hm
      obtain ⟨w, hw⟩ := hH v
      exact hiso (g v) hm (g w) (g.toHom.map_rel' hw)
    have hmem (u : U) : f u ∈ S :=
      Finset.mem_image.mpr ⟨u,Finset.mem_univ u,rfl⟩
    let phi : U ⊕ V → Fin n := Sum.elim f g
    have hp : Function.Injective phi := by
      intro x y hxy
      cases x with
      | inl u =>
        cases y with
        | inl v => exact congrArg Sum.inl (f.injective hxy)
        | inr v =>
          exfalso
          change f u = g v at hxy
          exact hnon v (hxy ▸ hmem u)
      | inr u =>
        cases y with
        | inl v =>
          exfalso
          change g u = f v at hxy
          exact hnon u (hxy.symm ▸ hmem v)
        | inr v => exact congrArg Sum.inr (g.injective hxy)
    let combined : SimpleGraph.Copy (C ⊕g H) G :=
      { toHom :=
          { toFun := phi
            map_rel' := by
              intro x y hxy
              cases x <;> cases y
              · exact f.toHom.map_rel' hxy
              · simp at hxy
              · simp at hxy
              · exact hJG (g.toHom.map_rel' hxy) }
        injective' := hp }
    exact hfree ⟨combined⟩
  have hle := (SimpleGraph.extremalNumber_le_iff
    (V := Fin n) (C ⊕g H) (SimpleGraph.extremalNumber n C)).2 hall
  simpa only [Fintype.card_fin] using hle

/-- The classical exponent separation for the two complete bipartite
components, with the full edge deletion cost included. -/
theorem eventual_component_gap (t q : ℕ) (ht : 2 ≤ t) (hq : t ≤ q) :
    ∀ᶠ n : ℕ in atTop,
      SimpleGraph.extremalNumber n (KB t q) + (4*t)*n <
        SimpleGraph.extremalNumber n (KB (2*t) (2*t)) := by
  obtain ⟨c,hc,hlo⟩ := bipartite_ex_lower (2*t) (by omega)
  obtain ⟨D,hD,hup⟩ := bipartite_ex_upper t q ht hq
  let a : ℝ := 2-2/(((2*t:ℕ):ℝ)+1)
  let b : ℝ := 2-1/(t:ℝ)
  have htR : (2:ℝ) ≤ t := by exact_mod_cast ht
  have htpos : (0:ℝ) < t := by linarith
  have hdpos : 0 < ((2*t:ℕ):ℝ)+1 := by positivity
  have hcmp : (2:ℝ)/(((2*t:ℕ):ℝ)+1) < 1/(t:ℝ) := by
    apply (div_lt_div_iff₀ hdpos htpos).2
    push_cast
    linarith
  have hdiff : 0 < a-b := by dsimp [a,b]; linarith
  have hb : 1 ≤ b := by
    have h1 : (1:ℝ)/(t:ℝ) ≤ 1 := (div_le_iff₀ htpos).2 (by linarith)
    dsimp [b]
    linarith
  have hlim : Tendsto (fun n : ℕ => (n:ℝ)^(a-b)) atTop atTop :=
    (tendsto_rpow_atTop hdiff).comp tendsto_natCast_atTop_atTop
  have hbig : ∀ᶠ n : ℕ in atTop,
      (D + (4:ℝ)*t + 1)/c ≤ (n:ℝ)^(a-b) :=
    hlim.eventually (eventually_ge_atTop _)
  filter_upwards [hlo,hup,hbig,eventually_ge_atTop (1:ℕ)] with n hL hU hB hn
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0:ℝ) < n := by linarith
  have hnle : (n:ℝ) ≤ (n:ℝ)^b := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hnR hb
  have hmul : D+(4:ℝ)*t+1 ≤ c*(n:ℝ)^(a-b) := by
    simpa only [mul_comm] using (div_le_iff₀ hc).mp hB
  have hstrict : D+(4:ℝ)*t < c*(n:ℝ)^(a-b) := by linarith
  have hpow : 0 < (n:ℝ)^b := Real.rpow_pos_of_pos hnpos _
  have hresult : (SimpleGraph.extremalNumber n (KB t q):ℝ) + (4:ℝ)*t*n <
      (SimpleGraph.extremalNumber n (KB (2*t) (2*t)):ℝ) := calc
    _ ≤ D*(n:ℝ)^b + ((4:ℝ)*t)*(n:ℝ)^b :=
      add_le_add hU (mul_le_mul_of_nonneg_left hnle (by positivity))
    _ = (D+(4:ℝ)*t)*(n:ℝ)^b := by ring
    _ < (c*(n:ℝ)^(a-b))*(n:ℝ)^b := mul_lt_mul_of_pos_right hstrict hpow
    _ = c*(n:ℝ)^a := by
      rw [mul_assoc, ← Real.rpow_add hnpos, sub_add_cancel]
    _ ≤ _ := hL
  exact_mod_cast hresult

/-- Exact eventual equivalence of the dominant component with its union
with any of the prescribed smaller complete bipartite graphs. -/
theorem eventual_union_equiv (t q : ℕ) (ht : 2 ≤ t) (hq : t ≤ q) :
    ∀ᶠ n : ℕ in atTop,
      SimpleGraph.extremalNumber n (KB (2*t) (2*t) ⊕g KB t q) =
        SimpleGraph.extremalNumber n (KB (2*t) (2*t)) := by
  filter_upwards [eventual_component_gap t q ht hq] with n hn
  apply disjoint_ex_eq_of_gap _ _ (KB_noIsolated (by omega) (by omega))
  simpa only [Fintype.card_sum,Fintype.card_fin,
    show 2*t+2*t=4*t by omega] using hn

end ErdosSimonovits1976
