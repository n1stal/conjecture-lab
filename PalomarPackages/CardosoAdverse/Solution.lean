module
public import AdverseNearTransversal
@[expose] public section
namespace Cardoso
noncomputable section
open Finset
variable {V : Type*} [fV : Fintype V] [dV : DecidableEq V]
set_option linter.unusedSectionVars false

theorem stable_iff_indep (G : SimpleGraph V) (S : Finset V) :
    stableCard G S ↔ G.IsIndepSet (S : Set V) := by
  rw [SimpleGraph.isIndepSet_iff]
  constructor
  · intro h u hu v hv _
    exact h u hu v hv
  · intro h u hu v hv ha
    exact h hu hv (G.ne_of_adj ha) ha

theorem eigen_qform (G : SimpleGraph V) [dAdj : DecidableRel G.Adj] {S : Finset V}
    {x : V→ℝ} {lam : ℝ} (hs : supported S x)
    (he : ∀ u∈S,adjAction G x u=lam*x u) :
    qform G x=lam*(∑ u,(x u)^2) := by
  unfold qform
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  by_cases hu : u∈S
  · rw [he u hu]
    ring
  · simp [hs u hu]

theorem sq_sum_pos {x : V→ℝ} (hx : x≠0) : 0 < ∑ u,(x u)^2 := by
  obtain ⟨u,hu⟩ : ∃ u,x u≠0 := by
    by_contra! h
    exact hx (funext h)
  exact lt_of_lt_of_le (sq_pos_of_ne_zero hu) (Finset.single_le_sum (fun i _=>sq_nonneg (x i))
    (Finset.mem_univ u))

theorem least_unique (G : SimpleGraph V) [dAdj : DecidableRel G.Adj] {S : Finset V} {a b : ℝ}
    (ha : leastOn G S a) (hb : leastOn G S b) : a=b := by
  obtain ⟨⟨x,hs,hx,he⟩,ha'⟩ := ha
  obtain ⟨⟨y,ht,hy,hf⟩,hb'⟩ := hb
  have Hx := hb' x hs
  rw [eigen_qform G hs he] at Hx
  have Hy := ha' y ht
  rw [eigen_qform G ht hf] at Hy
  exact le_antisymm (le_of_mul_le_mul_right Hy (sq_sum_pos hy))
    (le_of_mul_le_mul_right Hx (sq_sum_pos hx))

theorem value_unique (G : SimpleGraph V) [dAdj : DecidableRel G.Adj] {S : Finset V} {τ a b : ℝ}
    (ha : valueOn G S τ a) (hb : valueOn G S τ b) : a=b := by
  obtain ⟨⟨x,hs,hx,he⟩,ha'⟩ := ha
  obtain ⟨⟨y,ht,hy,hf⟩,hb'⟩ := hb
  exact le_antisymm (he ▸ hb' x hs hx) (hf ▸ ha' y ht hy)

/-- Source convex-QP graph: its independence number equals the attained
quadratic optimum at minus the actual least adjacency eigenvalue. -/
def IsQGraph (G : SimpleGraph V) [dAdj : DecidableRel G.Adj] : Prop :=
  ∃ τ : ℝ, 0<τ ∧ leastOn G univ (-τ) ∧ valueOn G univ τ (G.indepNum : ℝ)

/-- Source adverse graph with integer least eigenvalue and QP optimum. -/
def IsAdverse (G : SimpleGraph V) [dAdj : DecidableRel G.Adj] : Prop :=
  ∃ τ ν : ℕ, adverseAt G τ ν

theorem adverse_qGraph_iff (G : SimpleGraph V) [dAdj : DecidableRel G.Adj] {τ ν : ℕ}
    (h : adverseAt G τ ν) : IsQGraph G ↔ G.indepNum=ν := by
  obtain ⟨hτ,_,hleast,hval,_⟩ := h
  constructor
  · rintro ⟨t,_,hL,hV⟩
    have ht := least_unique G hL hleast
    have ht' : t=(τ:ℝ) := by linarith
    subst t
    have hv := value_unique G hV hval
    exact_mod_cast hv
  · intro hn
    exact ⟨τ,by exact_mod_cast hτ,hleast,hn ▸ hval⟩

variable {q : ℕ} [nz : NeZero q]

theorem cyclic_indep_less (hq:6≤q) (he:Even q) : (latin q).indepNum<q := by
  obtain ⟨S,hS⟩ := (latin q).maximumIndepSet_exists
  rw [← (latin q).maximumIndepSet_card_eq_indepNum S hS]
  exact stable_lt hq he ((stable_iff_indep _ _).mpr hS.isIndepSet)

theorem cyclic_indep_exact (hq : 6≤q) (he : Even q) : (latin q).indepNum=q-1 := by
  have hu := cyclic_indep_less hq he
  obtain ⟨S,hS,hc⟩ := near_transversal he
  have hl := (stable_iff_indep _ _).mp hS
  have hbound := hl.card_le_indepNum
  omega

/-- Exact parameters of the infinite counterexample family. -/
theorem cyclic_parameters (hq : 6≤q) (he : Even q) :
    adverseAt (latin q) 3 q ∧ (latin q).indepNum=q-1 :=
  ⟨adverse_latin hq,cyclic_indep_exact hq he⟩

/-- Infinite family of counterexamples to Cardoso's conjecture: every even
cyclic Latin square graph of order at least six is adverse but not Q. -/
theorem cyclic_counterexamples (hq:6≤q) (he:Even q) :
    IsAdverse (latin q) ∧ ¬ IsQGraph (latin q) := by
  have H:=adverse_latin hq
  refine ⟨⟨3,q,H⟩,?_⟩
  rw [adverse_qGraph_iff _ H]
  exact Nat.ne_of_lt (cyclic_indep_less hq he)

/-- Cardoso Conjecture 4.2 is false for actual finite simple graphs. -/
theorem not_conjecture42 : ¬ (∀ (V : Type) [_fV : Fintype V] [_dV : DecidableEq V]
    (G : SimpleGraph V) [_dAdj : DecidableRel G.Adj], IsAdverse G → IsQGraph G) := by
  intro h
  have H := cyclic_counterexamples (q:=6) (by decide) (by decide)
  exact H.2 (h (Cell 6) (latin 6) H.1)

end
end Cardoso
#print axioms Cardoso.cyclic_counterexamples
#print axioms Cardoso.not_conjecture42

#print axioms Cardoso.cyclic_parameters
