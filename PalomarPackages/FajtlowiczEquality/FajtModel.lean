module
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Card
@[expose] public section
namespace Fajtlowicz
open scoped BigOperators
universe fajtU
variable {V:Type fajtU} [hF : Fintype V] [hD : DecidableEq V]

def Independent (G:SimpleGraph V) (U:Finset V) : Prop :=
  ∀ u∈U,∀ v∈U,¬G.Adj u v

def Clique (G:SimpleGraph V) (U:Finset V) : Prop :=
  ∀ u∈U,∀ v∈U,u≠v→G.Adj u v

def MaxInd (G:SimpleGraph V) (U:Finset V) : Prop :=
  Independent G U ∧ ∀ S:Finset V,Independent G S→S.card≤U.card

def degree (G:SimpleGraph V) [hG : DecidableRel G.Adj] (v:V) : ℕ :=
  (Finset.univ.filter fun x=>G.Adj v x).card

noncomputable def alpha (G:SimpleGraph V) : ℕ := by
  classical
  exact ((Finset.univ:Finset (Finset V)).filter (Independent G)).sup Finset.card

noncomputable def omega (G:SimpleGraph V) : ℕ := by
  classical
  exact ((Finset.univ:Finset (Finset V)).filter (Clique G)).sup Finset.card

def maxDegree (G:SimpleGraph V) [hG : DecidableRel G.Adj] : ℕ :=
  Finset.univ.sup (degree G)

/-- Equality in the independence-number bound, in exact integer form. -/
def Tight (G:SimpleGraph V) [hG : DecidableRel G.Adj] : Prop :=
  alpha G*(maxDegree G+omega G+1)=2*Fintype.card V

def anchorSupport (G:SimpleGraph V) [hG : DecidableRel G.Adj] (U:Finset V) (a:V) : Finset V :=
  U.filter fun u=>a=u∨G.Adj a u

def privateClass (G:SimpleGraph V) [hG : DecidableRel G.Adj] (U:Finset V) (u:V) : Finset V :=
  Finset.univ.filter fun a=>anchorSupport G U a={u}

def sharedClass (G:SimpleGraph V) [hG : DecidableRel G.Adj] (U:Finset V) (u v:V) : Finset V :=
  Finset.univ.filter fun a=>anchorSupport G U a={u,v}

def sharedType (G:SimpleGraph V) [hG : DecidableRel G.Adj] (U:Finset V) (u a:V) : Finset V :=
  (privateClass G U u).filter fun x=>¬G.Adj a x

omit [Fintype V] [DecidableEq V] in
theorem independent_iff (G:SimpleGraph V) (U:Finset V) :
    Independent G U ↔ G.IsIndepSet (U:Set V) := by
  constructor
  · intro h u hu v hv hn
    exact h u hu v hv
  · intro h u hu v hv
    by_cases he:u=v
    · subst v; exact G.irrefl
    · exact h hu hv he

omit [Fintype V] [DecidableEq V] in
theorem clique_iff (G:SimpleGraph V) (U:Finset V) :
    Clique G U ↔ G.IsClique (U:Set V) := by
  rfl

omit [DecidableEq V] in
theorem degree_le_max (G:SimpleGraph V) [hG : DecidableRel G.Adj] (v:V) :
    degree G v≤maxDegree G := Finset.le_sup (Finset.mem_univ v)

omit [DecidableEq V] in
theorem clique_card_le (G:SimpleGraph V) {C:Finset V} (h:Clique G C) : C.card≤omega G := by
  classical
  exact Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)

omit [DecidableEq V] in
theorem indep_card_le (G:SimpleGraph V) {U:Finset V} (h:Independent G U) : U.card≤alpha G := by
  classical
  exact Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)

omit [DecidableEq V] in
theorem maxInd_exists (G:SimpleGraph V) : ∃ U:Finset V,MaxInd G U ∧ U.card=alpha G := by
  classical
  let S := (Finset.univ:Finset (Finset V)).filter (Independent G)
  have hs : S.Nonempty := ⟨∅,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp [Independent]⟩⟩
  obtain ⟨U,hU,hm⟩ := Finset.exists_mem_eq_sup S hs Finset.card
  have hi := (Finset.mem_filter.mp hU).2
  have he : U.card=alpha G := hm.symm
  exact ⟨U,⟨hi,fun T hT=>he ▸ indep_card_le G hT⟩,he⟩

omit [DecidableEq V] in
theorem maxInd_card {G:SimpleGraph V} {U:Finset V} (h:MaxInd G U) : U.card=alpha G := by
  apply le_antisymm (indep_card_le G h.1)
  obtain ⟨S,hS,he⟩ := maxInd_exists G
  exact he ▸ h.2 S hS.1

omit [Fintype V] [DecidableEq V] in
theorem independent_subset {G:SimpleGraph V}{U S:Finset V} (h:Independent G U) (hs:S⊆U) :
    Independent G S := fun u hu v hv=>h u (hs hu) v (hs hv)

omit [Fintype V] in
theorem support_mem {G:SimpleGraph V} [DecidableRel G.Adj] {U:Finset V} {a u:V} :
    u∈anchorSupport G U a ↔ u∈U∧(a=u∨G.Adj a u) := Finset.mem_filter

omit [Fintype V] in
theorem support_anchor {G:SimpleGraph V} [DecidableRel G.Adj] {U:Finset V}
    (hU:Independent G U) {u:V} (hu:u∈U) :
    anchorSupport G U u={u} := by
  ext x
  rw [support_mem,Finset.mem_singleton]
  constructor
  · rintro ⟨hx,hxu|hax⟩
    · exact hxu.symm
    · exact False.elim (hU u hu x hx hax)
  · rintro rfl; exact ⟨hu,Or.inl rfl⟩

omit [Fintype V] in
theorem maxInd_support_nonempty {G:SimpleGraph V} [DecidableRel G.Adj] {U:Finset V}
    (hU:MaxInd G U) (a:V) : (anchorSupport G U a).Nonempty := by
  by_contra! hn
  have he : anchorSupport G U a=∅ := hn
  have hnot : a∉U := by
    intro h
    have hx : a∈anchorSupport G U a := support_mem.mpr ⟨h,Or.inl rfl⟩
    simp [he] at hx
  have hadj : ∀u∈U,¬G.Adj a u := by
    intro u hu hh
    have hx : u∈anchorSupport G U a := support_mem.mpr ⟨hu,Or.inr hh⟩
    simp [he] at hx
  have hI : Independent G (insert a U) := by
    intro u hu v hv
    rcases Finset.mem_insert.mp hu with hu'|hu'
    · subst u
      rcases Finset.mem_insert.mp hv with hv'|hv'
      · subst v; exact G.irrefl
      · exact hadj v hv'
    · rcases Finset.mem_insert.mp hv with hv'|hv'
      · subst v; exact fun hh=>hadj u hu' (G.adj_symm hh)
      · exact hU.1 u hu' v hv'
  have hc := hU.2 _ hI
  rw [Finset.card_insert_of_notMem hnot] at hc
  omega

omit [Fintype V] [DecidableEq V] in
theorem maxInd_eq_card {G:SimpleGraph V}{U S:Finset V} (h:MaxInd G U)
    (hs:Independent G S) (hc:S.card=U.card) : MaxInd G S :=
  ⟨hs,fun T hT=>hc ▸ h.2 T hT⟩

end Fajtlowicz
