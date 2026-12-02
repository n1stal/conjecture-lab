module
public import FajtModel
@[expose] public section
namespace Fajtlowicz
open scoped BigOperators
variable {V:Type*} [DecidableEq V]
variable {G:SimpleGraph V} [DecidableRel G.Adj] {U:Finset V}

theorem replace_indep_card (hU:Independent G U) (R B:Finset V)
    (hR:R⊆U) (hB:Independent G B) (hs:∀ b∈B,anchorSupport G U b⊆R) :
    Independent G ((U\R)∪B) ∧ ((U\R)∪B).card+B.card*0=U.card-R.card+B.card := by
  have hcross : ∀ a∈U\R, ∀ b∈B, a≠b ∧ ¬G.Adj a b := by
    intro a ha b hb
    obtain ⟨hau,har⟩ := Finset.mem_sdiff.mp ha
    constructor
    · intro he
      exact har (hs b hb (support_mem.mpr ⟨hau,Or.inl he.symm⟩))
    · intro hh
      exact har (hs b hb (support_mem.mpr ⟨hau,Or.inr (G.adj_symm hh)⟩))
  have hdis : Disjoint (U\R) B := Finset.disjoint_left.mpr (fun a ha hb=>(hcross a ha a hb).1 rfl)
  constructor
  · intro a ha b hb
    rcases Finset.mem_union.mp ha with ha|ha <;> rcases Finset.mem_union.mp hb with hb|hb
    · exact hU a (Finset.mem_sdiff.mp ha).1 b (Finset.mem_sdiff.mp hb).1
    · exact (hcross a ha b hb).2
    · exact fun hh=>(hcross b hb a ha).2 (G.adj_symm hh)
    · exact hB a ha b hb
  · simp [Finset.card_union_of_disjoint hdis,Finset.card_sdiff_of_subset hR]

theorem replace_no_larger (hU:MaxInd G U) (R B:Finset V)
    (hR:R⊆U) (hB:Independent G B) (hs:∀ b∈B,anchorSupport G U b⊆R) :
    B.card≤R.card := by
  have h := replace_indep_card hU.1 R B hR hB hs
  have hc := hU.2 _ h.1
  have hr := Finset.card_le_card hR
  omega

theorem replace_max (hU:MaxInd G U) (R B:Finset V)
    (hR:R⊆U) (hB:Independent G B) (hs:∀ b∈B,anchorSupport G U b⊆R)
    (he:B.card=R.card) : MaxInd G ((U\R)∪B) := by
  have h := replace_indep_card hU.1 R B hR hB hs
  apply maxInd_eq_card hU h.1
  have hr := Finset.card_le_card hR
  omega

omit [DecidableRel G.Adj] in
theorem independent_pair {a b:V} (h:¬G.Adj a b) : Independent G {a,b} := by
  intro x hx y hy
  simp only [Finset.mem_insert,Finset.mem_singleton] at hx hy
  rcases hx with rfl|rfl
  · rcases hy with rfl|rfl
    · exact G.irrefl
    · exact h
  · rcases hy with rfl|rfl
    · exact fun hh=>h (G.adj_symm hh)
    · exact G.irrefl

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem independent_single (a:V) : Independent G {a} := by
  intro x hx y hy
  rw [Finset.mem_singleton] at hx hy
  subst x; subst y
  exact G.irrefl

variable [Fintype V]

@[simp] theorem mem_private {u a:V} :
    a∈privateClass G U u ↔ anchorSupport G U a={u} := by simp [privateClass]
@[simp] theorem mem_shared {u v a:V} :
    a∈sharedClass G U u v ↔ anchorSupport G U a={u,v} := by simp [sharedClass]

theorem shared_symm (u v:V) : sharedClass G U u v=sharedClass G U v u := by
  ext a
  simp [Finset.pair_comm]

theorem private_anchor (hU:Independent G U) {u:V} (hu:u∈U) :
    u∈privateClass G U u := mem_private.mpr (support_anchor hU hu)

theorem private_clique (hU:MaxInd G U) {u:V} (hu:u∈U) :
    Clique G (privateClass G U u) := by
  intro x hx y hy hne
  by_contra hxy
  have hc := replace_no_larger hU {u} {x,y}
    (by simpa using hu) (independent_pair hxy) (by
      intro b hb
      simp only [Finset.mem_insert,Finset.mem_singleton] at hb
      rcases hb with rfl|rfl
      · rw [mem_private.mp hx]
      · rw [mem_private.mp hy])
  simp [hne] at hc

theorem private_swap (hU:MaxInd G U) {u x:V} (hu:u∈U) (hx:x∈privateClass G U u) :
    MaxInd G ((U\{u})∪{x}) := by
  exact replace_max hU _ _ (by simpa using hu) (independent_single x) (by
    intro b hb
    rw [Finset.mem_singleton] at hb
    subst b
    rw [mem_private.mp hx]) rfl

theorem shared_anchor_ne {u v a:V} (hU:Independent G U) (huv:u≠v)
    (ha:a∈sharedClass G U u v) : a∉U := by
  intro hau
  have hh := mem_shared.mp ha
  rw [support_anchor hU hau] at hh
  have hc := congrArg Finset.card hh
  simp [huv] at hc

theorem shared_adj_anchors {u v a:V} (hU:Independent G U) (huv:u≠v)
    (ha:a∈sharedClass G U u v) : G.Adj a u ∧ G.Adj a v := by
  have he := mem_shared.mp ha
  have hau : u∈anchorSupport G U a := by simp [he]
  have hav : v∈anchorSupport G U a := by simp [he]
  have han := shared_anchor_ne hU huv ha
  obtain ⟨hu,hu'⟩ := support_mem.mp hau
  obtain ⟨hv,hv'⟩ := support_mem.mp hav
  exact ⟨hu'.resolve_left (fun h=>han (h.symm ▸ hu)),
    hv'.resolve_left (fun h=>han (h.symm ▸ hv))⟩

theorem shared_swap (hU:MaxInd G U) {u v a x:V} (hu:u∈U) (hv:v∈U)
    (huv:u≠v) (ha:a∈sharedClass G U u v) (hx:x∈privateClass G U u)
    (hax:¬G.Adj x a) :
    MaxInd G ((U\{u,v})∪{x,a}) := by
  have hxa : x≠a := by
    intro he
    subst x
    have hh := (mem_private.mp hx).symm.trans (mem_shared.mp ha)
    have hc := congrArg Finset.card hh
    simp [huv] at hc
  apply replace_max hU _ _ (by intro b hb; simp only [Finset.mem_insert,Finset.mem_singleton] at hb; rcases hb with rfl|rfl; exact hu; exact hv) (independent_pair hax)
  · intro b hb
    simp only [Finset.mem_insert,Finset.mem_singleton] at hb
    rcases hb with rfl|rfl
    · rw [mem_private.mp hx]; simp
    · rw [mem_shared.mp ha]
  · simp [huv,hxa]

end Fajtlowicz
