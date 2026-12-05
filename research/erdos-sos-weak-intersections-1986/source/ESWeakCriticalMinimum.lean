module
public import ESWeakCriticalPeak
@[expose] public section
namespace ErdosSos1986
open Finset
open scoped Classical

/-- Weak domination compares actual optimum values without choosing any optimizer. -/
def WeakDominated {α:Type*} [DecidableEq α] (G H:Finset (Finset α)) : Prop :=
  ∀ F:Finset (Finset α), WeakOK G F → ∃ D,WeakOK H D ∧ F.card≤D.card

def CriticalAbove {α:Type*} [DecidableEq α] (G:Finset (Finset α)) : Prop :=
  ∀ E:Finset α,E.card=2→E∉G→¬ WeakDominated (insert E G) G

def CriticalBelow {α:Type*} [DecidableEq α] (G:Finset (Finset α)) : Prop :=
  ∀ E∈G,¬ WeakDominated G (G.erase E)

def CritMultipartite {α:Type*} [DecidableEq α] (G:Finset (Finset α)) : Prop :=
  ∃ c:α→Fin 4, ∀u v:α,u≠v→({u,v}∈G ↔ c u≠c v)

private theorem critNoK {α:Type*} [DecidableEq α] {G:Finset (Finset α)}
    (hk:¬GraphK4Free G) :∃Q:Finset α,Q.card=4 ∧ CritClique G Q := by
  classical
  by_contra hn
  apply hk
  intro Q hQ
  by_contra h
  apply hn
  refine ⟨Q,hQ,?_⟩
  intro a ha b hb hab
  by_contra hno
  exact h ⟨a,ha,b,hb,hab,hno⟩

private theorem critInsU {α:Type*} [DecidableEq α] {G:Finset (Finset α)} {E:Finset α}
    (hu:Uniform 2 G) (h2:E.card=2):Uniform 2 (insert E G) := by
  intro A h
  rcases mem_insert.mp h with he|ha
  · simpa only [he] using h2
  · exact hu A ha

private theorem critInsC {α:Type*} [DecidableEq α] {G:Finset (Finset α)} {q:ℕ}
    (c:α→Fin q) (hc:∀u v:α,u≠v→{u,v}∈G→c u≠c v) {a b:α} (hab:c a≠c b):
    GraphColorable q (insert {a,b} G) := by
  refine ⟨c,?_⟩
  intro u v huv he
  rcases mem_insert.mp he with he|he
  · have hu:u∈({a,b}:Finset α):=he ▸ mem_insert_self u {v}
    have hv:v∈({a,b}:Finset α):=he ▸ (by simp : v∈({u,v}:Finset α))
    simp only [mem_insert,mem_singleton] at hu hv
    rcases hu with hu|hu <;> rcases hv with hv|hv <;> subst_vars <;> tauto
  · exact hc _ _ huv he

theorem nine_critical_above_shape {α:Type*} [Fintype α] [DecidableEq α]
    {G:Finset (Finset α)} (hg:G.Nonempty) (hu:Uniform 2 G) (h9:G.card≤9)
    (ha:CriticalAbove G) : CritMultipartite G := by
  classical
  obtain ⟨E,hE⟩:=hg
  by_cases hk:GraphK4Free G
  · obtain ⟨c,hc⟩:=nine_edge_colorable G hu hk h9
    let j:Fin 3↪Fin 4:=Fin.castLEEmb (by decide)
    refine ⟨fun v=>j (c v),?_⟩
    intro u v huv
    constructor
    · intro he;exact fun h=>hc u v huv he (j.injective h)
    · intro hd
      by_contra hn
      have hcd:c u≠c v:=fun h=>hd (congrArg j h)
      have hi:=critInsC c hc hcd
      have h2:({u,v}:Finset α).card=2:=card_pair_eq_two_iff.mpr huv
      apply ha {u,v} h2 hn
      intro A hA
      obtain ⟨D,hD,hs⟩:=crit_edge_lower hE (hu E hE)
      refine ⟨D,hD,?_⟩
      rw [hs];exact three_color_weak_bound (critInsU hu h2) hi hA
  · obtain ⟨Q,h4,hq⟩:=critNoK hk
    obtain ⟨c,hc⟩:=nine_edge_four_colorable G hu h9
    refine ⟨c,?_⟩
    intro u v huv
    constructor
    · exact hc u v huv
    · intro hd
      by_contra hn
      have hi:=critInsC c hc hd
      have h2:({u,v}:Finset α).card=2:=card_pair_eq_two_iff.mpr huv
      apply ha {u,v} h2 hn
      intro A hA
      have hq':CritClique (insert {u,v} G) Q:=fun a hA b hB hne=>mem_insert_of_mem (hq a hA b hB hne)
      obtain ⟨D,hD,hs⟩:=crit4_lower hq h4
      refine ⟨D,hD,?_⟩
      rw [hs]
      exact crit4_upper (critInsU hu h2) hq' h4 hi hA

/-- Below-critical simple nonempty graphs on fewer than ten edges are
one edge, or exactly the edges of a single four-clique, with any number
of isolated ground vertices allowed. -/
theorem nine_critical_below_shape {α:Type*} [Fintype α] [DecidableEq α]
    {G:Finset (Finset α)} (hg:G.Nonempty) (hu:Uniform 2 G) (h9:G.card≤9)
    (hb:CriticalBelow G) :
    G.card=1 ∨ ∃Q:Finset α,Q.card=4 ∧ G=Q.powersetCard 2 := by
  classical
  by_cases hk:GraphK4Free G
  · left
    obtain ⟨E,hE⟩:=hg
    have hc:=nine_edge_colorable G hu hk h9
    have hs:G={E}:=by
      ext A
      constructor
      · intro hA
        by_contra hn
        have hne:A≠E:=fun he=>hn (mem_singleton.mpr he)
        apply hb A hA
        intro F hF
        obtain ⟨D,hD,hs⟩:=crit_edge_lower (mem_erase.mpr ⟨hne.symm,hE⟩ : E∈G.erase A) (hu E hE)
        refine ⟨D,hD,?_⟩
        rw [hs];exact three_color_weak_bound hu hc hF
      · intro h;simpa only [mem_singleton.mp h] using hE
    rw [hs,card_singleton]
  · right
    obtain ⟨Q,h4,hq⟩:=critNoK hk
    refine ⟨Q,h4,?_⟩
    have hc:=nine_edge_four_colorable G hu h9
    ext E
    constructor
    · intro hE
      apply mem_powersetCard.mpr
      refine ⟨?_,hu E hE⟩
      by_contra hn
      have hq':CritClique (G.erase E) Q := by
        intro a ha b hb hab
        apply mem_erase.mpr
        refine ⟨?_,hq a ha b hb hab⟩
        intro he
        apply hn
        rw [←he]
        intro x hx
        rcases mem_insert.mp hx with hx|hx
        · exact hx ▸ ha
        · exact (mem_singleton.mp hx) ▸ hb
      apply hb E hE
      intro F hF
      obtain ⟨D,hD,hs⟩:=crit4_lower hq' h4
      refine ⟨D,hD,?_⟩
      rw [hs];exact crit4_upper hu hq h4 hc hF
    · intro h
      obtain ⟨hsub,hc⟩:=mem_powersetCard.mp h
      obtain ⟨u,v,huv,he⟩:=card_eq_two.mp hc
      subst E
      exact hq u (hsub (by simp)) v (hsub (by simp)) huv

theorem problem4_small_critical_shapes {α:Type*} [Fintype α] [DecidableEq α]
    (G:Finset (Finset α)) (hg:G.Nonempty) (hu:Uniform 2 G) (h9:G.card≤9) :
    (CriticalAbove G→CritMultipartite G) ∧
    (CriticalBelow G→G.card=1 ∨ ∃Q:Finset α,Q.card=4 ∧ G=Q.powersetCard 2) :=
  ⟨nine_critical_above_shape hg hu h9,nine_critical_below_shape hg hu h9⟩

end ErdosSos1986
#print axioms ErdosSos1986.problem4_small_critical_shapes
