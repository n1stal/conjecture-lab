module
public import EHPLowerBase

@[expose] public section
namespace ErdosHobbsPayan1982
open Finset
open scoped Classical
namespace Lower
variable {t:ℕ}

lemma private_nbr_clique (i:Label t)(k:Fin (t^8)) :
    Clique (graph t) (closedNbr (graph t) (pv i k)) := by
  intro u hu v hv
  have hu' := (closed_iff _ _).mp ((mem_closedNbr _).mp hu)
  have hv' := (closed_iff _ _).mp ((mem_closedNbr _).mp hv)
  apply (closed_iff _ _).mpr
  rcases u with u|(u|(u|u)) <;> rcases v with v|(v|(v|v)) <;>
    simp only [pv,rel] at hu' hv' ⊢ <;>
    grind [Endpoint,Share]

lemma private_maxClique_eq {C:Finset (Vtx t)} (h:MaxClique (graph t) C)
    {i:Label t}{k:Fin (t^8)}(hi:pv i k∈C) :
    C=closedNbr (graph t) (pv i k) :=
  maxClique_eq_closedNbr h hi (private_nbr_clique i k)

def NoPrivate (C:Finset (Vtx t)) : Prop := ∀i k,pv i k∉C

lemma clique_has_mode (ht:0<t) {C:Finset (Vtx t)}
    (h:Clique (graph t) C) :
    ∃Q:Mode t,∀p:Pair t,xv p∈C→InMode Q p := by
  classical
  let X : Finset (Pair t) := univ.filter (fun p=>xv p∈C)
  have hs : ∀p∈X,∀q∈X,Share p q := by
    intro p hp q hq
    exact (closed_iff (xv p) (xv q)).mp
      (h _ (mem_filter.mp hp).2 _ (mem_filter.mp hq).2)
  obtain ⟨Q,hQ⟩:=pair_clique_modes ht X hs
  exact ⟨Q,fun p hp=>hQ p (mem_filter.mpr ⟨mem_univ _,hp⟩)⟩

lemma forced_y {C:Finset (Vtx t)}(h:MaxClique (graph t) C)
    (hn:NoPrivate C){Q:Mode t}(hQ:∀p:Pair t,xv p∈C→InMode Q p)(i:Label t) :
    yv Q i∈C := by
  apply h.2
  intro u hu
  apply (closed_iff _ _).mpr
  rcases u with u|(u|(u|u))
  · exact False.elim (hn u.1 u.2 hu)
  · exact Or.inl (hQ u hu)
  · trivial
  · trivial

lemma forced_z_left {C:Finset (Vtx t)}(h:MaxClique (graph t) C)
    (hn:NoPrivate C){Q:Mode t}(hQ:∀p:Pair t,xv p∈C→InMode Q p)(R:Mode t) :
    zv Q R∈C := by
  apply h.2
  intro u hu
  apply (closed_iff _ _).mpr
  rcases u with u|(u|(u|u))
  · exact False.elim (hn u.1 u.2 hu)
  · exact Or.inl (hQ u hu)
  · trivial
  · trivial

lemma forced_z_right {C:Finset (Vtx t)}(h:MaxClique (graph t) C)
    (hn:NoPrivate C){Q:Mode t}(hQ:∀p:Pair t,xv p∈C→InMode Q p)(R:Mode t) :
    zv R Q∈C := by
  apply h.2
  intro u hu
  apply (closed_iff _ _).mpr
  rcases u with u|(u|(u|u))
  · exact False.elim (hn u.1 u.2 hu)
  · exact Or.inr (hQ u hu)
  · trivial
  · trivial

lemma private_contains_pair (i j:Label t)(k:Fin (t^8)) :
    xv (i,j)∈closedNbr (graph t) (pv i k) ∧
      xv (j,i)∈closedNbr (graph t) (pv i k) := by
  constructor
  · apply (mem_closedNbr _).mpr
    exact (closed_iff _ _).mpr (Or.inl rfl)
  · apply (mem_closedNbr _).mpr
    exact (closed_iff _ _).mpr (Or.inr rfl)

lemma private_contains_y (i:Label t)(k:Fin (t^8))(Q:Mode t) :
    yv Q i∈closedNbr (graph t) (pv i k) :=
  (mem_closedNbr _).mpr ((closed_iff _ _).mpr rfl)

/-- All inclusion-maximal cliques intersect in the actual graph.
The quantified maxima are not restricted to the designated mode cliques. -/
theorem graph_intersecting (ht:0<t) : IntersectingMaxCliques (graph t) := by
  classical
  intro A B hA hB
  by_cases ha:∃i:Label t,∃k:Fin (t^8),pv i k∈A
  · obtain ⟨i,k,hi⟩:=ha
    have hAe:=private_maxClique_eq hA hi
    by_cases hb:∃j:Label t,∃l:Fin (t^8),pv j l∈B
    · obtain ⟨j,l,hj⟩:=hb
      have hBe:=private_maxClique_eq hB hj
      refine ⟨xv (i,j),mem_inter.mpr ⟨?_,?_⟩⟩
      · rw [hAe]
        exact (private_contains_pair i j k).1
      · rw [hBe]
        exact (private_contains_pair j i l).2
    · have hn:NoPrivate B := by intro i k hi; exact hb ⟨i,k,hi⟩
      obtain ⟨Q,hQ⟩:=clique_has_mode ht hB.1
      refine ⟨yv Q i,mem_inter.mpr ⟨?_,forced_y hB hn hQ i⟩⟩
      rw [hAe]
      exact private_contains_y i k Q
  · have hnA:NoPrivate A := by intro i k hi; exact ha ⟨i,k,hi⟩
    obtain ⟨Q,hQ⟩:=clique_has_mode ht hA.1
    by_cases hb:∃j:Label t,∃l:Fin (t^8),pv j l∈B
    · obtain ⟨j,l,hj⟩:=hb
      have hBe:=private_maxClique_eq hB hj
      refine ⟨yv Q j,mem_inter.mpr ⟨forced_y hA hnA hQ j,?_⟩⟩
      rw [hBe]
      exact private_contains_y j l Q
    · have hnB:NoPrivate B := by intro i k hi; exact hb ⟨i,k,hi⟩
      obtain ⟨R,hR⟩:=clique_has_mode ht hB.1
      exact ⟨zv Q R,mem_inter.mpr ⟨forced_z_left hA hnA hQ R,
        forced_z_right hB hnB hR Q⟩⟩

end Lower
end ErdosHobbsPayan1982
