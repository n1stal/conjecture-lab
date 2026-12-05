module
public import ESWeakSmallSixColor
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section
namespace ErdosSos1986
open Finset
open scoped Classical

/-- Actual support and incident-edge count, with isolated vertices allowed. -/
def graphSupport {α:Type*} [DecidableEq α] (G:Finset (Finset α)) : Finset α := G.biUnion id

def graphIncident {α:Type*} [DecidableEq α] (G:Finset (Finset α)) (v:α) : ℕ :=
  (G.filter (fun E=>v∈E)).card

def graphNeighbors {α:Type*} [Fintype α] [DecidableEq α]
    (G:Finset (Finset α)) (v:α) : Finset α :=
  univ.filter (fun u=>u≠v ∧ {u,v}∈G)

lemma graph_neighbors_le_incident {α:Type*} [Fintype α] [DecidableEq α]
    (G:Finset (Finset α)) (v:α) : (graphNeighbors G v).card≤graphIncident G v := by
  classical
  unfold graphIncident
  apply card_le_card_of_injOn (fun u:α=>({u,v}:Finset α))
  · intro u hu
    have hh: u≠v ∧ ({u,v}:Finset α)∈G := (mem_filter.mp hu).2
    exact mem_filter.mpr ⟨hh.2,by simp⟩
  · intro u hu w hw he
    have huv:u≠v := ((mem_filter.mp hu).2).1
    change ({u,v}:Finset α)={w,v} at he
    have hmem:u∈({w,v}:Finset α) := by rw [←he];simp
    rcases mem_insert.mp hmem with h|h
    · exact h
    · exact False.elim (huv (mem_singleton.mp h))

/-- A finite graph whose nonisolated vertices all have degree at least
three and which has at most nine edges has at most six such vertices. -/
lemma graph_small_support {α:Type*} [DecidableEq α] {G:Finset (Finset α)}
    (hU:Uniform 2 G) (hE:G.card≤9) (hd:∀ v∈graphSupport G,3≤graphIncident G v) :
    (graphSupport G).card≤6 := by
  classical
  have h:=Finset.le_sum_card_inter (s:=graphSupport G) (B:=G) (n:=3) hd
  have hsum:(∑ E∈G,((graphSupport G)∩E).card)=2*G.card := by
    calc
      _=∑ E∈G,2 := by
        apply sum_congr rfl
        intro E hE'
        have hsub:E⊆graphSupport G := by
          intro v hv
          exact mem_biUnion.mpr ⟨E,hE',hv⟩
        rw [inter_eq_right.mpr hsub,hU E hE']
      _=2*G.card := by simp [Nat.mul_comm]
  rw [hsum] at h
  omega

/-- A proper coloring of the graph after deleting a vertex of degree at
most two extends to a proper 3-coloring of the original graph. -/
lemma graph_extend_three {α:Type*} [Fintype α] [DecidableEq α]
    {G:Finset (Finset α)} {v:α} (hd:graphIncident G v≤2)
    (hC:GraphColorable 3 (G.filter (fun E=>v∉E))) : GraphColorable 3 G := by
  classical
  obtain ⟨c,hc⟩:=hC
  let U:=graphNeighbors G v
  let V:=U.image c
  have hV:V.card≤2 := (card_image_le.trans ((graph_neighbors_le_incident G v).trans hd))
  obtain ⟨z,hz,hz'⟩:=exists_mem_notMem_of_card_lt_card (s:=V) (t:=(univ:Finset (Fin 3))) (by
    rw [card_univ,Fintype.card_fin];omega)
  let c' : α→Fin 3 := fun a=>if a=v then z else c a
  have hneighbor : ∀ u:α,u≠v→({u,v}:Finset α)∈G→c u≠z := by
    intro u hu hE he
    apply hz'
    exact mem_image.mpr ⟨u,mem_filter.mpr ⟨mem_univ _,hu,hE⟩,he⟩
  refine ⟨c',?_⟩
  intro a b hab hE
  by_cases ha:a=v
  · subst a
    have hb:b≠v:=hab.symm
    have hE':({b,v}:Finset α)∈G := by simpa [Finset.pair_comm] using hE
    simpa [c',hb] using (hneighbor b hb hE').symm
  · by_cases hb:b=v
    · subst b
      simpa [c',ha] using hneighbor a ha hE
    · have hE':({a,b}:Finset α)∈G.filter (fun E=>v∉E) := by
        refine mem_filter.mpr ⟨hE,?_⟩
        simp [Ne.symm ha,Ne.symm hb]
      simpa [c',ha,hb] using hc a b hab hE'

/-- Degree peeling reduces the actual arbitrary-ground nine-edge claim
exactly to its at-most-six-supported-vertex core. No critical-graph
classification or edge-case assumption is imported. -/
theorem nine_edge_colorable_of_small {α:Type*} [Fintype α] [DecidableEq α]
    (small : ∀ H:Finset (Finset α),Uniform 2 H→GraphK4Free H→H.card≤9→
      (graphSupport H).card≤6→GraphColorable 3 H)
    (G:Finset (Finset α)) (hU:Uniform 2 G) (hK:GraphK4Free G) (hE:G.card≤9) :
    GraphColorable 3 G := by
  classical
  have goal : ∀ m:ℕ,∀ H:Finset (Finset α),H.card=m→Uniform 2 H→GraphK4Free H→
      H.card≤9→GraphColorable 3 H := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro H hm hU' hK' hE'
      by_cases hd:∀ v∈graphSupport H,3≤graphIncident H v
      · exact small H hU' hK' hE' (graph_small_support hU' hE' hd)
      · push Not at hd
        obtain ⟨v,hv,hdeg⟩:=hd
        let J:=H.filter (fun E=>v∉E)
        have hJ:J⊆H:=filter_subset _ _
        have hlt:J.card<H.card := by
          apply card_lt_card
          apply filter_ssubset.mpr
          obtain ⟨E,hE,hvE⟩:=mem_biUnion.mp hv
          exact ⟨E,hE,by simpa using hvE⟩
        have hJU:Uniform 2 J:=fun E hE=>hU' E (hJ hE)
        have hJK:GraphK4Free J:=by
          intro K hK
          obtain ⟨a,ha,b,hb,hab,hnot⟩:=hK' K hK
          exact ⟨a,ha,b,hb,hab,fun he=>hnot (hJ he)⟩
        have hJE:J.card≤9 := (card_le_card hJ).trans hE'
        have hc:=ih J.card (by omega) J rfl hJU hJK hJE
        exact graph_extend_three (by omega) hc
  exact goal G.card G rfl hU hK hE

/-- Transfer a small supported graph to its actual support subtype,
apply the checked finite six-vertex theorem and add isolated vertices. -/
lemma graph_small_supported_colorable {α:Type*} [Fintype α] [DecidableEq α]
    (G:Finset (Finset α)) (hU:Uniform 2 G) (hK:GraphK4Free G) (hE:G.card≤9)
    (hs:(graphSupport G).card≤6) : GraphColorable 3 G := by
  classical
  let S:=graphSupport G
  let V:Type _ := {v:α // v∈S}
  let j : V ↪ α := Function.Embedding.subtype _
  let pull (E:Finset α) : Finset V := E.subtype (fun v=>v∈S)
  let H:=G.image pull
  have hback (E:Finset α) (hE':E∈G) : (pull E).map j=E := by
    apply Finset.subtype_map_of_mem
    intro x hx
    exact mem_biUnion.mpr ⟨E,hE',hx⟩
  have hcard : Fintype.card V≤6 := by
    change Fintype.card {v:α // v∈S}≤6
    rw [Fintype.card_coe S]
    exact hs
  have hHU:Uniform 2 H:=by
    intro E hE'
    obtain ⟨P,hP,rfl⟩:=mem_image.mp hE'
    rw [←card_map j,hback P hP,hU P hP]
  have hHE:H.card≤9:=card_image_le.trans hE
  have hHK:GraphK4Free H := by
    intro K hK'
    have hKM:(K.map j).card=4 := by rw [card_map,hK']
    obtain ⟨a,ha,b,hb,hab,hNo⟩:=hK (K.map j) hKM
    obtain ⟨u,hu,rfl⟩:=mem_map.mp ha
    obtain ⟨v,hv,rfl⟩:=mem_map.mp hb
    refine ⟨u,hu,v,hv,fun h=>hab (congrArg j h),?_⟩
    intro hPair
    obtain ⟨E,hE',hEq⟩:=mem_image.mp hPair
    have hh:=congrArg (fun X:Finset V=>X.map j) hEq
    rw [hback E hE'] at hh
    have hh':E=({j u,j v}:Finset α) := by simpa using hh
    exact hNo (hh' ▸ hE')
  obtain ⟨c,hc⟩:=six_small_colorable H hcard hHU hHE hHK
  let c' : α→Fin 3 := fun a=>if ha:a∈S then c ⟨a,ha⟩ else 0
  refine ⟨c',?_⟩
  intro a b hab hPair
  have ha:a∈S := mem_biUnion.mpr ⟨{a,b},hPair,by simp⟩
  have hb:b∈S := mem_biUnion.mpr ⟨{a,b},hPair,by simp⟩
  let u:V:=⟨a,ha⟩
  let v:V:=⟨b,hb⟩
  have huv:u≠v:=fun h=>hab (congrArg j h)
  have hsub:({u,v}:Finset V)∈H := by
    apply mem_image.mpr
    refine ⟨{a,b},hPair,?_⟩
    apply map_injective j
    rw [hback {a,b} hPair]
    simp only [Finset.map_insert,Finset.map_singleton]
    rfl
  simpa [c',ha,hb,u,v] using hc u v huv hsub

/-- Any K4-free graph with at most nine actual edges is 3-colorable. -/
theorem nine_edge_colorable {α:Type*} [Fintype α] [DecidableEq α]
    (G:Finset (Finset α)) (hU:Uniform 2 G) (hK:GraphK4Free G) (hE:G.card≤9) :
    GraphColorable 3 G :=
  nine_edge_colorable_of_small graph_small_supported_colorable G hU hK hE

end ErdosSos1986
#print axioms ErdosSos1986.graph_small_support
#print axioms ErdosSos1986.graph_extend_three
#print axioms ErdosSos1986.nine_edge_colorable_of_small

#print axioms ErdosSos1986.nine_edge_colorable
