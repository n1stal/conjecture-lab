module
public import ESWeakCriticalBits
@[expose] public section
namespace ErdosSos1986
open Finset
open scoped Classical

private lemma crit_four_of_tiny_support {α:Type*} [Fintype α] [DecidableEq α]
    {G:Finset (Finset α)} (ht:(graphSupport G).card≤4) : GraphColorable 4 G := by
  classical
  let V:=graphSupport G
  have hcard:Fintype.card V≤4:=by simpa [V] using ht
  let j:V↪Fin 4:=(Fintype.equivFin V).toEmbedding.trans (Fin.castLEEmb hcard)
  let c:α→Fin 4:=fun v=>if hv:v∈V then j ⟨v,hv⟩ else 0
  refine ⟨c,?_⟩
  intro u v huv he
  have hu:u∈V:=mem_biUnion.mpr ⟨{u,v},he,by simp⟩
  have hv:v∈V:=mem_biUnion.mpr ⟨{u,v},he,by simp⟩
  simp only [c,dif_pos hu,dif_pos hv]
  intro hz; exact huv (congrArg Subtype.val (j.injective hz))

private lemma crit_four_extend {α:Type*} [Fintype α] [DecidableEq α]
    {G:Finset (Finset α)} {v:α} (hd:graphIncident G v≤3)
    (hC:GraphColorable 4 (G.filter (fun E=>v∉E))) : GraphColorable 4 G := by
  classical
  obtain ⟨c,hc⟩:=hC
  let U:=graphNeighbors G v
  let V:=U.image c
  have hV:V.card≤3:=card_image_le.trans ((graph_neighbors_le_incident G v).trans hd)
  obtain ⟨z,_,hz'⟩:=exists_mem_notMem_of_card_lt_card (s:=V) (t:=(univ:Finset (Fin 4))) (by
    rw [card_univ,Fintype.card_fin];omega)
  let c' : α→Fin 4:=fun a=>if a=v then z else c a
  have hneighbor : ∀u:α,u≠v→({u,v}:Finset α)∈G→c u≠z := by
    intro u hu hE he
    exact hz' (mem_image.mpr ⟨u,mem_filter.mpr ⟨mem_univ _,hu,hE⟩,he⟩)
  refine ⟨c',?_⟩
  intro a b hab he
  by_cases ha:a=v
  · subst a
    have hh:({b,v}:Finset α)∈G:=by simpa [Finset.pair_comm] using he
    simpa [c',hab.symm] using (hneighbor b hab.symm hh).symm
  · by_cases hb:b=v
    · subst b;simpa [c',ha] using hneighbor a ha he
    · have h':({a,b}:Finset α)∈G.filter (fun E=>v∉E):=by
        refine mem_filter.mpr ⟨he,?_⟩
        simp [Ne.symm ha,Ne.symm hb]
      simpa [c',ha,hb] using hc a b hab h'

theorem nine_edge_four_colorable {α:Type*} [Fintype α] [DecidableEq α]
    (G:Finset (Finset α)) (hU:Uniform 2 G) (h9:G.card≤9) : GraphColorable 4 G := by
  classical
  have aux:∀ m:ℕ,∀H:Finset (Finset α),H.card=m→Uniform 2 H→H.card≤9→GraphColorable 4 H := by
    intro m;induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro H hm hu h9'
      by_cases hd:∀v∈graphSupport H,4≤graphIncident H v
      · have hh:=Finset.le_sum_card_inter (s:=graphSupport H) (B:=H) (n:=4) hd
        have hsum:(∑ E∈H,((graphSupport H)∩E).card)=2*H.card := by
          calc
            _=∑ E∈H,2 := by
              apply sum_congr rfl
              intro E he
              have hs:E⊆graphSupport H:=by intro x hx;exact mem_biUnion.mpr ⟨E,he,hx⟩
              rw [inter_eq_right.mpr hs,hu E he]
            _=2*H.card := by simp [Nat.mul_comm]
        rw [hsum] at hh
        exact crit_four_of_tiny_support (by omega)
      · push Not at hd
        obtain ⟨v,hv,hdeg⟩:=hd
        let J:=H.filter (fun E=>v∉E)
        have hJ:J⊆H:=filter_subset _ _
        have ht:J.card<H.card := by
          apply card_lt_card
          apply filter_ssubset.mpr
          obtain ⟨E,he,hvE⟩:=mem_biUnion.mp hv
          exact ⟨E,he,by simpa using hvE⟩
        have hc:=ih J.card (by omega) J rfl (fun E he=>hu E (hJ he)) ((card_le_card hJ).trans h9')
        exact crit_four_extend (by omega) hc
  exact aux G.card G rfl hU h9
end ErdosSos1986
#print axioms ErdosSos1986.nine_edge_four_colorable
