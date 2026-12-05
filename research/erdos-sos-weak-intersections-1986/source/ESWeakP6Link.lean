module
public import ESWeakP6Core
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan

@[expose] public section
namespace ErdosSos1986
open Finset
open scoped Classical

/-- Actual graph link on the actual complementary ground, not a
surrogate density object. -/
def weakLink {α:Type*} [DecidableEq α] (B:Finset (Finset α)) (R:Finset α) :
    SimpleGraph {x:α // x∉R} where
  Adj x y := x≠y ∧ R∪({x.val,y.val}:Finset α)∈B
  symm := ⟨by
    intro a b h
    exact ⟨h.1.symm,by simpa [Finset.pair_comm] using h.2⟩⟩
  loopless := ⟨fun a h=>h.1 rfl⟩

/-- Every baseline link is genuinely K4-free. -/
lemma weakLink_cliqueFree {α:Type*} [DecidableEq α] [Fintype α]
    {B:Finset (Finset α)} {r:ℕ} {R:Finset α} (hr:2≤r)
    (hR:R.card=r-2) (hB:WeakBaseline r B): (weakLink B R).CliqueFree 4 := by
  classical
  intro K hK
  let emb : {x:α // x∉R}↪α := Function.Embedding.subtype _
  let P:=K.map emb
  have hP:P.card=4:=by rw [show P=K.map emb by rfl,card_map,hK.2]
  have hd:Disjoint R P:=by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨u,hu,rfl⟩:=mem_map.mp hy
    exact u.prop hx
  apply cone_excludes_baseline hr hR hP hd _ hB
  intro Q hQ hQc
  obtain ⟨a,b,hab,rfl⟩:=card_eq_two.mp hQc
  have ha:a∈P:=hQ (by simp)
  have hb:b∈P:=hQ (by simp)
  obtain ⟨u,hu,rfl⟩:=mem_map.mp ha
  obtain ⟨v,hv,rfl⟩:=mem_map.mp hb
  have huv:u≠v:=fun h=>hab (congrArg emb h)
  have he:(weakLink B R).Adj u v:=hK.1 hu hv huv
  exact he.2

/-- Each actual edge through R lifts to the corresponding Sym2 edge.
Surjectivity of this map is not assumed; the reverse containment gives
exactly the needed link count upper bound. -/
lemma core_edges_le_link {α:Type*} [DecidableEq α] [Fintype α]
    {B:Finset (Finset α)} {r:ℕ} {R:Finset α} (hr:2≤r)
    (hR:R.card=r-2) (hU:Uniform r B):
    (B.filter (R⊆·)).card≤(weakLink B R).edgeFinset.card := by
  classical
  let L:=weakLink B R
  let j : {x:α // x∉R}↪α := Function.Embedding.subtype _
  let toE (p:Sym2 {x:α // x∉R}):Finset α := R∪p.toFinset.map j
  have hsub:B.filter (R⊆·)⊆L.edgeFinset.image toE:=by
    intro E he
    obtain ⟨heB,hre⟩:=mem_filter.mp he
    have hEc:=hU E heB
    have hQ:(E\R).card=2:=by rw [card_sdiff_of_subset hre,hEc,hR];omega
    obtain ⟨a,b,hab,heq⟩:=card_eq_two.mp hQ
    have ha:a∈E\R:=by rw [heq];simp
    have hb:b∈E\R:=by rw [heq];simp
    let u:{x:α // x∉R}:=⟨a,(mem_sdiff.mp ha).2⟩
    let v:{x:α // x∉R}:=⟨b,(mem_sdiff.mp hb).2⟩
    have huv:u≠v:=fun h=>hab (congrArg Subtype.val h)
    have hUnion:R∪({a,b}:Finset α)=E:=by
      rw [←heq,union_comm]
      exact sdiff_union_of_subset hre
    have hAdj:L.Adj u v:=⟨huv,by change R∪({a,b}:Finset α)∈B; rwa [hUnion]⟩
    refine mem_image.mpr ⟨s(u,v),?_,?_⟩
    · simpa using hAdj
    · rw [show toE (s(u,v))=R∪(s(u,v)).toFinset.map j by rfl,Sym2.toFinset_mk_eq]
      simp only [map_insert,map_singleton]
      exact hUnion
  exact (card_le_card hsub).trans card_image_le

lemma baseline_core_bound {α:Type*} [DecidableEq α] [Fintype α]
    {B:Finset (Finset α)} {r:ℕ} {R:Finset α} (hr:2≤r)
    (hR:R.card=r-2) (hU:Uniform r B) (hB:WeakBaseline r B):
    3*(B.filter (R⊆·)).card≤(Fintype.card α-(r-2))^2:=by
  classical
  let L:=weakLink B R
  have hc:=core_edges_le_link hr hR hU
  have ht:=SimpleGraph.CliqueFree.card_edgeFinset_le (G:=L) (r:=3) (weakLink_cliqueFree hr hR hB)
  rw [SimpleGraph.turanNumber_three] at ht
  have he:Fintype.card {x:α // x∉R}=Fintype.card α-R.card:=by
    simp
  rw [he,hR] at ht
  have hh:=Nat.mul_le_mul_left 3 (hc.trans ht)
  exact hh.trans (Nat.mul_div_le _ _)

/-- Actual uniform double-count: each edge contains exactly choose (r,2)
cores, each core has a K4-free graph link. -/
theorem baseline_global_link_bound {n r:ℕ} (hr:2≤r)
    {B:Finset (Finset (Fin n))} (hU:Uniform r B) (hB:WeakBaseline r B):
    3*r.choose (r-2)*B.card ≤ n.choose (r-2)*(n-(r-2))^2:=by
  classical
  let C:Finset (Finset (Fin n)):=(univ:Finset (Fin n)).powersetCard (r-2)
  have hcount:(∑ R∈C,(B.filter (R⊆·)).card)=B.card*r.choose (r-2):=by
    calc
      _=(∑ E∈B,(C.filter (·⊆E)).card):=
        sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s:=C) (t:=B) (fun R E:Finset (Fin n)=>R⊆E)
      _=B.card*r.choose (r-2):=by
        have hf (E:Finset (Fin n))(he:E∈B):C.filter (·⊆E)=E.powersetCard (r-2):=by
          ext R; simp [C,mem_powersetCard,and_comm]
        calc
          _=∑ E∈B,r.choose (r-2):=by
            apply sum_congr rfl
            intro E he; rw [hf E he,card_powersetCard,hU E he]
          _=_:=by simp
  have hbound:(∑R∈C,3*(B.filter (R⊆·)).card)≤∑R∈C,(n-(r-2))^2:=by
    apply sum_le_sum
    intro R hR
    simpa using baseline_core_bound hr (mem_powersetCard.mp hR).2 hU hB
  rw [←mul_sum,hcount,sum_const,smul_eq_mul] at hbound
  simp only [C,card_powersetCard,card_univ,Fintype.card_fin] at hbound
  simpa [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using hbound

end ErdosSos1986
#print axioms ErdosSos1986.baseline_global_link_bound
