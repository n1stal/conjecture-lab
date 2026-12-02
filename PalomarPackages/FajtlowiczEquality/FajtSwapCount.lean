module
public import FajtSwapClasses
@[expose] public section
namespace Fajtlowicz
open scoped BigOperators
variable {V:Type*} [Fintype V] [DecidableEq V]
variable {G:SimpleGraph V} [DecidableRel G.Adj] {U:Finset V}

def adjCount (G:SimpleGraph V) [DecidableRel G.Adj] (a:V) (S:Finset V) : ℕ :=
  (S.filter (G.Adj a)).card

theorem swap_count (hT:Tight G) (hU:MaxInd G U)
    {u v w a:V} (hu:u∈U) (hv:v∈U) (hw:w∈U)
    (huv:u≠v) (huw:u≠w) (hvw:v≠w)
    (ha:a∈sharedClass G U u v) :
    adjCount G a (sharedClass G U u w)+adjCount G a (sharedClass G U v w)=
      (sharedClass G U v w).card := by
  have H := tight_anchor_facts hT hU
  obtain ⟨x,hx⟩ := type_nonempty H hu huv ha
  obtain ⟨hxp,hxn⟩ := mem_type.mp hx
  have hU1 := private_swap hU hu hxp
  have hU2 := shared_swap hU hu hv huv ha hxp (fun h=>hxn (G.adj_symm h))
  have hw1 : w∈((U\{u})∪{x}) := by simp [hw,huw.symm]
  have hw2 : w∈((U\{u,v})∪{x,a}) := by simp [hw,huw.symm,hvw.symm]
  have hc1 := (tight_anchor_facts hT hU1).private_size w hw1
  have hc2 := (tight_anchor_facts hT hU2).private_size w hw2
  rw [private_after_one hU hw huw hxp] at hc1
  rw [private_after_two hT hU hu hv hw huv huw hvw ha hxp] at hc2
  let C:= (privateClass G U w).filter (fun b=>¬G.Adj x b)
  let Y:=sharedClass G U u w
  let Z:=sharedClass G U v w
  let Y1:=Y.filter (fun b=>¬G.Adj x b)
  let Y2:=Y.filter (fun b=>¬G.Adj x b∧¬G.Adj a b)
  let ZA:=Z.filter (fun b=>¬G.Adj a b)
  let D:=Y.filter (G.Adj a)
  have hCY : Disjoint C Y := (private_shared_disjoint w u w huw).mono
    (Finset.filter_subset _ _) (fun _ h=>h)
  have hCZ : Disjoint C Z := (private_shared_disjoint w v w hvw).mono
    (Finset.filter_subset _ _) (fun _ h=>h)
  have hYZ : Disjoint Y Z := by
    apply Finset.disjoint_left.mpr
    intro b hb hb'
    have hb1:b∈sharedClass G U w u := shared_symm (G:=G) (U:=U) u w ▸ hb
    have hb2:b∈sharedClass G U w v := shared_symm (G:=G) (U:=U) v w ▸ hb'
    exact shared_pair_ne huv huw.symm hvw.symm hb1 hb2 rfl
  change (C∪Y1).card=omega G at hc1
  change (C∪Y2∪ZA).card=omega G at hc2
  rw [Finset.card_union_of_disjoint (hCY.mono_right (Finset.filter_subset _ _))] at hc1
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
    ⟨hCZ.mono_right (Finset.filter_subset _ _),
      hYZ.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)⟩),
    Finset.card_union_of_disjoint (hCY.mono_right (Finset.filter_subset _ _))] at hc2
  have hxa:x≠a := fun he=>Finset.disjoint_left.mp (private_shared_disjoint u u v huv) (he ▸ hxp) ha
  have hxw:x≠w := private_ne_anchor hU hw huw hxp
  have haw:a≠w := fun he=>shared_anchor_ne hU.1 huv ha (he.symm ▸ hw)
  have hno : ∀ b∈Y,G.Adj a b→¬G.Adj x b := by
    intro b hb hab hxb
    have hbA := shared_adj_anchors hU.1 huw hb
    exact three_adj_false (tight_anchor_facts hT hU2) hxa hxw haw
      (by simp) (by simp) hw2 (G.adj_symm hxb) (G.adj_symm hab) hbA.2
  have hsplit : Y1=Y2∪D := by
    ext b
    simp only [Y1,Y2,D,Finset.mem_filter,Finset.mem_union]
    constructor
    · rintro ⟨hb,hx⟩
      by_cases ha:G.Adj a b
      · exact Or.inr ⟨hb,ha⟩
      · exact Or.inl ⟨hb,hx,ha⟩
    · rintro (⟨hb,hx,_⟩|⟨hb,ha⟩)
      · exact ⟨hb,hx⟩
      · exact ⟨hb,hno b hb ha⟩
  have hd : Disjoint Y2 D := by
    apply Finset.disjoint_left.mpr
    intro b hb hb'
    exact (Finset.mem_filter.mp hb).2.2 (Finset.mem_filter.mp hb').2
  change C.card+Y1.card=omega G at hc1
  change C.card+Y2.card+ZA.card=omega G at hc2
  rw [hsplit,Finset.card_union_of_disjoint hd] at hc1
  have he := Finset.card_filter_add_card_filter_not (s:=Z) (G.Adj a)
  change D.card+(Z.filter (G.Adj a)).card=Z.card
  change (Z.filter (G.Adj a)).card+ZA.card=Z.card at he
  omega

theorem balanced_pair_size (hT:Tight G) (hU:MaxInd G U)
    {u v w:V} (hu:u∈U) (hv:v∈U) (hw:w∈U)
    (huv:u≠v) (huw:u≠w) (hvw:v≠w)
    (h:(sharedClass G U u v).Nonempty) :
    (sharedClass G U u w).card=(sharedClass G U v w).card := by
  obtain ⟨a,ha⟩ := h
  have h1 := swap_count hT hU hu hv hw huv huw hvw ha
  have ha' : a∈sharedClass G U v u := shared_symm (G:=G) (U:=U) u v ▸ ha
  have h2 := swap_count hT hU hv hu hw huv.symm hvw huw ha'
  omega

#print axioms swap_count
#print axioms balanced_pair_size
end Fajtlowicz
