module
public import SSGraphBase
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Logic.Relation

@[expose] public section
namespace SSGraphIntersections
open Finset
open scoped Classical

/-- The STANDARD finite-tree criterion on the actual physical graph:
there is at least one edge, every edge has both ends in the indicated
support, every pair of its vertices is joined by an actual adjacency
walk, and the whole graph has exactly one fewer edge than it has support
vertices. Thus there are no cycles. Conversely every nonempty finite
tree meets this criterion on its nonisolated support. No external
host isolated vertices enter the count. -/
def TreeTarget {n : ℕ} (G : Graph n) : Prop :=
  G.Nonempty ∧ ∃ S : Finset (Vtx n),
    (∀ e ∈ G, e.1 ∈ S ∧ e.2 ∈ S) ∧
    (∀ u ∈ S, ∀ v ∈ S, Relation.ReflTransGen (adj G) u v) ∧
    G.card + 1 = S.card

theorem treeTarget_card_lt {n : ℕ} {G : Graph n} (h : TreeTarget G) : G.card < n := by
  obtain ⟨_, S, _, _, hcard⟩ := h
  have hle : S.card ≤ n := by simpa [Vtx] using Finset.card_le_univ S
  omega

/-- An actual rooted attachment presentation supplies a certificate for
connectedness and exact cardinality; it is not the statement being assumed. -/
private theorem tree_of_parent {n : ℕ} {G : Graph n} (root : Vtx n)
    (S : Finset (Vtx n)) (parent : Vtx n → Vtx n) (depth : Vtx n → ℕ)
    (hr : root ∉ S) (hs : S.Nonempty)
    (hp : ∀ v ∈ S, parent v = root ∨ parent v ∈ S)
    (hd : ∀ v ∈ S, depth (parent v) < depth v)
    (hG : G = S.image (fun v => edge (parent v) v)) : TreeTarget G := by
  classical
  let W := insert root S
  have hparent (v : Vtx n) (hv : v ∈ S) : parent v ∈ W :=
    mem_insert.mpr (hp v hv)
  have ha (v : Vtx n) (hv : v ∈ S) : adj G (parent v) v := by
    refine ⟨?_,?_⟩
    · intro h
      have hbad := hd v hv
      rw [h] at hbad
      exact (Nat.lt_irrefl _) hbad
    · rw [hG]
      exact mem_image.mpr ⟨v,hv,rfl⟩
  have connected_to : ∀ t : ℕ, ∀ v : Vtx n, depth v = t → v ∈ W →
      Relation.ReflTransGen (adj G) root v ∧ Relation.ReflTransGen (adj G) v root := by
    intro t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      intro v hvt hv
      rcases mem_insert.mp hv with he | he
      · subst v
        exact ⟨.refl,.refl⟩
      · obtain ⟨h₁,h₂⟩ := ih (depth (parent v)) ((hd v he).trans_eq hvt)
          (parent v) rfl (hparent v he)
        exact ⟨h₁.tail (ha v he),Relation.ReflTransGen.head (adj_symm (ha v he)) h₂⟩
  have hi : Set.InjOn (fun v => edge (parent v) v) (↑S : Set (Vtx n)) := by
    intro u hu v hv he
    rcases edge_eq_iff.mp he with hh | ⟨h₁,h₂⟩
    · exact hh.2
    · have hu' := hd u hu
      have hv' := hd v hv
      rw [h₁] at hu'
      rw [← h₂] at hv'
      omega
  obtain ⟨v,hv⟩ := hs
  have hnG : G.Nonempty := ⟨edge (parent v) v,(ha v hv).2⟩
  refine ⟨hnG,W,?_,?_,?_⟩
  · intro e he
    rw [hG] at he
    obtain ⟨u,hu,rfl⟩ := mem_image.mp he
    rcases le_total (parent u) u with h | h
    · rw [edge_of_le h]
      exact ⟨hparent u hu,mem_insert_of_mem hu⟩
    · rw [edge_comm (parent u) u,edge_of_le h]
      exact ⟨mem_insert_of_mem hu,hparent u hu⟩
  · intro u hu v hv
    exact (connected_to _ u rfl hu).2.trans (connected_to _ v rfl hv).1
  · rw [hG,Finset.card_image_of_injOn hi]
    simp [W,hr]

private def treeRoot (b l : ℕ) : Vtx (b+2+l) := ⟨0,by omega⟩

private def treeLeaf {b l : ℕ} (i : Fin l) : Vtx (b+2+l) :=
  ⟨b+2+i.val,by have := i.isLt; omega⟩

/-- The root is vertex 0. Other backbone vertices point at the root;
each numbered leaf points to its chosen backbone vertex. -/
private def treeParent {b l : ℕ} (p : Fin l → Fin (b+2)) (v : Vtx (b+2+l)) :
    Vtx (b+2+l) :=
  if hv : v.val < b+2 then treeRoot b l else
    let i : Fin l := ⟨v.val-(b+2),by have:=v.isLt; omega⟩
    ⟨(p i).val,by have:=(p i).isLt; omega⟩

private theorem treeParent_old {b l : ℕ} (p : Fin l → Fin (b+2))
    (v : Vtx (b+2+l)) (hv : v.val < b+2) :
    treeParent p v = treeRoot b l := by simp [treeParent,hv]

private theorem treeParent_range {b l : ℕ} (p : Fin l → Fin (b+2))
    (v : Vtx (b+2+l)) : (treeParent p v).val < b+2 := by
  by_cases hv : v.val < b+2
  · rw [treeParent_old p v hv]
    simp [treeRoot]
  · simp only [treeParent, dif_neg hv]
    exact Fin.isLt _

private theorem treeParent_lt {b l : ℕ} (p : Fin l → Fin (b+2))
    (v : Vtx (b+2+l)) (hv : v ≠ treeRoot b l) : treeParent p v < v := by
  have hp : 0 < v.val := by
    by_contra hn
    apply hv
    apply Fin.ext
    change v.val = 0
    omega
  by_cases hl : v.val < b+2
  · rw [treeParent_old p v hl]
    exact hp
  · change (treeParent p v).val < v.val
    have hpv := treeParent_range p v
    omega

private theorem treeParent_leaf {b l : ℕ} (p : Fin l → Fin (b+2)) (i : Fin l) :
    (treeParent p (treeLeaf (b:=b) i)).val=(p i).val := by
  have hl : ¬ b+2+i.val < b+2 := by omega
  simp [treeParent,treeLeaf,hl]

private def treeRow {b l : ℕ} (p : Fin l → Fin (b+2)) : Graph (b+2+l) :=
  ((univ : Finset (Vtx (b+2+l))).erase (treeRoot b l)).image
    (fun v => (treeParent p v, v))

private theorem mem_treeRow {b l : ℕ} {p : Fin l → Fin (b+2)}
    {e : Edge (b+2+l)} :
    e ∈ treeRow p ↔ e.2 ≠ treeRoot b l ∧ treeParent p e.2=e.1 := by
  constructor
  · intro he
    obtain ⟨v,hv,rfl⟩ := mem_image.mp he
    exact ⟨(mem_erase.mp hv).1,rfl⟩
  · rintro ⟨hn,hp⟩
    exact mem_image.mpr ⟨e.2,mem_erase.mpr ⟨hn,mem_univ _⟩,Prod.ext hp rfl⟩

private theorem treeRow_valid {b l : ℕ} (p : Fin l → Fin (b+2)) :
    Valid (treeRow p) := by
  intro e he
  obtain ⟨hn,hp⟩ := mem_treeRow.mp he
  rw [← hp]
  exact treeParent_lt p _ hn

private theorem treeRow_inter {b l : ℕ} (p q : Fin l → Fin (b+2)) :
    TreeTarget (treeRow p ∩ treeRow q) := by
  classical
  let r := treeRoot b l
  let S : Finset (Vtx (b+2+l)) := (univ.erase r).filter
    (fun v => treeParent p v=treeParent q v)
  have hm (v : Vtx (b+2+l)) :
      v ∈ S ↔ v≠r ∧ treeParent p v=treeParent q v := by simp [S]
  have hr : r ∉ S := fun h => ((hm r).mp h).1 rfl
  let one : Vtx (b+2+l) := ⟨1,by omega⟩
  have hn : one ≠ r := by
    intro hh
    have h := congrArg Fin.val hh
    norm_num [one,r,treeRoot] at h
  have hsmall : one.val < b+2 := by dsimp [one];omega
  have hmem : one ∈ S := (hm _).mpr ⟨hn,by rw [treeParent_old p _ hsmall,
                                                    treeParent_old q _ hsmall]⟩
  apply tree_of_parent r S (treeParent p) Fin.val hr ⟨one,hmem⟩
  · intro v hv
    by_cases hh : treeParent p v = r
    · exact Or.inl hh
    · apply Or.inr
      refine (hm _).mpr ⟨hh,?_⟩
      rw [treeParent_old p _ (treeParent_range p v),treeParent_old q _ (treeParent_range p v)]
  · intro v hv
    exact treeParent_lt p v ((hm v).mp hv).1
  · ext e
    constructor
    · intro he
      obtain ⟨ha,hb⟩ := mem_inter.mp he
      obtain ⟨hn,hp⟩ := mem_treeRow.mp ha
      obtain ⟨_,hq⟩ := mem_treeRow.mp hb
      refine mem_image.mpr ⟨e.2,(hm _).mpr ⟨hn,hp.trans hq.symm⟩,?_⟩
      rw [edge_of_le (treeParent_lt p _ hn).le]
      exact Prod.ext hp rfl
    · intro he
      obtain ⟨v,hv,rfl⟩ := mem_image.mp he
      obtain ⟨hn,hpq⟩ := (hm _).mp hv
      rw [edge_of_le (treeParent_lt p _ hn).le]
      exact mem_inter.mpr ⟨mem_treeRow.mpr ⟨hn,rfl⟩,mem_treeRow.mpr ⟨hn,hpq.symm⟩⟩

private theorem treeRow_injective (b l : ℕ) :
    Function.Injective (@treeRow b l) := by
  intro p q h
  funext i
  let v := treeLeaf (b:=b) i
  have hn : v ≠ treeRoot b l := by
    intro hv
    have hval:=congrArg Fin.val hv
    change b+2+i.val=0 at hval
    omega
  have he : (treeParent p v,v) ∈ treeRow p := mem_treeRow.mpr ⟨hn,rfl⟩
  rw [h] at he
  have heq : treeParent q v = treeParent p v := (mem_treeRow.mp he).2
  have hh := congrArg Fin.val heq
  change (treeParent q (treeLeaf (b:=b) i)).val =
    (treeParent p (treeLeaf (b:=b) i)).val at hh
  rw [treeParent_leaf,treeParent_leaf] at hh
  exact Fin.ext hh.symm

/-- Fixed b+2-vertex backbone and l freely attached leaves, including
literal (possibly differently sized) trees as each whole intersection. -/
theorem tree_backbone_lower (b l : ℕ) :
    ∃ F : Finset (Graph (b+2+l)), FamilyOK TreeTarget F ∧ F.card=(b+2)^l := by
  classical
  let F := (univ : Finset (Fin l → Fin (b+2))).image (@treeRow b l)
  refine ⟨F,?_,?_⟩
  · constructor
    · intro G hG
      obtain ⟨p,_,rfl⟩ := mem_image.mp hG
      exact treeRow_valid p
    · intro G hG H hH _
      obtain ⟨p,_,rfl⟩ := mem_image.mp hG
      obtain ⟨q,_,rfl⟩ := mem_image.mp hH
      exact treeRow_inter p q
  · dsimp only [F]
    rw [card_image_of_injective _ (treeRow_injective b l)]
    simp [Fintype.card_fun]

end SSGraphIntersections

#print axioms SSGraphIntersections.tree_backbone_lower
