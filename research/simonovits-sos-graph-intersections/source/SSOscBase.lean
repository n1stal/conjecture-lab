module
public import SSGraphBase
public import SSGraphFewSizes
@[expose] public section
namespace SSGraphIntersections
open Finset
open scoped Classical

/-- Actual nonisolated vertex set of a graph. -/
def osupp {n : ℕ} (G : Graph n) : Finset (Vtx n) :=
  G.image Prod.fst ∪ G.image Prod.snd

/-- Closed combinatorial ball of given integer radius in the actual graph. -/
def oball {n : ℕ} (G : Graph n) (a : Vtx n) : ℕ → Finset (Vtx n)
  | 0 => {a}
  | r+1 => oball G a r ∪ (oball G a r).biUnion (neighbors G)

def DegThree {n : ℕ} (G : Graph n) : Prop := ∀ v, deg G v ≤ 3

structure OMarker {n : ℕ} (M : Graph n) : Prop where
  valid : Valid M
  nonempty : M.Nonempty
  regular : ∀ v∈osupp M, deg M v=3
  connected : ∀ u∈osupp M, ∀ v∈osupp M, ∃ r, v∈oball M u r

/-- A class of actual unlabelled graph types, defined solely by finite graph
invariants. The ambient host can contain arbitrary isolated sites. -/
structure OscLevel {n : ℕ} (t : ℕ) (H : Graph n) : Prop where
  valid : Valid H
  bounded : DegThree H
  vertices : (osupp H).card = 2*t
  marker : ∃ M : Graph n, M⊆H ∧ OMarker M ∧ (osupp M).card=t ∧
    ∀ J : Graph n, J⊆H → OMarker J → J=M
  cover : ∃ x y : Vtx n, osupp H ⊆ oball H x (2*t) ∪ oball H y (2*t)
  sizes : H.card=3*t/2+(t-1) ∨ H.card=3*t/2+(t-1)+1 ∨ H.card=3*t/2+(t-1)+2

def OscTarget (levels : Set ℕ) {n : ℕ} (H : Graph n) : Prop := ∃ t∈levels, OscLevel t H

/-- Bounded integer radius for the fixed finite prefix argument; no assumption
on the numeric sizes of future levels. -/
def OscPrefix (K : ℕ) {n : ℕ} (H : Graph n) : Prop := ∃ t≤K, OscLevel t H

lemma osupp_mono {n : ℕ} {G H : Graph n} (h:G⊆H) : osupp G ⊆ osupp H :=
  Finset.union_subset_union (Finset.image_subset_image h) (Finset.image_subset_image h)

lemma osupp_fst {n : ℕ} {G : Graph n} {e : Edge n} (h:e∈G) : e.1∈osupp G :=
  Finset.mem_union_left _ (Finset.mem_image_of_mem _ h)

lemma osupp_snd {n : ℕ} {G : Graph n} {e : Edge n} (h:e∈G) : e.2∈osupp G :=
  Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)

lemma level_support_rigid {n s t : ℕ} {G H : Graph n} (hG:OscLevel s G)
    (hH:OscLevel t H) (h:G⊆H) : osupp G = osupp H := by
  obtain ⟨M,hMG,hm,hms,_⟩ := hG.marker
  obtain ⟨N,hNH,hn,hnt,hu⟩ := hH.marker
  have he : M=N := hu M (hMG.trans h) hm
  have hst : s=t := by rw [←hms,←hnt,he]
  exact Finset.eq_of_subset_of_card_le (osupp_mono h) (by rw [hG.vertices,hH.vertices,hst])
end SSGraphIntersections
