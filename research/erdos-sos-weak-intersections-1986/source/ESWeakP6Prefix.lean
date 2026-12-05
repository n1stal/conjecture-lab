module
public import ESWeakP6Core
public import Mathlib.Data.Fin.Embedding

@[expose] public section
namespace ErdosSos1986
open Finset
open scoped Classical

/-- The initial k ordered vertices of a finite ordered set. -/
noncomputable def smallest {α:Type*} [LinearOrder α] (k:ℕ) (E:Finset α) : Finset α :=
  ((univ:Finset (Fin E.card)).filter (fun i=>i.val<k)).image (E.orderEmbOfFin rfl)

lemma smallest_subset {α:Type*} [LinearOrder α] (k:ℕ) (E:Finset α):smallest k E⊆E:=by
  classical
  intro x hx
  obtain ⟨i,hi,rfl⟩:=mem_image.mp hx
  exact E.orderEmbOfFin_mem rfl i

lemma smallest_card {α:Type*} [LinearOrder α] {k:ℕ} {E:Finset α} (hk:k≤E.card):
    (smallest k E).card=k:=by
  classical
  let j:=Fin.castLEEmb hk
  have he:(univ:Finset (Fin k)).map j=(univ:Finset (Fin E.card)).filter (fun i=>i.val<k):=by
    ext i
    constructor
    · intro hi
      obtain ⟨a,ha,rfl⟩:=mem_map.mp hi
      exact mem_filter.mpr ⟨mem_univ _,a.isLt⟩
    · intro hi
      let a:Fin k:=⟨i.val,(mem_filter.mp hi).2⟩
      exact mem_map.mpr ⟨a,mem_univ _,Fin.ext rfl⟩
  unfold smallest
  rw [card_image_of_injective _ (E.orderEmbOfFin rfl).injective,←he,card_map,card_univ,Fintype.card_fin]

lemma smallest_lt_out {α:Type*} [LinearOrder α] {k:ℕ} {E:Finset α} {x y:α}
    (hx:x∈smallest k E) (hy:y∈E\smallest k E):x<y:=by
  classical
  obtain ⟨i,hi,rfl⟩:=mem_image.mp hx
  have hiy:i.val<k:=(mem_filter.mp hi).2
  let j:Fin E.card:=(E.orderIsoOfFin rfl).symm ⟨y,(mem_sdiff.mp hy).1⟩
  have hye:E.orderEmbOfFin rfl j=y:=by
    change ((E.orderIsoOfFin rfl j):α)=y
    simp [j]
  have hj:k≤j.val:=by
    by_contra! h
    apply (mem_sdiff.mp hy).2
    exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,h⟩,hye⟩
  rw [←hye]
  exact (E.orderEmbOfFin rfl).strictMono (by omega)

lemma smallest_of_separated {α:Type*} [LinearOrder α] {k:ℕ} {E S:Finset α}
    (hS:S⊆E) (hc:S.card=k) (hsep:∀x∈S,∀y∈E\S,x<y):smallest k E=S:=by
  classical
  have hcard:(smallest k E).card=k:=smallest_card (hc ▸ card_le_card hS)
  apply eq_of_subset_of_card_le _ (by rw [hcard,hc])
  intro x hx
  by_contra hnot
  have he:x∈E\S:=mem_sdiff.mpr ⟨smallest_subset k E hx,hnot⟩
  have hsub:S⊆smallest k E:=by
    intro y hy
    by_contra hny
    have hyx:y<x:=hsep y hy x he
    have hxy:x<y:=smallest_lt_out hx (mem_sdiff.mpr ⟨hS hy,hny⟩)
    exact (lt_asymm hyx hxy)
  have hEq:S=smallest k E:=eq_of_subset_of_card_le hsub (by rw [hc,hcard])
  exact hnot (hEq ▸ hx)

end ErdosSos1986
