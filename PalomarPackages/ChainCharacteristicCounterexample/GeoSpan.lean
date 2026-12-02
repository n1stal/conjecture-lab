module
public import GeoModel
@[expose] public section
namespace ChainChar
open Set
open scoped Affine

theorem geo_eq_of_le {d:ℕ} {A B:GeoFlat d} (h:A.val≤B.val) : A=B := by
  apply Subtype.ext
  apply AffineSubspace.eq_of_direction_eq_of_nonempty_of_le _ A.property.1 h
  exact Submodule.eq_of_le_of_finrank_le (AffineSubspace.direction_le h) (by rw [A.property.2,B.property.2])

def spanLine (x y:V)(h:x≠y) : GeoFlat 1 := ⟨affineSpan F {x,y}, by
  refine ⟨⟨x,subset_affineSpan _ _ (by simp)⟩,?_⟩
  rw [direction_affineSpan,vectorSpan_pair]
  exact finrank_span_singleton (by simpa using sub_ne_zero.mpr h)⟩

theorem spanLine_left (x y:V)(h:x≠y) : x∈(spanLine x y h).val := left_mem_affineSpan_pair _ _ _
theorem spanLine_right (x y:V)(h:x≠y) : y∈(spanLine x y h).val := right_mem_affineSpan_pair _ _ _

theorem spanLine_le {x y:V}{h:x≠y}{A:AffineSubspace F V}(hx:x∈A)(hy:y∈A) : (spanLine x y h).val≤A := affineSpan_pair_le_of_mem_of_mem hx hy

theorem spanLine_unique {x y:V}{h:x≠y}{A:GeoFlat 1}(hx:x∈A.val)(hy:y∈A.val) : spanLine x y h=A := geo_eq_of_le (spanLine_le hx hy)

theorem spanLine_vertical {x y:V}{h:x≠y} : vertical (spanLine x y h) ↔ x.1=y.1 := by
  constructor
  · intro hv; exact hv x y (spanLine_left _ _ _) (spanLine_right _ _ _)
  · intro he p p' hp hp'
    have hpv := AffineSubspace.vsub_mem_direction hp (spanLine_left _ _ _)
    have hpv' := AffineSubspace.vsub_mem_direction hp' (spanLine_left _ _ _)
    change p-ᵥx∈(affineSpan F ({x,y}:Set V)).direction at hpv
    change p'-ᵥx∈(affineSpan F ({x,y}:Set V)).direction at hpv'
    rw [direction_affineSpan] at hpv hpv'
    change p-x∈vectorSpan F ({x,y}:Set V) at hpv
    change p'-x∈vectorSpan F ({x,y}:Set V) at hpv'
    rw [vectorSpan_pair,Submodule.mem_span_singleton] at hpv hpv'
    obtain ⟨a,ha⟩:=hpv
    obtain ⟨a',ha'⟩:=hpv'
    have h1:=congrArg Prod.fst ha
    have h2:=congrArg Prod.fst ha'
    change a • (x.1-y.1)=p.1-x.1 at h1
    change a' • (x.1-y.1)=p'.1-x.1 at h2
    rw [he,sub_self,smul_zero] at h1 h2
    exact (sub_eq_zero.mp h1.symm).trans (sub_eq_zero.mp h2.symm).symm

def spanPlane (x y z:V)(h:x≠y)(hz:z∉(spanLine x y h).val) : GeoFlat 2 := ⟨affineSpan F {z,x,y},by
  have hle : (spanLine x y h).val≤affineSpan F ({z,x,y}:Set V) := spanLine_le (subset_affineSpan _ _ (by simp)) (subset_affineSpan _ _ (by simp))
  have hlt : (spanLine x y h).val<affineSpan F ({z,x,y}:Set V) := lt_of_le_of_ne hle (by intro he; exact hz (he.symm ▸ subset_affineSpan _ _ (by simp)))
  have hdim := Submodule.finrank_lt_finrank_of_lt (AffineSubspace.direction_lt_of_nonempty hlt (spanLine x y h).property.1)
  rw [(spanLine x y h).property.2] at hdim
  have hu := finrank_vectorSpan_insert_le_set F ({x,y}:Set V) z
  rw [←direction_affineSpan,←direction_affineSpan] at hu
  change Module.finrank F (affineSpan F ({z,x,y}:Set V)).direction≤Module.finrank F (spanLine x y h).val.direction+1 at hu
  rw [(spanLine x y h).property.2] at hu
  exact ⟨⟨z,subset_affineSpan _ _ (by simp)⟩,by omega⟩⟩

theorem spanPlane_unique {x y z:V}{h:x≠y}{hz:z∉(spanLine x y h).val}{A:GeoFlat 2}(hx:x∈A.val)(hy:y∈A.val)(hz':z∈A.val) : spanPlane x y z h hz=A := by
  apply geo_eq_of_le
  apply affineSpan_le.mpr
  intro p hp
  simp only [mem_insert_iff,mem_singleton_iff] at hp
  rcases hp with rfl|rfl|rfl <;> assumption

end ChainChar
