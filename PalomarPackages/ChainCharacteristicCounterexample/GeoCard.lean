module
public import GeoSpan
@[expose] public section
namespace ChainChar
open Set
noncomputable def geoEquivDirection {d:ℕ} (A:GeoFlat d) : (A.val:Set V) ≃ A.val.direction := by
  let p := A.property.1.choose
  have hp : p∈A.val := A.property.1.choose_spec
  exact {toFun := fun x=>⟨x.val-ᵥp,AffineSubspace.vsub_mem_direction x.property hp⟩
         invFun := fun x=>⟨x.val+ᵥp,AffineSubspace.vadd_mem_of_mem_direction x.property hp⟩
         left_inv := by intro x; apply Subtype.ext; exact vsub_vadd _ _
         right_inv := by intro x; apply Subtype.ext; exact vadd_vsub _ _}

theorem geo_card {d:ℕ} (A:GeoFlat d) : (A.val:Set V).ncard=q^d := by
  classical
  rw [←Nat.card_coe_set_eq] -- check
  rw [Nat.card_congr (geoEquivDirection A)]
  let := Fintype.ofFinite A.val.direction
  rw [Nat.card_eq_fintype_card,Module.card_eq_pow_finrank (K:=F),ZMod.card,A.property.2]

end ChainChar
