module
public import SpreadAlgebra
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Range
@[expose] public section
namespace ChainChar
open Set
open scoped Affine

abbrev E := V ⊕ K

def GeoFlat (d:ℕ) := {A:AffineSubspace F V // (A:Set V).Nonempty ∧ Module.finrank F A.direction=d}

instance (d:ℕ) : Finite (GeoFlat d) := Finite.of_injective (fun A=> ((A.val:AffineSubspace F V): Set V)) (by
  intro A B h; apply Subtype.ext; exact AffineSubspace.ext (Set.ext_iff.mp h))

def geoLineSet (A:GeoFlat 1) : Set E := Sum.inl '' (A.val:Set V)

def graphAffineMap (a b c:K) : K →ᵃ[F] V where
  toFun x := (x,graphVal a b c x)
  linear := (LinearMap.id : K →ₗ[F] K).prod (graphLin a b)
  map_vadd' p v := by
    apply Prod.ext
    · rfl
    · simp [graphVal,map_add,add_assoc]

def graphPlane (a b c:K) : AffineSubspace F V := (graphAffineMap a b c).range

theorem mem_graphPlane (a b c:K)(p:V) : p∈graphPlane a b c ↔ p.2=graphVal a b c p.1 := by
  change (∃x:K, (x,graphVal a b c x)=p) ↔ _
  constructor
  · rintro ⟨x,h⟩; have hh:=Prod.mk.inj h; rw [←hh.1,←hh.2]
  · intro h; exact ⟨p.1,Prod.ext rfl h.symm⟩

theorem graphPlane_unique {a b c a' b' c':K}(h:graphPlane a b c=graphPlane a' b' c') : a=a' ∧ b=b' ∧ c=c' := by
  apply graph_params_unique
  intro x
  have hm : (x,graphVal a b c x) ∈ graphPlane a b c := (mem_graphPlane _ _ _ _).2 rfl
  rw [h] at hm
  exact (mem_graphPlane _ _ _ _).1 hm

theorem graphPlane_dim (a b c:K) : (graphPlane a b c:Set V).Nonempty ∧ Module.finrank F (graphPlane a b c).direction=2 := by
  refine ⟨⟨(0,c),?_⟩,?_⟩
  · change (0,c) ∈ graphPlane a b c; rw [mem_graphPlane]; simp [graphVal]
  · rw [graphPlane,AffineMap.direction_range_eq_range_linear]
    change Module.finrank F ((LinearMap.id:K→ₗ[F] K).prod (graphLin a b)).range=2
    rw [LinearMap.finrank_range_of_inj (by intro x y h; exact congrArg Prod.fst h)]
    simp [K,Module.finrank_prod]

def graphGeo (a b c:K) : GeoFlat 2 := ⟨graphPlane a b c,graphPlane_dim a b c⟩

def tagSet (A:GeoFlat 2) : Set K := {b | ∃ a c, A.val=graphPlane a b c}

def geoPlaneSet (A:GeoFlat 2) : Set E := (Sum.inl '' (A.val:Set V)) ∪ (Sum.inr '' tagSet A)

def vertical (A:GeoFlat 1) : Prop := ∀p p', p∈A.val → p'∈A.val → p.1=p'.1

def verticalSet (A:GeoFlat 1)(b:K) : Set E := geoLineSet A ∪ {Sum.inr b}

def geoLines : Set (Set E) := Set.range geoLineSet ∪ {L | ∃ x y:E,x≠y ∧ ( (∃ b:K,x=Sum.inr b) ∨ (∃ b:K,y=Sum.inr b)) ∧ L={x,y}}

def geoPlanes : Set (Set E) := Set.range geoPlaneSet ∪
  ({H | ∃(A:GeoFlat 1)(b:K),vertical A ∧ H=verticalSet A b} ∪
   {H | ∃ (x y z:E),x≠y ∧ x≠z ∧ y≠z ∧ (∃ b c:K, y=Sum.inr b ∧ z=Sum.inr c) ∧ H={x,y,z}})

end ChainChar
