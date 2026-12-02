module
public import Nested
public import Mathlib.Data.Fintype.Powerset
@[expose] public section
open Finset
namespace BuiltSets
variable {L:Type} [Lattice L] [OrderBot L] [DecidableEq L] [Fintype L]
variable {G H J:Finset L}

/-- The ambient join exists: intersect all building-set upper bounds. -/
theorem building_join_exists (hG:Building G) (hH:Building H):∃J,BuildingJoin G H J :=by
  classical
  let J:Finset L:=univ.filter (fun x=>∀K:Finset L,Building K→G⊆K→H⊆K→x∈K)
  have memJ (x:L):x∈J ↔ ∀K:Finset L,Building K→G⊆K→H⊆K→x∈K :=by simp [J]
  have hGJ:G⊆J:=fun x hx=>(memJ x).mpr (fun K hK hGK hHK=>hGK hx)
  have hHJ:H⊆J:=fun x hx=>(memJ x).mpr (fun K hK hGK hHK=>hHK hx)
  let U:Finset L:=univ.erase ⊥
  have hGU:G⊆U:=fun x hx=>mem_erase.mpr ⟨fun he=>hG.1 (he ▸ hx),mem_univ _⟩
  have hHU:H⊆U:=fun x hx=>mem_erase.mpr ⟨fun he=>hH.1 (he ▸ hx),mem_univ _⟩
  have hU0:⊥∉U:=by simp [U]
  have hUb:Building U:=building_extension hG hGU hU0 (by
    intro a ha b hb h
    exact mem_erase.mpr ⟨fun he=>h (le_bot_iff.mp ((inf_le_left.trans le_sup_left).trans (le_of_eq he))),mem_univ _⟩)
  have hJ0:⊥∉J:=fun h=>hU0 ((memJ _).mp h U hUb hGU hHU)
  have hJc:OverlapClosed J:=by
    intro a ha b hb hab
    apply (memJ _).mpr
    intro K hK hGK hHK
    exact building_overlap hK a ((memJ _).mp ha K hK hGK hHK) b ((memJ _).mp hb K hK hGK hHK) hab
  exact ⟨J,building_extension hG hGJ hJ0 hJc,hGJ,hHJ,fun K hK hGK hHK x hx=>(memJ x).mp hx K hK hGK hHK⟩

/-- Flag building sets are closed under the ambient building-set join,
in every finite lattice (in particular, in every finite geometric lattice). -/
theorem flag_join (hG:Building G) (hH:Building H) (hfG:Flag G) (hfH:Flag H)
    (hJ:BuildingJoin G H J):Flag J :=by
  classical
  intro S hS hanti hcard hjoin
  by_contra hbad
  have hpair:∀s∈S,∀t∈S,s≠t→s⊔t∉J:=by
    intro s hs t ht hne hj
    exact hbad ⟨s,hs,t,ht,hne,hj⟩
  let x:=S.sup id
  have hJc:=building_overlap hJ.1
  have hSp:∀s∈S,∀t∈S,s≠t→s⊓t=⊥:=by
    intro s hs t ht hne
    by_contra h
    exact hpair s hs t ht hne (hJc s (hS hs) t (hS ht) h)
  let K:Finset L:=univ.filter (fun y=>y≠⊥ ∧ (y≤x→∃s∈S,y≤s))
  have memK (y:L):y∈K ↔ y≠⊥ ∧ (y≤x→∃s∈S,y≤s) :=by simp [K]
  have hK0:⊥∉K:=fun h=>(memK _).mp h |>.1 rfl
  have hGK:G⊆K:=fun g hg=>(memK g).mpr
    ⟨fun h=>hG.1 (h ▸ hg),flag_refine hG hfG hJ.2.1 hJc S hS hpair g hg⟩
  have hHK:H⊆K:=fun g hg=>(memK g).mpr
    ⟨fun h=>hH.1 (h ▸ hg),flag_refine hH hfH hJ.2.2.1 hJc S hS hpair g hg⟩
  have hKc:OverlapClosed K:=by
    intro a ha b hb hab
    apply (memK _).mpr
    refine ⟨fun he=>hab (le_bot_iff.mp ((inf_le_left.trans le_sup_left).trans (le_of_eq he))),?_⟩
    intro hle
    obtain ⟨s,hs,has⟩:=(memK a).mp ha |>.2 (le_sup_left.trans hle)
    obtain ⟨t,ht,hbt⟩:=(memK b).mp hb |>.2 (le_sup_right.trans hle)
    have he:s=t:=by
      by_contra hne
      exact hab (le_bot_iff.mp ((inf_le_inf has hbt).trans (le_of_eq (hSp s hs t ht hne))))
    subst t
    exact ⟨s,hs,sup_le has hbt⟩
  have hKb:=building_extension hG hGK hK0 hKc
  have hxK:x∈K:=hJ.2.2.2 K hKb hGK hHK hjoin
  obtain ⟨s,hs,hxs⟩:=(memK x).mp hxK |>.2 le_rfl
  have hE:0<(S.erase s).card :=by rw [card_erase_of_mem hs];omega
  obtain ⟨t,ht⟩:=card_pos.mp hE
  obtain ⟨hne,ht'⟩:=mem_erase.mp ht
  exact hanti t ht' s hs hne ((le_sup (f:=id) ht').trans hxs)

/-- Existence and closure combined, so the conclusion uses an actual
ambient join, not a different internal or hypothetical operation. -/
theorem flag_join_exists (hG:Building G) (hH:Building H) (hfG:Flag G) (hfH:Flag H):
    ∃J,BuildingJoin G H J ∧ Flag J :=by
  obtain ⟨J,hJ⟩:=building_join_exists hG hH
  exact ⟨J,hJ,flag_join hG hH hfG hfH hJ⟩

#print axioms flag_join_exists
end BuiltSets
