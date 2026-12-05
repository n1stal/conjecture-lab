module
public import KnillDensityCycle
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Genuine order-preserving maps on the complete two-layer poset

No evaluation of the exponentially large map spaces is made. The
upper cardinal bound is an injective sandwich encoding through the
join of lower images, and the lower bound is an actual family of
independent choices on two incomparable layers.
-/
@[expose] public section
noncomputable section
namespace KnillDensity
open scoped BigOperators Classical
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

/-- All lower vertices below all upper vertices, and no strict relation
within either layer. -/
inductive Bipartite (r : ℕ) : Type
  | lower (i : Fin r)
  | upper (i : Fin r)
  deriving DecidableEq

def bipartiteEquiv (r : ℕ) : (Fin r ⊕ Fin r) ≃ Bipartite r where
  toFun
    | Sum.inl i => .lower i
    | Sum.inr i => .upper i
  invFun
    | .lower i => Sum.inl i
    | .upper i => Sum.inr i
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

instance (r : ℕ) : Fintype (Bipartite r) :=
  Fintype.ofEquiv (Fin r ⊕ Fin r) (bipartiteEquiv r)

def BipLE {r : ℕ} (x y : Bipartite r) : Prop :=
  x = y ∨ ∃ i j : Fin r, x = .lower i ∧ y = .upper j

instance (r : ℕ) : PartialOrder (Bipartite r) where
  le := BipLE
  le_refl x := Or.inl rfl
  le_trans x y z hxy hyz := by
    rcases hxy with h | ⟨i,j,hx,hy⟩
    · subst y;exact hyz
    · rcases hyz with h|⟨k,l,hy',hz⟩
      · subst z;exact Or.inr ⟨i,j,hx,hy⟩
      · have hh:=hy.symm.trans hy'
        cases hh
  le_antisymm x y hxy hyx := by
    rcases hxy with h|⟨i,j,hx,hy⟩
    · exact h
    · rcases hyx with h|⟨k,l,hy',hx'⟩
      · exact h.symm
      · have hh:=hy.symm.trans hy'
        cases hh

@[simp] lemma bip_le {r} (x y : Bipartite r) : x≤y ↔ BipLE x y := Iff.rfl
lemma lower_upper {r} (i j : Fin r) : Bipartite.lower i ≤ Bipartite.upper j :=
  Or.inr ⟨i,j,rfl,rfl⟩

abbrev AllMaps (P L : Type*) [PartialOrder P] [PartialOrder L] :=
  {f : P → L // Monotone f}
instance allMapsFintype (P L : Type*) [PartialOrder P] [PartialOrder L]
    [Fintype P] [Fintype L] : Fintype (AllMaps P L) := Fintype.ofFinite _

/-- The literal filters of a finite poset. -/
abbrev Filters (P : Type*) [PartialOrder P] := {s : Finset P // KnillWeak.Filter s}
instance filtersFintype (P : Type*) [PartialOrder P] [Fintype P] :
    Fintype (Filters P) := Fintype.ofFinite _

def upperEmbedding (r : ℕ) : Fin r ↪ Bipartite r :=
  ⟨Bipartite.upper,fun x y h => Bipartite.upper.inj h⟩

/-- Every subset of the upper layer is an actual filter. -/
def upperFilter {r : ℕ} (s : Finset (Fin r)) : Filters (Bipartite r) :=
  ⟨s.map (upperEmbedding r),by
    intro x y hx hxy
    obtain ⟨i,hi,he⟩ := Finset.mem_map.mp hx
    rcases hxy with h | ⟨j,k,hx',hy'⟩
    · subst y;exact hx
    · have hh : Bipartite.upper i = Bipartite.lower j := he.trans hx'
      cases hh⟩

lemma upperFilter_inj (r : ℕ) : Function.Injective (upperFilter (r:=r)) := by
  intro s t h
  apply Finset.map_injective (upperEmbedding r)
  exact congrArg Subtype.val h

lemma filter_lower_bound (r : ℕ) : 2^r ≤ Fintype.card (Filters (Bipartite r)) := by
  have h:=Fintype.card_le_of_injective (upperFilter (r:=r)) (upperFilter_inj r)
  simpa using h

abbrev Sandwich (r : ℕ) :=
  Σ x : CycleSix, (Fin r → Lower x) × (Fin r → Upper x)

def sandwichEncode {r : ℕ} (f : AllMaps (Bipartite r) CycleSix) : Sandwich r :=
  let x := (Finset.univ : Finset (Fin r)).sup (fun i => f.val (.lower i))
  ⟨x,(fun i => ⟨f.val (.lower i),Finset.le_sup (f:=fun j : Fin r => f.val (.lower j)) (Finset.mem_univ i)⟩,
      fun j => ⟨f.val (.upper j),Finset.sup_le (fun i _ => f.property (lower_upper i j))⟩)⟩

def sandwichDecode {r : ℕ} (c : Sandwich r) : Bipartite r → CycleSix
  | .lower i => (c.2.1 i).val
  | .upper j => (c.2.2 j).val

lemma sandwich_encode_inj (r : ℕ) : Function.Injective (sandwichEncode (r:=r)) := by
  intro f g h
  apply Subtype.ext
  have he := congrArg sandwichDecode h
  funext x
  cases x with
  | lower i => exact congrFun he (.lower i)
  | upper j => exact congrFun he (.upper j)

/-- Exact cardinal upper bound, valid at every layer size r. -/
theorem all_maps_upper (r : ℕ) :
    Fintype.card (AllMaps (Bipartite r) CycleSix) ≤ 29^(r+1) := by
  have h := Fintype.card_le_of_injective (sandwichEncode (r:=r)) (sandwich_encode_inj r)
  rw [Fintype.card_sigma] at h
  simp_rw [Fintype.card_prod,Fintype.card_pi_const,←mul_pow] at h
  refine h.trans ?_
  calc
    _ ≤ ∑ x : CycleSix,29^r :=
      Finset.sum_le_sum (fun x _ => Nat.pow_le_pow_left (cycle_interval_product x) r)
    _ = 29^(r+1) := by simp [cycle_card,Nat.mul_comm,pow_succ]

/-- Choosing independently four actual lower rows and four actual upper
rows gives a map of full atom type. -/
def atomMaps {r : ℕ} (i : Fin 6)
    (g : (Fin r → CenterLower i) × (Fin r → Upper (center i))) :
    KnillWeak.TypedMaps (Bipartite r) CycleSix (atom i) Finset.univ :=
  ⟨(fun x => match x with
    | .lower j => (g.1 j).val
    | .upper j => (g.2 j).val),by
      constructor
      · intro x y hxy
        rcases hxy with h|⟨j,k,hx,hy⟩
        · subst y;exact le_rfl
        · subst x;subst y
          exact (g.1 j).property.1.trans (g.2 k).property
      · intro x
        simp only [Finset.mem_univ,iff_true]
        cases x with
        | lower j => exact (g.1 j).property.2
        | upper j => exact (atom_center i).trans (g.2 j).property⟩

lemma atomMaps_inj {r : ℕ} (i : Fin 6) : Function.Injective (atomMaps (r:=r) i) := by
  intro f g h
  apply Prod.ext
  · funext j
    apply Subtype.ext
    exact congrArg (fun m : KnillWeak.TypedMaps (Bipartite r) CycleSix
      (atom i) Finset.univ => m.val (.lower j)) h
  · funext j
    apply Subtype.ext
    exact congrArg (fun m : KnillWeak.TypedMaps (Bipartite r) CycleSix
      (atom i) Finset.univ => m.val (.upper j)) h

theorem full_atom_lower (r : ℕ) (i : Fin 6) :
    16^r ≤ Fintype.card (KnillWeak.TypedMaps (Bipartite r) CycleSix (atom i) Finset.univ) := by
  have h := Fintype.card_le_of_injective (atomMaps (r:=r) i) (atomMaps_inj i)
  rw [Fintype.card_prod,Fintype.card_pi_const,Fintype.card_pi_const,
    center_lower_card,center_upper_card,←mul_pow] at h
  exact h

/-- The bottom also has at least as many full-type maps, since every
atom-type map is a bottom-type map. -/
def atomToBottom {r : ℕ} (f : KnillWeak.TypedMaps (Bipartite r) CycleSix
    (atom (0:Fin 6)) Finset.univ) :
    KnillWeak.TypedMaps (Bipartite r) CycleSix (⊥ : CycleSix) Finset.univ :=
  ⟨f.val,f.property.1,by intro x;simp⟩

lemma atomToBottom_inj (r : ℕ) : Function.Injective (atomToBottom (r:=r)) := by
  intro f g h
  exact Subtype.ext (congrArg (fun m : KnillWeak.TypedMaps (Bipartite r) CycleSix
    (⊥ : CycleSix) Finset.univ => m.val) h)

lemma full_irred_lower (r : ℕ) (a : CycleSix) (ha : KnillWeak.JoinIrred a) :
    16^r ≤ Fintype.card (KnillWeak.TypedMaps (Bipartite r) CycleSix a Finset.univ) := by
  rcases cycle_irred a ha with h|⟨i,h⟩
  · subst a
    exact (full_atom_lower r 0).trans
      (Fintype.card_le_of_injective (atomToBottom (r:=r)) (atomToBottom_inj r))
  · subst a
    exact full_atom_lower r i

#print axioms filter_lower_bound
#print axioms all_maps_upper
#print axioms full_atom_lower
#print axioms full_irred_lower
end KnillDensity
end
