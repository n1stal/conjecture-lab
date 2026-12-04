module
public import CausalProof.MonodromyTape
public import Mathlib.Algebra.Group.Pi.Hom
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section
noncomputable section

namespace CommonMonodromy
open scoped BigOperators
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.style.haveILetI false

/-- Faithful collective action: knowing each orbit action determines
the whole ambient permutation, even though different ordinary seeds
may realize the different orbits. -/
def collectiveAction {A:Type}(G:Subgroup (Equiv.Perm A)):
    G →*((a:A) → OrbitGroup G a) where
  toFun g a := (orbitAction G a).rangeRestrict g
  map_one':=by funext a;exact map_one _
  map_mul' g h:=by funext a;exact map_mul _ _ _

theorem collective_injective {A:Type}(G:Subgroup (Equiv.Perm A)):
    Function.Injective (collectiveAction G) := by
  intro g h he
  apply Subtype.ext
  ext a
  let u:Orbit G a:=⟨a,⟨1,rfl⟩⟩
  have h1:=congrFun he a
  have h2:=congrArg Subtype.val h1
  have h3:=congrArg (fun p:Equiv.Perm (Orbit G a) => (p u).val) h2
  exact h3

/-- A finite product of solvable groups is solvable, by a common bound
on their derived series. This avoids any possible infinite-product
assumption. -/
theorem finite_pi_solvable {I:Type}[Fintype I](H:I → Type)
    [∀i,Group (H i)](hs:∀i,Group.IsSolvable (H i)):
    Group.IsSolvable ((i:I) → H i) := by
  classical
  choose ell hell using fun i => (Group.isSolvable_def (H i)).mp (hs i)
  let N:=∑ i:I,ell i
  have hN(i:I):Subgroup.derivedSeries (H i) N=⊥:=by
    have hi:ell i ≤ N:=Finset.single_le_sum (fun j (_:j∈(Finset.univ:Finset I)) => Nat.zero_le _) (Finset.mem_univ i)
    apply le_antisymm _ bot_le
    rw [←hell i]
    exact Subgroup.derivedSeries_antitone (H i) hi
  refine ⟨⟨N,?_⟩⟩
  apply le_antisymm _ bot_le
  intro g hg
  apply Subgroup.mem_bot.mpr
  funext i
  let f:=Pi.evalMonoidHom H i
  have hm:f g∈(Subgroup.derivedSeries ((i:I) → H i) N).map f:=⟨g,hg,rfl⟩
  have hp:=Subgroup.map_derivedSeries_le_derivedSeries f N hm
  rw [hN] at hp
  exact Subgroup.mem_bot.mp hp

theorem card_dvd_of_group_embedding {G H:Type}[Group G][Group H](f:G →*H)
    (hf:Function.Injective f):Nat.card G∣Nat.card H := by
  have hfi:Function.Injective f.rangeRestrict:=by
    intro a b h
    apply hf
    exact congrArg Subtype.val h
  let E:=Equiv.ofBijective f.rangeRestrict ⟨hfi,f.rangeRestrict_surjective⟩
  rw [Nat.card_congr E]
  exact f.range.card_subgroup_dvd_card

/-- A finite permutation group is q-admissible iff every one of its
faithful orbit action quotients is q-admissible. -/
theorem admissible_iff_orbits {A:Type}[Fintype A](q:ℕ)
    (G:Subgroup (Equiv.Perm A)):
    Admissible q G↔∀ a:A,Admissible q (OrbitGroup G a) := by
  classical
  constructor
  · intro h a
    let f: G →*OrbitGroup G a:=(orbitAction G a).rangeRestrict
    letI: Group.IsSolvable G:=h.1
    refine ⟨Group.isSolvable_of_surjective (MonoidHom.rangeRestrict_surjective (orbitAction G a)),?_⟩
    obtain ⟨k,hk⟩:=h.2
    exact ⟨k,(Subgroup.card_range_dvd (orbitAction G a)).trans hk⟩
  · intro h
    let f:=collectiveAction G
    letI : Group.IsSolvable ((a:A) → OrbitGroup G a):=
      finite_pi_solvable _ (fun a => (h a).1)
    refine ⟨Group.isSolvable_of_isSolvable_injective (f:=f) (collective_injective G),?_⟩
    choose k hk using fun a:A => (h a).2
    refine ⟨∑ a:A,k a,?_⟩
    apply (card_dvd_of_group_embedding f (collective_injective G)).trans
    rw [Nat.card_pi,←Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_dvd_prod_of_dvd _ _ (fun a _ => hk a)

/-- The whole normalized monodromy group of every actual exact
same-order protocol is solvable, and its finite order divides
some power of the homogeneous resource alphabet size. -/
theorem whole_exact_necessary {X Y A Ω M:Type}[Fintype X][Fintype Y][Fintype A]
    (q:ℕ)[NeZero q][FunLike M (Set Ω) ENNReal][MeasureTheory.OuterMeasureClass M Ω]
    (μ:M)(P:Ω → GProtocol (constantSizes q) X Y A)
    (π:X → Y → Equiv.Perm A)(x0:X)(y0:Y)(h:gTapeExact μ P π):
    Admissible q (monodromy (normalize π x0 y0)) :=
  (admissible_iff_orbits q _).mpr (permutation_exact_necessary q μ P π x0 y0 h)

#print axioms collective_injective
#print axioms admissible_iff_orbits
#print axioms whole_exact_necessary
end CommonMonodromy
