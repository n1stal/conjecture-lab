import JoinImageUpperWF
import Mathlib.Analysis.SpecificLimits.Basic
open scoped BigOperators
noncomputable section
-- The selector and slot types are intentionally independent.
set_option linter.unusedSectionVars false
namespace FranklGeoBranch
variable {I J V : Type} [Fintype I] [Fintype J] [Fintype V] [DecidableEq I] [DecidableEq J] [DecidableEq V]

/-- Fibre space with nonempty selector branch, and k independent private blocks. -/
abbrev Selector (I : Type) [Fintype I] := {S : Finset I // S.Nonempty}

abbrev Local (G : Finset I → J → Finset (Finset V)) (S : Selector I) (k : ℕ) :=
  ∀ (_a : Fin k) (t : J), ↥(G S.val t)

abbrev Config (G : Finset I → J → Finset (Finset V)) (k : ℕ) :=
  Σ S : Selector I, Local G S k

abbrev Ground (I J V : Type) (k : ℕ) := I ⊕ (Fin k × J × V)

def flatten (G : Finset I → J → Finset (Finset V)) (k : ℕ)
    (c : Config G k) : Finset (Ground I J V k) := by
  classical
  exact Finset.univ.filter fun z =>
    match z with
    | Sum.inl i => i ∈ c.1.val
    | Sum.inr (a,t,x) => x ∈ (c.2 a t).val

omit [DecidableEq I] [DecidableEq V] in
@[simp] theorem mem_flatten_sel (G : Finset I → J → Finset (Finset V)) (k : ℕ)
    (c : Config G k) (i : I) :
    Sum.inl i ∈ flatten G k c ↔ i ∈ c.1.val := by simp [flatten]

omit [DecidableEq I] [DecidableEq V] in
@[simp] theorem mem_flatten_priv (G : Finset I → J → Finset (Finset V)) (k : ℕ)
    (c : Config G k) (a : Fin k) (t : J) (x : V) :
    Sum.inr (a,t,x) ∈ flatten G k c ↔ x ∈ (c.2 a t).val := by simp [flatten]

omit [DecidableEq I] [DecidableEq V] in
theorem flatten_injective (G : Finset I → J → Finset (Finset V)) (k : ℕ) :
    Function.Injective (flatten G k) := by
  intro ⟨S,u⟩ ⟨T,v⟩ e
  have hST : S=T := by
    apply Subtype.ext
    ext i
    have z := congrArg (fun F : Finset (Ground I J V k) => Sum.inl i ∈ F) e
    simpa using Iff.of_eq z
  subst T
  congr 1
  funext a t
  apply Subtype.ext
  ext x
  have z := congrArg (fun F : Finset (Ground I J V k) => Sum.inr (a,t,x) ∈ F) e
  simpa using Iff.of_eq z

def actual (G : Finset I → J → Finset (Finset V)) (k : ℕ) :
    Finset (Finset (Ground I J V k)) :=
  Finset.univ.map ⟨flatten G k,flatten_injective G k⟩

theorem actual_uc (G : Finset I → J → Finset (Finset V)) (k : ℕ)
    (h : ∀ S T : Selector I, ∀ t : J, ∀ X ∈ G S.val t, ∀ Y ∈ G T.val t,
      X∪Y ∈ G (S.val∪T.val) t) :
    FranklWeighted.UnionClosed (actual G k) := by
  intro X hx Y hy
  obtain ⟨u,_,rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨v,_,rfl⟩ := Finset.mem_map.mp hy
  let W : Selector I := ⟨u.1.val∪v.1.val,u.1.property.inl⟩
  let w : Config G k := ⟨W,fun a t => ⟨(u.2 a t).val∪(v.2 a t).val,
    h u.1 v.1 t _ (u.2 a t).property _ (v.2 a t).property⟩⟩
  apply Finset.mem_map.mpr ⟨w,Finset.mem_univ _,?_⟩
  ext z
  cases z with
  | inl i => simp [w,W]
  | inr p => obtain ⟨a,t,x⟩ := p; simp [w]

omit [DecidableEq V] in
theorem actual_noEmpty (G : Finset I → J → Finset (Finset V)) (k : ℕ) :
    ∅ ∉ actual G k := by
  intro h
  obtain ⟨u,_,e⟩ := Finset.mem_map.mp h
  obtain ⟨i,hi⟩ := u.1.property
  have hh : Sum.inl i ∈ flatten G k u := (mem_flatten_sel G k u i).2 hi
  change flatten G k u = ∅ at e
  rw [e] at hh
  exact Finset.notMem_empty _ hh

def fibreRank (G : Finset I → J → Finset (Finset V)) (S : Selector I) : ℕ :=
  ∏ t, (G S.val t).card

omit [Fintype V] [DecidableEq V] in
theorem local_card (G : Finset I → J → Finset (Finset V)) (S : Selector I) (k : ℕ) :
    Fintype.card (Local G S k) = (fibreRank G S)^k := by
  simp [Local,Fintype.card_pi,fibreRank]

omit [DecidableEq V] in
theorem actual_card (G : Finset I → J → Finset (Finset V)) (k : ℕ) :
    (actual G k).card = ∑ S : Selector I, (fibreRank G S)^k := by
  simp [actual,Fintype.card_sigma,Config,fibreRank]

#print axioms actual_uc
#print axioms actual_noEmpty
#print axioms actual_card
end FranklGeoBranch
