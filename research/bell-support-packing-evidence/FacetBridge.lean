module
public import CornerGeneral

@[expose] public section
namespace GillBell
open scoped BigOperators
noncomputable section
variable {A B OA OB : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

/-- Event evaluation on deterministic strategies. -/
def event [DecidableEq OA] [DecidableEq OB] (x:A) (y:B) (o:OA) (p:OB)
    (a:A→OA) (b:B→OB) : ℝ := if a x=o ∧ b y=p then 1 else 0

/-- The affine span of the tight deterministic vertices is a hyperplane:
in the space of all Bell-affine functions modulo no-signalling identities,
every function vanishing on it is a scalar multiple of its slack. The
second condition excludes exactly multiples of the single-event faces. -/
def ProperFacet [DecidableEq OA] [DecidableEq OB]
    (W:A→B→OA→OB→ℝ) (L:ℝ) : Prop :=
  (∀ (H:A→B→OA→OB→ℝ) (c:ℝ),
    (∀ a b,payoff W a b=L → c-payoff H a b=0) →
      ∃ k:ℝ,∀ a b,c-payoff H a b = k*(L-payoff W a b)) ∧
  (∀ x y (o:OA) (p:OB) (k:ℝ),
    ¬∀ a b,L-payoff W a b=k*event x y o p a b)


theorem event_payoff [DecidableEq OA] [DecidableEq OB]
    (x:A) (y:B) (o:OA) (p:OB) (a:A→OA) (b:B→OB) :
    payoff (fun i j u v=> if i=x ∧ j=y ∧ u=o ∧ v=p then (1:ℝ) else 0) a b =
      event x y o p a b := by
  unfold payoff event
  by_cases h : a x=o ∧ b y=p
  · have hsum (i:A) : (∑ j,if i=x ∧ j=y ∧ a i=o ∧ b j=p then (1:ℝ) else 0) =
        if i=x then 1 else 0 := by
      by_cases hi:i=x
      · subst i
        rw [Finset.sum_eq_single y]
        · simp [h.1,h.2]
        · intro j _ hj
          simp [hj]
        · simp
      · simp [hi]
    simp [hsum,h,Finset.sum_ite_eq']
  · have hsum (i:A) (j:B) : (if i=x ∧ j=y ∧ a i=o ∧ b j=p then (1:ℝ) else 0)=0 := by
      split
      · rename_i hh
        exact False.elim (h (by simpa [hh.1,hh.2.1] using hh.2.2))
      · rfl
    simp [hsum,h]

theorem facet_event_coverage [DecidableEq OA] [DecidableEq OB]
    (W:A→B→OA→OB→ℝ) (L:ℝ) (hf:ProperFacet W L) :
    ∀ x y (o:OA) (p:OB), ∃ a b,payoff W a b=L ∧ a x=o ∧ b y=p := by
  intro x y o p
  by_contra! hno
  let H : A→B→OA→OB→ℝ := fun i j u v=>if i=x ∧ j=y ∧ u=o ∧ v=p then 1 else 0
  have hs : ∀ a b,payoff W a b=L → 0-payoff H a b=0 := by
    intro a b hab
    rw [show payoff H a b=event x y o p a b from event_payoff x y o p a b]
    simp [event]
    exact hno a b hab
  obtain ⟨k,hk⟩ := hf.1 H 0 hs
  have hka := hk (fun _=>o) (fun _=>p)
  rw [show payoff H (fun _=>o) (fun _=>p)=event x y o p (fun _=>o) (fun _=>p) from
      event_payoff x y o p _ _] at hka
  have hk0:k≠0 := by
    intro h0
    simp [event,h0] at hka
  apply hf.2 x y o p (-1/k)
  intro a b
  have hab := hk a b
  rw [show payoff H a b=event x y o p a b from event_payoff x y o p a b] at hab
  apply (mul_left_cancel₀ hk0)
  have hh : k * ((-1/k) * event x y o p a b) = -event x y o p a b := by field_simp
  rw [hh]
  linarith

/-- Tight graph has equal or disjoint row neighbourhoods; this is the
precise incidence characterization of a union of complete bipartite
components. -/
def BicliqueZeros (W:A→B→OA→OB→ℝ) (L:ℝ) : Prop :=
  ∀ a a' b, payoff W a b=L → payoff W a' b=L →
    ∀ b', payoff W a b'=L ↔ payoff W a' b'=L

/-- Every proper facet not violated even by the explicit two-qubit Born
family must have biclique zeros. -/
theorem no_quantum_advantage_bicliques [DecidableEq OA] [DecidableEq OB]
    (W:A→B→OA→OB→ℝ) (L:ℝ) (hvalid:∀ a b,payoff W a b≤L)
    (hf:ProperFacet W L)
    (hquantum:∀ a₀ a₂ b₀ b₂ ε u v, 0<ε →
      restrictedBornScore W a₀ a₂ b₀ b₂ ε u v≤L) : BicliqueZeros W L := by
  have he := facet_event_coverage W L hf
  intro a a' b hab ha'b b'
  constructor
  · intro hab'
    by_contra hneq
    have hlt : payoff W a' b'<L := lt_of_le_of_ne (hvalid a' b') hneq
    obtain ⟨a₂,b₂,ε,u,v,heps,hv⟩ :=
      full_corner_violation W L hvalid he a a' b b' hab ha'b hab' hlt
    exact (not_lt_of_ge (hquantum a a₂ b b₂ ε u v heps)) hv
  · intro ha'b'
    by_contra hneq
    have hlt : payoff W a b'<L := lt_of_le_of_ne (hvalid a b') hneq
    obtain ⟨a₂,b₂,ε,u,v,heps,hv⟩ :=
      full_corner_violation W L hvalid he a' a b b' ha'b hab ha'b' hlt
    exact (not_lt_of_ge (hquantum a' a₂ b b₂ ε u v heps)) hv

#print axioms no_quantum_advantage_bicliques
end
end GillBell
