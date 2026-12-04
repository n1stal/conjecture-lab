module
public import ResourceTree
public import RawAdaptiveWiring
public import SimplexPhysical
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
@[expose] public section
noncomputable section
set_option linter.style.haveILetI false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSectionVars false

open scoped BigOperators Matrix
open FiniteQuantumNoUnit
namespace SimplexQuantum
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

variable {n:ℕ}

def AvoidsOrth (P:NSBehavior (Context n) (Context n) (Coord n) (Coord n)) : Prop :=
  ∀ g h a b, rdot (rayVector (basisLabel g a)) (rayVector (basisLabel h b))=0 →
    P.prob g h a b=0

/-- Context-independent effective marginals for all identically
labelled rays, forced by the actual orthogonal Born zeros and NS. -/
theorem same_label_marginal (hn:0<n)
    (P:NSBehavior (Context n) (Context n) (Coord n) (Coord n))
    (hw:AvoidsOrth P)(g h:Context n)(a b:Coord n)
    (he:basisLabel g a=basisLabel h b) : P.left g a=P.right h b := by
  have hL : (∑ j:Coord n,P.prob g h a j)=P.prob g h a b := by
    apply Finset.sum_eq_single b
    · intro j hj hne
      apply hw
      rw [he,basis_orth hn]
      simp [Ne.symm hne]
    · simp
  have hR : (∑ i:Coord n,P.prob g h i b)=P.prob g h a b := by
    apply Finset.sum_eq_single a
    · intro i hi hne
      apply hw
      rw [←he,basis_orth hn]
      simp [hne]
    · simp
  calc
    P.left g a=∑ j:Coord n,P.prob g h a j := (P.left_mass g h a).symm
    _=P.prob g h a b := hL
    _=∑ i:Coord n,P.prob g h i b := hR.symm
    _=P.right h b := P.right_mass g h b

def representative (hn:0<n)(r:Ray n) : Context n×Coord n :=
  Classical.choose (basisLabel_onto hn r)

lemma representative_spec (hn:0<n)(r:Ray n) :
    basisLabel (representative hn r).1 (representative hn r).2=r :=
  Classical.choose_spec (basisLabel_onto hn r)

def weight (hn:0<n)
    (P:NSBehavior (Context n) (Context n) (Coord n) (Coord n))(r:Ray n):ℝ :=
  P.left (representative hn r).1 (representative hn r).2

theorem context_weight (hn:0<n)
    (P:NSBehavior (Context n) (Context n) (Coord n) (Coord n))
    (hw:AvoidsOrth P)(g:Context n)(a:Coord n) :
    P.left g a=weight hn P (basisLabel g a) := by
  let z := representative hn (basisLabel g a)
  have hz : basisLabel z.1 z.2=basisLabel g a := representative_spec hn _
  calc
    P.left g a=P.right z.1 z.2 :=
      same_label_marginal hn P hw g z.1 a z.2 hz.symm
    _=P.left z.1 z.2 :=
      (same_label_marginal hn P hw z.1 z.1 z.2 z.2 rfl).symm
    _=_ := rfl

/-- The HJS incidence identity is an exact integer obstruction for
resource marginals. It gives 1/n, without a finite-field argument. -/
theorem incidence_equation (hn:0<n)
    (P:NSBehavior (Context n) (Context n) (Coord n) (Coord n))
    (hw:AvoidsOrth P) : (n:ℝ)*(∑ r:Ray n,weight hn P r)=((n:ℝ)+1)^2 := by
  have hc (g:Context n) : ∑ a:Coord n,weight hn P (basisLabel g a)=1 := by
    simp_rw [←context_weight hn P hw]
    exact P.left_norm g
  calc
    _=∑ g:Context n,∑ a:Coord n,weight hn P (basisLabel g a) :=
      (incidence_count _).symm
    _=∑ g:Context n,(1:ℝ) := by simp_rw [hc]
    _=_ := by
      simp [Finset.sum_const,nsmul_eq_mul,Context,Fintype.card_prod]
      push_cast
      ring

theorem no_tree_perfect {L X Y U V:Type} [Fintype U] [Fintype V]
    (S:L→NSBehavior X Y U V) (hn:0<n)
    (hm:1/(n:ℝ)∉marginalRing S)
    (P:NSBehavior (Context n) (Context n) (Coord n) (Coord n))
    (hP:LocalTreeCompatible S P) : ¬AvoidsOrth P := by
  intro hw
  have hs : (∑ r:Ray n,weight hn P r)∈marginalRing S :=
    (marginalRing S).sum_mem (fun r hr=>effective_marginal_mem hP _ _)
  have hh : (((n+2:ℕ):ℝ))∈marginalRing S := (marginalRing S).natCast_mem _
  have hval : 1/(n:ℝ)=(∑ r:Ray n,weight hn P r)-((n+2:ℕ):ℝ) := by
    apply (div_eq_iff (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn))).mpr
    push_cast
    nlinarith [incidence_equation hn P hw]
  apply hm
  rw [hval]
  exact (marginalRing S).sub_mem hs hh

theorem no_mixture_perfect {L X Y U V K:Type} [Fintype U] [Fintype V] [Fintype K]
    (S:L→NSBehavior X Y U V)(hn:0<n)
    (hm:1/(n:ℝ)∉marginalRing S)
    (M:@TreeMixture L X Y U V (Context n) (Coord n) K _ _ _ _ _ S) :
    ¬(∀ g h a b,rdot (rayVector (basisLabel g a)) (rayVector (basisLabel h b))=0 →
      M.prob g h a b=0) := by
  intro hw
  obtain ⟨j,hj⟩ := M.some_positive
  apply (no_tree_perfect S hn hm (M.comp j) (M.compatible j))
  intro g h a b ho
  exact M.component_zero j hj g h a b (hw g h a b ho)

/-- One fixed finite physical quantum experiment excludes every finite
deterministic independent-resource wiring and every ordinary convex
mixture of such protocols. The witness uses Schmidt dimension 2n,
(n+1)^2 settings per party and 2n outcomes per setting. -/
structure FixedObstruction {L X Y U V:Type} [Fintype U] [Fintype V]
    (S:L→NSBehavior X Y U V)(n:ℕ) : Prop where
  projective : ∀ g:Context n,∀ a:Coord n,PVM g a*PVM g a=PVM g a
  hermitian : ∀ g:Context n,∀ a:Coord n,(PVM g a)ᴴ=PVM g a
  complete : ∀ g:Context n,∑ a:Coord n,PVM g a=1
  ketNorm : (∑ i:Coord n,∑ j:Coord n,Complex.normSq
    (diagonalKet (fun _ : Coord n=>1) i j))=(2*n:ℕ)
  born_nonneg : ∀ g h:Context n,∀ a b:Coord n,0≤target g h a b
  born_norm : ∀ g h:Context n,∑ a:Coord n,∑ b:Coord n,target g h a b=1
  quantum_perfect : ∀ g h:Context n,∀ a b:Coord n,
    rdot (rayVector (basisLabel g a)) (rayVector (basisLabel h b))=0 →
      target g h a b=0
  no_det : ∀ P:NSBehavior (Context n) (Context n) (Coord n) (Coord n),
    LocalTreeCompatible S P → ¬AvoidsOrth P
  no_mix : ∀ (K:Type) [Fintype K]
    (M:@TreeMixture L X Y U V (Context n) (Coord n) K _ _ _ _ _ S),
    ¬(∀ g h a b,rdot (rayVector (basisLabel g a)) (rayVector (basisLabel h b))=0 →
      M.prob g h a b=0)
  no_exact : ∀ (K:Type) [Fintype K]
    (M:@TreeMixture L X Y U V (Context n) (Coord n) K _ _ _ _ _ S),
    ¬(∀ g h a b,M.prob g h a b=target g h a b)

theorem obstruction_from_missing {L X Y U V:Type} [Fintype U] [Fintype V]
    (S:L→NSBehavior X Y U V)(hn:0<n)
    (hm:1/(n:ℝ)∉marginalRing S) : FixedObstruction S n where
  projective := PVM_idem hn
  hermitian := PVM_herm
  complete := PVM_complete hn
  ketNorm := target_ket_norm n
  born_nonneg := target_nonneg
  born_norm := target_norm hn
  quantum_perfect := target_zero
  no_det := no_tree_perfect S hn hm
  no_mix := fun _ _ M=>no_mixture_perfect S hn hm M
  no_exact := by
    intro K _ M he
    apply (no_mixture_perfect S hn hm M)
    intro g h a b ho
    rw [he,target_zero g h a b ho]

/-- Literal raw labelled adaptive independent-copy model, with arbitrary
separate query orders on the two sides. -/
theorem FixedObstruction.no_raw {L X Y U V C:Type}
    [Fintype U] [Fintype V] [DecidableEq C]
    {S:L→NSBehavior X Y U V} (h:FixedObstruction S n)
    (W:RawWiring C L X Y U V (Context n) (Coord n))
    (P:NSBehavior (Context n) (Context n) (Coord n) (Coord n))
    (hp:∀ g h a b,P.prob g h a b=W.prob S g h a b) : ¬AvoidsOrth P :=
  h.no_det P (raw_compatible S W P hp)

theorem FixedObstruction.no_raw_mix {L X Y U V C K:Type}
    [Fintype U] [Fintype V] [DecidableEq C] [Fintype K]
    {S:L→NSBehavior X Y U V} (h:FixedObstruction S n)
    (W:K→RawWiring C L X Y U V (Context n) (Coord n))
    (P:K→NSBehavior (Context n) (Context n) (Coord n) (Coord n))
    (hp:∀ j g h a b,(P j).prob g h a b=(W j).prob S g h a b)
    (w:K→ℝ)(hw:∀ j,0≤w j)(hn:∑ j,w j=1) :
    ¬(∀ g h a b,rdot (rayVector (basisLabel g a)) (rayVector (basisLabel h b))=0 →
      ∑ j,w j*(W j).prob S g h a b=0) := by
  let M : @TreeMixture L X Y U V (Context n) (Coord n) K _ _ _ _ _ S :=
    ⟨P,fun j=>raw_compatible S (W j) (P j) (hp j),w,hw,hn⟩
  intro he
  apply h.no_mix K M
  intro g h a b ho
  unfold TreeMixture.prob
  change (∑ j,w j*(P j).prob g h a b)=0
  simp_rw [hp]
  exact he g h a b ho

#print axioms incidence_equation
#print axioms no_tree_perfect
#print axioms FixedObstruction.no_raw_mix
end SimplexQuantum
