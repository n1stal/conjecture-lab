module
public import DichotomyStatement
public import SimplexUniversalNegative
public import SimplexPR
public import SeedOrdinary
public import ExpectedSolution
@[expose] public section
noncomputable section

open scoped BigOperators Matrix MeasureTheory
open MeasureTheory
namespace NonlocalDichotomy
open Statement
set_option maxHeartbeats 10000000
set_option maxRecDepth 4096
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

/-- Exact bridge from the independent raw probability record. -/
def canonicalBox {X Y U V:Type} [Fintype U] [Fintype V]
    (P:Box X Y U V) : FiniteQuantumNoUnit.NSBehavior X Y U V :=
  ⟨P.prob,P.left,P.right,P.nonneg,P.left_mass,P.right_mass,P.left_norm,P.right_norm⟩

def canonicalTree {L X U O:Type} : QueryTree L X U O→
    FiniteQuantumNoUnit.LocalTree L X U O
  | .leaf o => .leaf o
  | .query l x children => .query l x (fun u=>canonicalTree (children u))

theorem tree_eval_bridge {L X U O:Type} [Fintype U] [DecidableEq O]
    (m:L→X→U→ℝ)(t:QueryTree L X U O)(o:O) :
    (canonicalTree t).eval m o=t.eval m o := by
  induction t with
  | leaf a => rfl
  | query l x children ih =>
    simp only [canonicalTree,FiniteQuantumNoUnit.LocalTree.eval,QueryTree.eval,ih]

theorem compatible_bridge {L X Y U V G O:Type} [Fintype U] [Fintype V]
    [Fintype O] [DecidableEq O] {S:L→Box X Y U V}{P:Box G G O O}
    (h:Compatible S P) :
    FiniteQuantumNoUnit.LocalTreeCompatible (fun l=>canonicalBox (S l))
      (canonicalBox P) := by
  obtain ⟨t,ht⟩:=h
  refine ⟨⟨fun g=>canonicalTree (t g),?_⟩⟩
  intro g o
  change P.left g o=(canonicalTree (t g)).eval (fun r=>(S r).left) o
  rw [tree_eval_bridge]
  exact ht g o

theorem born_bridge {n:ℕ}(g h:Context n)(a b:Coord n) :
    Born (@SimplexQuantum.PVM n) g h a b=SimplexQuantum.target g h a b := by
  unfold Born SimplexQuantum.target FiniteQuantumNoUnit.diagBorn
  simp [ket,FiniteQuantumNoUnit.diagonalKet,Finset.sum_const,nsmul_eq_mul]

/-- No weakening of the actual independent statement: preserve all
raw projectors, ket normalization, Born cells, and arbitrary seeds. -/
theorem physical_bridge {L X Y U V:Type} [Fintype U] [Fintype V]
    {n:ℕ}(hn:0<n)(S:L→Box X Y U V)
    (H:SimplexQuantum.FixedObstruction (fun r=>canonicalBox (S r)) n) :
    PhysicalObstruction S n (@SimplexQuantum.PVM n) := by
  refine ⟨H.projective,H.hermitian,H.complete,?_,?_,?_,?_,?_,?_⟩
  · intro g a
    have ht := congrArg (fun t:ℝ=>(t:ℂ))
      (SimplexQuantum.projector_trace hn (SimplexQuantum.basisLabel g a))
    simpa [SimplexQuantum.PVM,SimplexQuantum.projector,Complex.ofReal_sum] using ht
  · simpa [ket,FiniteQuantumNoUnit.diagonalKet] using H.ketNorm
  · intro g h a b
    rw [born_bridge]
    exact H.born_nonneg g h a b
  · intro g h
    simp_rw [born_bridge]
    exact H.born_norm g h
  · intro P hP hw
    apply H.no_det (canonicalBox P) (compatible_bridge hP)
    intro g h a b ho
    apply hw g h a b
    rw [born_bridge]
    exact H.quantum_perfect g h a b ho
  · intro Ω iΩ μ iμ P hP hInt hw
    have hc : ∀ᵐ ω ∂μ,FiniteQuantumNoUnit.LocalTreeCompatible
        (fun r=>canonicalBox (S r)) (canonicalBox (P ω)) := by
      filter_upwards [hP] with ω hω
      exact compatible_bridge hω
    apply H.no_ordinary_seed μ (fun ω=>canonicalBox (P ω)) hc hInt
    intro g h a b ho
    apply hw g h a b
    rw [born_bridge]
    exact H.quantum_perfect g h a b ho

/-- Erase the proof field only; every bit/circuit function is identical. -/
def eraseCircuit {X Y A:Type} {k:ℕ}(Q:ExpectedPR.Data X Y A k) :
    Circuit X Y A k :=
  ⟨Q.encode,Q.decode,Q.perm⟩

section CircuitBridge
variable {X Y A:Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable [Fintype A] [DecidableEq A] {k:ℕ} (Q:ExpectedPR.Data X Y A k)

theorem raw_bridge (x:X)(y:Y)(α β:Transcript X Y k) :
    rawProb (eraseCircuit Q) x y α β=ExpectedPR.rawProb Q x y α β := rfl

theorem alice_bridge (α:Transcript X Y k) :
    aliceAccept (eraseCircuit Q) α ↔ ExpectedPR.aliceSuccess Q α := Iff.rfl

theorem bob_bridge (β:Transcript X Y k) :
    bobAccept (eraseCircuit Q) β ↔ ExpectedPR.bobSuccess Q β := Iff.rfl

theorem flag_bridge (x:X)(y:Y)(α β:Transcript X Y k)
    (hp:0<rawProb (eraseCircuit Q) x y α β) :
    aliceAccept (eraseCircuit Q) α ↔ bobAccept (eraseCircuit Q) β := by
  have he:β=ExpectedPR.forward Q x y α := by
    by_contra h
    rw [raw_bridge,ExpectedPR.rawProb_formula,ite_eq_right h] at hp
    exact (lt_irrefl 0) hp
  subst β
  rw [alice_bridge,bob_bridge]
  exact ExpectedPR.success_agreement Q x y α

theorem success_mass_bridge (x:X)(y:Y)(a b:A) :
    successMass (eraseCircuit Q) x y a b=ExpectedPR.successMass Q x y a b := by
  classical
  unfold successMass ExpectedPR.successMass
  apply Finset.sum_congr rfl
  intro α hα
  apply Finset.sum_congr rfl
  intro β hβ
  by_cases h:ExpectedPR.aliceSuccess Q α ∧ ExpectedPR.aliceOut Q α=a ∧
      ExpectedPR.bobOut Q β=b
  · have h' : aliceAccept (eraseCircuit Q) α ∧
        aliceOut (eraseCircuit Q) α=a ∧ bobOut (eraseCircuit Q) β=b := h
    simp only [ite_eq_left h,ite_eq_left h',raw_bridge]
  · have h' : ¬(aliceAccept (eraseCircuit Q) α ∧
        aliceOut (eraseCircuit Q) α=a ∧ bobOut (eraseCircuit Q) β=b) := h
    simp only [ite_eq_right h,ite_eq_right h']

theorem stop_bridge (A:Type) [Fintype A] (k:ℕ) :
    stoppingProbability A k=ExpectedPR.pSuccess (A:=A) (k:=k) := rfl

theorem final_bridge (x:X)(y:Y)(a b:A) :
    finalLaw (eraseCircuit Q) x y a b=ExpectedPR.finalLaw Q x y a b := by
  unfold finalLaw ExpectedPR.finalLaw
  simp_rw [stop_bridge,success_mass_bridge]

theorem mean_bridge (X Y A:Type) [Fintype X] [Fintype Y] [Fintype A] (k:ℕ) :
    meanCalls X Y A k=ExpectedPR.meanCalls X Y A k := rfl

theorem perm_bridge (x:X)(y:Y)(a b:A) :
    permutationLaw (eraseCircuit Q) x y a b=ExpectedPR.permutationLaw Q x y a b := rfl

theorem finite_bridge (x:X)(y:Y)(a0 b0:A)(R:ℕ)(a b:A) :
    finiteLaw (eraseCircuit Q) x y a0 b0 R a b=
      ExpectedPR.finiteLaw Q x y a0 b0 R a b := by
  unfold finiteLaw ExpectedPR.finiteLaw
  simp_rw [stop_bridge,success_mass_bridge]
  rfl

theorem raw_norm_bridge (x:X)(y:Y) :
    ∑ α:Transcript X Y k,∑ β:Transcript X Y k,
      rawProb (eraseCircuit Q) x y α β=1 := by
  simp_rw [raw_bridge,ExpectedPR.rawAlice_uniform]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have hc : 0<(Fintype.card (Transcript X Y k):ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  field_simp [ne_of_gt hc]

theorem success_total_bridge (x:X)(y:Y) :
    ∑ a:A,∑ b:A,successMass (eraseCircuit Q) x y a b=
      stoppingProbability A k := by
  simp_rw [success_mass_bridge,stop_bridge]
  exact ExpectedPR.successProbability_formula Q x y

end CircuitBridge

theorem coarse_bridge {X Y U V:Type} [Fintype X] [Fintype Y] [Fintype U] [Fintype V]
    [DecidableEq X] [DecidableEq Y] [DecidableEq U] [DecidableEq V]
    (C:ExpectedPR.Counts X Y U V){k:ℕ}(Q:ExpectedPR.Data X Y (Fin C.d) k)
    (x:X)(y:Y)(a:U)(b:V) :
    coarseLaw (eraseCircuit Q) (ExpectedPR.leftRead C) (ExpectedPR.rightRead C)
      x y a b=ExpectedPR.coarseFinal C Q x y a b := by
  classical
  unfold coarseLaw ExpectedPR.coarseFinal
  simp_rw [final_bridge]

end NonlocalDichotomy

namespace NonlocalDichotomy
open Statement

/-- Fixed finite actual quantum experiment excludes every finite
preselected budget of the supplied finite NS resource family. -/
theorem fixed_finite_quantum_obstruction {L X Y U V:Type}
    [Finite L] [Finite X] [Finite Y] [Fintype U] [Fintype V]
    (S:L→Box X Y U V) :
    ∃ p:ℕ,p.Prime ∧ ∃ E:Projectors p,PhysicalObstruction S p E := by
  obtain ⟨p,hp,H⟩:=SimplexQuantum.no_finite_quantum_unit
    (fun r=>canonicalBox (S r))
  exact ⟨p,hp,@SimplexQuantum.PVM p,physical_bridge hp.pos S H⟩

/-- Explicit dimension-six, sixteen-setting quantum obstruction to
arbitrarily many but finitely preselected ordinary binary PR boxes. -/
theorem fixed_binary_PR_obstruction (S:Unit→Box Bool Bool Bool Bool)
    (hp:∀ x y a b,(S ()).prob x y a b=prLaw x y a b) :
    ∃ E:Projectors 3,PhysicalObstruction S 3 E := by
  have hl (r:Unit)(x a:Bool) : (canonicalBox (S r)).left x a=1/2 := by
    cases r
    have h := (S ()).left_mass x false a
    simp_rw [hp] at h
    cases x <;> cases a <;> norm_num [prLaw,Fintype.sum_bool] at h <;> exact h.symm
  have hr : FiniteQuantumNoUnit.marginalRing (fun r=>canonicalBox (S r))≤
      SimplexQuantum.Dyadic := by
    unfold FiniteQuantumNoUnit.marginalRing
    apply Algebra.adjoin_le
    rintro _ ⟨⟨r,x,a⟩,rfl⟩
    change (canonicalBox (S r)).left x a∈SimplexQuantum.Dyadic
    rw [hl r x a]
    exact SimplexQuantum.one_half_dyadic
  have hm : (1/(3:ℝ))∉FiniteQuantumNoUnit.marginalRing (fun r=>canonicalBox (S r)) :=
    fun h=>SimplexQuantum.one_third_not_dyadic (hr h)
  have H:=SimplexQuantum.obstruction_from_missing (fun r=>canonicalBox (S r))
    (by decide : 0<(3:ℕ)) hm
  exact ⟨@SimplexQuantum.PVM 3,physical_bridge (by decide) S H⟩

/-- Full arbitrary-real finite nonsignalling exact finite-expected
universality, with an actual crossed ordinary binary PR circuit in
each shared-randomness component and literal unconditional final law. -/
theorem exact_all_NS_finite_expected {X Y U V:Type}
    [Fintype X] [Fintype Y] [Fintype U] [Fintype V]
    [DecidableEq X] [DecidableEq Y] [DecidableEq U] [DecidableEq V]
    [Nonempty X] [Nonempty Y] (P:Box X Y U V) :
    ∃ N:ℕ,∃ w:Fin N→ℝ,∃ d k:Fin N→ℕ,
      ∃ Q:(j:Fin N)→Circuit X Y (Fin (d j)) (k j),
      ∃ ra:(j:Fin N)→X→Fin (d j)→U,
      ∃ rb:(j:Fin N)→Y→Fin (d j)→V,
        (∀ j,0≤w j) ∧ (∑ j,w j=1) ∧
        (∀ j,0<d j ∧ d j≤2^(k j) ∧ 2^(k j)<2*d j ∧
          ∀ a,(Q j).decode ((Q j).encode a)=a) ∧
        (∀ j x y α β,0<rawProb (Q j) x y α β→
          (aliceAccept (Q j) α ↔ bobAccept (Q j) β)) ∧
        (∀ j x y,∑ α:Transcript X Y (k j),∑ β:Transcript X Y (k j),
          rawProb (Q j) x y α β=1) ∧
        (∀ j x y,∑ a:Fin (d j),∑ b:Fin (d j),
          successMass (Q j) x y a b=stoppingProbability (Fin (d j)) (k j)) ∧
        (∀ j,(∑' r:ℕ,(1-stoppingProbability (Fin (d j)) (k j))^r*
          stoppingProbability (Fin (d j)) (k j))=1) ∧
        (∀ j,meanCalls X Y (Fin (d j)) (k j)≤
          4*(d j:ℝ)*((k j*(Fintype.card X+Fintype.card Y):ℕ):ℝ)) ∧
        (∀ x y a b,P.prob x y a b=
          ∑ j,w j*coarseLaw (Q j) (ra j) (rb j) x y a b) := by
  obtain ⟨N,w,C,k,Q,hw,hwn,hQ,hflag,hterm,hcost,hweighted,hRep⟩ :=
    ExpectedPR.exact_finite_expected_universality (canonicalBox P)
  refine ⟨N,w,fun j=>(C j).d,k,fun j=>eraseCircuit (Q j),
    fun j=>ExpectedPR.leftRead (C j),fun j=>ExpectedPR.rightRead (C j),
    hw,hwn,?_,?_,?_,?_,?_,?_,?_⟩
  · intro j
    exact ⟨(C j).positive,(hQ j).2.1,(hQ j).2.2,(Q j).left_inv⟩
  · intro j x y α β hp
    exact flag_bridge (Q j) x y α β hp
  · intro j x y
    exact raw_norm_bridge (Q j) x y
  · intro j x y
    exact success_total_bridge (Q j) x y
  · intro j
    simp_rw [stop_bridge]
    exact hterm j
  · intro j
    rw [mean_bridge]
    exact hcost j
  · intro x y a b
    simp_rw [coarse_bridge]
    exact hRep x y a b

/-- Uniform permutation targets, including the rational lift of
Forster--Wolf, with a polynomial-in-d expected bound and exact
finite truncation total-variation estimate. -/
theorem permutation_quantitative {X Y A:Type}
    [Fintype X] [Fintype Y] [Fintype A] [DecidableEq X] [DecidableEq Y]
    [DecidableEq A] [Nonempty X] [Nonempty Y] [Nonempty A]
    (π:X→Y→(A≃A)) :
    ∃ k:ℕ,∃ Q:Circuit X Y A k,Q.perm=π ∧
      (∀ a,Q.decode (Q.encode a)=a) ∧
      Fintype.card A≤2^k ∧ 2^k<2*Fintype.card A ∧
      (∀ x y α β,0<rawProb Q x y α β→
        (aliceAccept Q α ↔ bobAccept Q β)) ∧
      (∀ x y,∑ α:Transcript X Y k,∑ β:Transcript X Y k,rawProb Q x y α β=1) ∧
      (∀ x y,∑ a:A,∑ b:A,successMass Q x y a b=stoppingProbability A k) ∧
      (∀ x y a b,finalLaw Q x y a b=permutationLaw Q x y a b) ∧
      meanCalls X Y A k≤4*(Fintype.card A:ℝ)*
        ((k*(Fintype.card X+Fintype.card Y):ℕ):ℝ) ∧
      (∀ x y a0 b0 R,
        (1/2:ℝ)*(∑ a:A,∑ b:A,|finiteLaw Q x y a0 b0 R a b-
          permutationLaw Q x y a b|)≤
          Real.exp (-(stoppingProbability A k)*(R:ℝ))) := by
  obtain ⟨k,Q,hQ,h1,h2⟩:=ExpectedPR.data_of_perms π
  refine ⟨k,eraseCircuit Q,hQ,Q.left_inv,h1,h2,?_,?_,?_,?_,?_,?_⟩
  · intro x y α β hp
    exact flag_bridge Q x y α β hp
  · intro x y
    exact raw_norm_bridge Q x y
  · intro x y
    exact success_total_bridge Q x y
  · intro x y a b
    rw [final_bridge,perm_bridge]
    exact ExpectedPR.finalLaw_exact Q x y a b
  · rw [mean_bridge]
    exact ExpectedPR.meanCalls_poly Q h2
  · intro x y a0 b0 R
    simp_rw [finite_bridge,perm_bridge,stop_bridge]
    exact (ExpectedPR.truncation_total_variation Q x y a0 b0 R).trans
      (ExpectedPR.truncation_exp_bound Q R)
end NonlocalDichotomy
