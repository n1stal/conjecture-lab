module
public import PermutedSpectrum
public import BlochLaw

@[expose] public section
namespace C19
noncomputable section
open Matrix Finset Complex MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal ComplexOrder ComplexConjugate InnerProductSpace RealInnerProductSpace
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option maxHeartbeats 600000

theorem fullLocals_born_mass (h c:ℕ) (hc:c≤4) (q:ℝ) (hq:0 < q) :
    bornLaw (jointChoi (fullLocals h c q)) Set.univ=1 :=
  bornLaw_mass_of_diag _ (fullLocals_born_diag_mass h c hc q hq)

theorem fullLocals_born_eq (h:ℕ) (q:ℝ) (hq:1 < q)
    (hroot:q*(q^(4^h:ℕ))^5=1+q^(4^h:ℕ)+(q^(4^h:ℕ))^2) :
    bornLaw (jointChoi (fullLocals h 2 q))=bornLaw (jointChoi (fullLocals h 3 q)) := by
  have hq0:0 < q:=by linarith
  have : IsProbabilityMeasure (bornLaw (jointChoi (fullLocals h 2 q))) :=
    ⟨fullLocals_born_mass h 2 (by decide) q hq0⟩
  have : IsProbabilityMeasure (bornLaw (jointChoi (fullLocals h 3 q))) :=
    ⟨fullLocals_born_mass h 3 (by decide) q hq0⟩
  apply born_full_law_of_diag
  · exact jointChoi_psd _ (fun i=>(fullLocals_full h 2 q hq0 i).1)
  · exact jointChoi_psd _ (fun i=>(fullLocals_full h 3 q hq0 i).1)
  · exact fullLocals_born_diag_eq h q hq hroot

theorem local_choi_posDef (p:PIdx→ℝ) (hp:FullProb4 p) :
    (normalizedChoi (pauliChannel p)).PosDef := by
  rw [choi_pauli]
  have hd : (Matrix.diagonal (fun a=>(p a:ℂ))).PosDef :=
    Matrix.PosDef.diagonal (fun a=>Complex.zero_lt_real.mpr (hp.2 a))
  have hi : Function.Injective bellᴴ.mulVec := by
    intro v w h
    have he := congrArg (fun z=>bell *ᵥ z) h
    simpa [Matrix.mulVec_mulVec,bell_right] using he
  simpa only [Matrix.conjTranspose_conjTranspose] using
    hd.conjTranspose_mul_mul_same (B:=bellᴴ) hi

/-- The residual joint inverse problem from Yu–Kos arXiv:2610.31580v1,
§II.2 and §VII. For every number of local errors at least two, there are
two lists of full-rank CPTP qubit Pauli channels, differing at only one
site (site zero), whose literal tensor-product normalized Choi states
have differing purities but identical complete Born-weighted two by two
complex-matrix laws. Every local error is nonunitary because all four
Pauli probabilities are strictly positive. This is a statement about
the actual probability law on matrices, not only a one-dimensional
projection, moments, or an abstract spectral polynomial. -/
def JointPhysicalCollision (h:ℕ) : Prop :=
  ∃ p p' : Fin h→PIdx→ℝ,
    (∀ i,FullProb4 (p i) ∧ FullProb4 (p' i)) ∧
    (∀ i,IsCPTP (pauliChannel (p i)) ∧ IsCPTP (pauliChannel (p' i))) ∧
    (∀ i,ActualCP (pauliChannel (p i)) ∧ ActualCP (pauliChannel (p' i))) ∧
    (∀ i,(normalizedChoi (pauliChannel (p i))).PosDef ∧
      (normalizedChoi (pauliChannel (p' i))).PosDef) ∧
    (∀ i, i.val≠0→p i=p' i) ∧
    (jointChoi p).PosDef ∧ (jointChoi p').PosDef ∧
    (jointChoi p).trace=1 ∧ (jointChoi p').trace=1 ∧
    bornLaw (jointChoi p) Set.univ=1 ∧ bornLaw (jointChoi p') Set.univ=1 ∧
    (jointChoi p*jointChoi p).trace.re < (jointChoi p'*jointChoi p').trace.re ∧
    bornLaw (jointChoi p)=bornLaw (jointChoi p')

theorem joint_physical_collision_succ (n:ℕ) : JointPhysicalCollision (n+1) := by
  obtain ⟨q,hq,hroot⟩:=fullRoot_exists (4^n) (Nat.succ_le_of_lt (by positivity : 0 < (4:ℕ)^n))
  have hq0:0 < q:=by linarith
  let p:=fullLocals n 2 q
  let p':=fullLocals n 3 q
  have hp : ∀ i,FullProb4 (p i) := fullLocals_full n 2 q hq0
  have hp' : ∀ i,FullProb4 (p' i) := fullLocals_full n 3 q hq0
  refine ⟨p,p',fun i=>⟨hp i,hp' i⟩,
    fun i=>⟨pauli_CPTP _ (hp i).1,pauli_CPTP _ (hp' i).1⟩,
    fun i=>⟨pauli_actual_CP _ (hp i).1,pauli_actual_CP _ (hp' i).1⟩,
    fun i=>⟨local_choi_posDef _ (hp i),local_choi_posDef _ (hp' i)⟩,
    ?_,jointChoi_posDef _ hp,jointChoi_posDef _ hp',
    jointChoi_trace _ (fun i=>(hp i).1),jointChoi_trace _ (fun i=>(hp' i).1),
    fullLocals_born_mass n 2 (by decide) q hq0,fullLocals_born_mass n 3 (by decide) q hq0,
    fullLocals_purity_strict n q hq hroot,fullLocals_born_eq n q hq hroot⟩
  intro i hi
  have hi' : i≠0 := by
    intro he
    apply hi
    simp [he]
  obtain ⟨j,rfl⟩:=Fin.exists_succ_eq_of_ne_zero hi'
  exact fullLocals_common n 2 3 q j

theorem joint_physical_collision_all_h (h:ℕ) (hh:2 ≤ h) : JointPhysicalCollision h := by
  obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega: h≠0)
  exact joint_physical_collision_succ n

#print axioms fullLocals_born_eq
#print axioms joint_physical_collision_all_h
end
end C19
