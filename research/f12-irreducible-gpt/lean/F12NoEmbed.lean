module
public import F12Effects
@[expose] public section
noncomputable section
open scoped BigOperators Matrix ComplexOrder MatrixOrder
open Matrix
namespace HybridGPT

set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option maxHeartbeats 3000000

def axisE (i:LI) : L := Pi.single i 1

theorem axisE_eval (i:LI) (x:L) : dotL (axisE i) x=x i := by
  exact dotL_single i x

theorem abs_one_of_sq {x:ℝ} (h:x^2≤1) : |x|≤1 := by
  apply (sq_le_sq₀ (abs_nonneg _) (by norm_num:0≤(1:ℝ))).mp
  simpa [sq_abs] using h

theorem qGen_abs {a:Vec P} (ha:a∈qGen) (i:P) : |a i|≤1 := by
  have h := norm_qspatial ha
  fin_cases i
  · simp [qGen_norm ha]
  · change |a 1|≤1
    apply abs_one_of_sq
    nlinarith [sq_nonneg (a 1),sq_nonneg (a 2),sq_nonneg (a 3)]
  · change |a 2|≤1
    apply abs_one_of_sq
    nlinarith [sq_nonneg (a 1),sq_nonneg (a 2),sq_nonneg (a 3)]
  · change |a 3|≤1
    apply abs_one_of_sq
    nlinarith [sq_nonneg (a 1),sq_nonneg (a 2),sq_nonneg (a 3)]
theorem gGen_abs {b:Vec D} (hb:b∈gGen) (i:D) : |b i|≤1 := by
  obtain ⟨h1,h2⟩:=norm_gspatial hb
  fin_cases i
  · simp [gGen_norm hb]
  · change |b 1|≤1
    apply abs_one_of_sq
    nlinarith [sq_nonneg (b 1),sq_nonneg (b 2),sq_nonneg (b 3),sq_nonneg (b 4)]
  · change |b 2|≤1
    apply abs_one_of_sq
    nlinarith [sq_nonneg (b 1),sq_nonneg (b 2),sq_nonneg (b 3),sq_nonneg (b 4)]
  · change |b 3|≤1
    apply abs_one_of_sq
    nlinarith [sq_nonneg (b 1),sq_nonneg (b 2),sq_nonneg (b 3),sq_nonneg (b 4)]
  · change |b 4|≤1
    apply abs_one_of_sq
    nlinarith [sq_nonneg (b 1),sq_nonneg (b 2),sq_nonneg (b 3),sq_nonneg (b 4)]

theorem local_abs {x:L} (hx:x∈omegaL) (i:LI) : |x i|≤1 := by
  rw [abs_le]
  exact hull_linear_bounds lGen (singleL i) (-1) 1 (by
    rintro _ ⟨a,ha,b,hb,rfl⟩
    rw [←abs_le]
    change |a i.1*b i.2|≤1
    rw [abs_mul]
    calc
      _≤1*1:=mul_le_mul (qGen_abs ha _) (gGen_abs hb _) (abs_nonneg _) (by norm_num)
      _=1:=by norm_num) x hx

def readAxis (i:LI) : L := (1/2:ℝ) • (unitE+axisE i)

theorem readAxis_eval (i:LI) (x:L) (hx:x∈omegaL) :
    dotL (readAxis i) x=(1+x i)/2 := by
  rw [readAxis,dotL_smul,dotL_add,unitE_eval,local_norm hx,axisE_eval]
  ring
theorem readAxis_effect (i:LI) : Effect (readAxis i) := by
  intro x hx
  rw [readAxis_eval i x hx]
  have h:=abs_le.mp (local_abs hx i)
  constructor <;> linarith [h.1,h.2]

theorem prod_axis (i j:LI) (x:AB) : prodEval (axisE i) (axisE j) x=x (i,j) := by
  unfold prodEval axisE
  rw [tensor_single,dotL_single]

theorem axis_decompose (i:LI) : axisE i = (2:ℝ) • readAxis i - unitE := by
  ext j
  simp [readAxis]

/-- Operational local tomography: no two distinct full joint vectors give all the
same probabilities on all allowed local product effects. -/
theorem local_tomography (x y:AB)
    (h:∀e f:L,Effect e→Effect f→prodEval e f x=prodEval e f y) : x=y := by
  ext ⟨i,j⟩
  rw [←prod_axis i j x,←prod_axis i j y,axis_decompose i,axis_decompose j]
  simp only [prodEval_sub_left,prodEval_sub_right,prodEval_smul_left,prodEval_smul_right]
  rw [h (readAxis i) (readAxis j) (readAxis_effect i) (readAxis_effect j),
    h (readAxis i) unitE (readAxis_effect i) unitE_effect,
    h unitE (readAxis j) unitE_effect (readAxis_effect j),
    h unitE unitE unitE_effect unitE_effect]

def signC (s:Bool) : ℂ := if s then 1 else -1

theorem sign_circle (s:Bool) : Circle (signC s) := by cases s <;> simp [signC,Circle]

def squareState (s t:Bool) : L :=
  tensor (qcoord ketZp) (gval (signC s) (signC t))

theorem square_gen (s t:Bool) : squareState s t∈lGen :=
  ⟨_,⟨ketZp,ketZp_unit,rfl⟩,_,⟨_,_,sign_circle s,sign_circle t,rfl⟩,rfl⟩

theorem square_local (s t:Bool) : squareState s t∈omegaL :=
  subset_convexHull ℝ _ (square_gen s t)

def bitE1 : L := readAxis (0,1)
def bitE2 : L := readAxis (0,3)

theorem bitE1_effect : Effect bitE1 := readAxis_effect _
theorem bitE2_effect : Effect bitE2 := readAxis_effect _

theorem bitE1_reads (s t:Bool) : dotL bitE1 (squareState s t)=if s then 1 else 0 := by
  unfold bitE1
  rw [readAxis_eval _ _ (square_local s t)]
  cases s <;> cases t <;> norm_num [squareState,tensor,qZp,gval,signC]

theorem bitE2_reads (s t:Bool) : dotL bitE2 (squareState s t)=if t then 1 else 0 := by
  unfold bitE2
  rw [readAxis_eval _ _ (square_local s t)]
  cases s <;> cases t <;> norm_num [squareState,tensor,qZp,gval,signC]

theorem square_relation :
    squareState true true+squareState false false =
      squareState true false+squareState false true := by
  ext ⟨p,i⟩
  fin_cases i <;> simp [squareState,tensor,gval,signC] <;> ring

section QuantumObstruction
variable {n:Type*} [Fintype n] [DecidableEq n]

/-- The necessary local fragment of any complex quantum state/effect embedding.
We require only affine midpoints, making this obstruction even stronger than a
linear embedding of the GPT order-unit space. -/
structure QuantumEmbedding (n:Type*) [Fintype n] [DecidableEq n] where
  state : L→Op n
  effect : L→Op n
  state_pos : ∀x∈omegaL,(state x).PosSemidef
  state_trace : ∀x∈omegaL,Matrix.trace (state x)=1
  midpoint : ∀x y:L,x∈omegaL→y∈omegaL→
    state ((1/2:ℝ) • x+(1/2:ℝ) • y) =
      (1/2:ℝ) • state x+(1/2:ℝ) • state y
  effect_pos : ∀e:L,Effect e→(effect e).PosSemidef
  effect_compl_pos : ∀e:L,Effect e→(1-effect e).PosSemidef
  probability : ∀e x:L,Effect e→x∈omegaL→
    (Matrix.trace (effect e*state x)).re=dotL e x

/-- Perfect distinguishability by a binary quantum effect implies orthogonal
support, for arbitrary positive density matrices, not merely pure images. -/
theorem deterministic_orth {R S E:Op n} (hR:R.PosSemidef) (hS:S.PosSemidef)
    (hE:E.PosSemidef) (hEc:(1-E).PosSemidef)
    (hRt:Matrix.trace R=1) (h1:Matrix.trace (E*R)=1)
    (h0:Matrix.trace (E*S)=0) : R*S=0 := by
  have hcompl : Matrix.trace ((1-E)*R)=0 := by
    rw [sub_mul,Matrix.one_mul,Matrix.trace_sub,hRt,h1,sub_self]
  have hER:E*R=R := by
    have hh:=positive_overlap_zero hEc hR hcompl
    rwa [sub_mul,Matrix.one_mul,sub_eq_zero,eq_comm] at hh
  have hES:E*S=0:=positive_overlap_zero hE hS h0
  have hRE:R*E=R := by
    have hh:=congrArg Matrix.conjTranspose hER
    simpa [Matrix.conjTranspose_mul,hR.isHermitian.eq,hE.isHermitian.eq] using hh
  calc
    R*S=(R*E)*S:=by rw [hRE]
    _=0:=by rw [Matrix.mul_assoc,hES,Matrix.mul_zero]

theorem QuantumEmbedding.trace_prob (M:QuantumEmbedding n) {e x:L}
    (he:Effect e) (hx:x∈omegaL) :
    Matrix.trace (M.effect e*M.state x)=(dotL e x:ℂ) := by
  rw [←trace_herm_mul_real (M.effect_pos e he).isHermitian (M.state_pos x hx).isHermitian,
    M.probability e x he hx]

/-- The four-state affine square obstruction (Wang, 2026, Thm 2.3).
Credit is explicit: our novelty lies in its irreducible connected GPT host. -/
theorem no_quantum_embedding : ¬Nonempty (QuantumEmbedding n) := by
  rintro ⟨M⟩
  let R:=M.state (squareState true true)
  let S:=M.state (squareState true false)
  let T:=M.state (squareState false true)
  let U:=M.state (squareState false false)
  have hr:=M.state_pos _ (square_local true true)
  have hrt:=M.state_trace _ (square_local true true)
  have pairE1 (s:Bool) :
      R*M.state (squareState false s)=0 := by
    apply deterministic_orth hr (M.state_pos _ (square_local false s))
      (M.effect_pos _ bitE1_effect) (M.effect_compl_pos _ bitE1_effect) hrt
    · rw [M.trace_prob bitE1_effect (square_local true true),bitE1_reads]; norm_num
    · rw [M.trace_prob bitE1_effect (square_local false s),bitE1_reads]; norm_num
  have hRS : R*S=0 := by
    apply deterministic_orth hr (M.state_pos _ (square_local true false))
      (M.effect_pos _ bitE2_effect) (M.effect_compl_pos _ bitE2_effect) hrt
    · rw [M.trace_prob bitE2_effect (square_local true true),bitE2_reads]; norm_num
    · rw [M.trace_prob bitE2_effect (square_local true false),bitE2_reads]; norm_num
  have hRT : R*T=0:=pairE1 true
  have hRU : R*U=0:=pairE1 false
  have hmid : (1/2:ℝ) • squareState true true + (1/2:ℝ) • squareState false false =
      (1/2:ℝ) • squareState true false + (1/2:ℝ) • squareState false true := by
    simpa [smul_add] using congrArg (fun x:L=>(1/2:ℝ) • x) square_relation
  have h := congrArg M.state hmid
  rw [M.midpoint _ _ (square_local true true) (square_local false false),
    M.midpoint _ _ (square_local true false) (square_local false true)] at h
  change (1/2:ℝ) • R+(1/2:ℝ) • U = (1/2:ℝ) • S+(1/2:ℝ) • T at h
  have hrel : R+U=S+T := by
    have h' := congrArg (fun X:Op n=>(2:ℝ) • X) h
    convert h' using 1 <;> rw [smul_add,smul_smul,smul_smul] <;> norm_num
  have hR2 : R*R=0:=by
    have hh:=congrArg (fun X:Op n=>R*X) hrel
    simpa [mul_add,hRS,hRT,hRU] using hh
  have hzero : R=0 := by
    apply Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
    rw [hr.isHermitian.eq,hR2,Matrix.trace_zero]
  change Matrix.trace R=1 at hrt
  rw [hzero,Matrix.trace_zero] at hrt
  norm_num at hrt

end QuantumObstruction

#print axioms local_tomography
#print axioms no_quantum_embedding
end HybridGPT
