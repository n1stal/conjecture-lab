module
public import GisinProof.PRSolution
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
@[expose] public section
noncomputable section

open scoped BigOperators
namespace BinaryOnePR
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
open AllPartialPR
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 7000000
set_option maxRecDepth 4096

def constWire (a:Bool) : Wire := if a then 1 else 0

theorem count_const (a b x y:Bool) :
    count (constWire a) (constWire b) x y = if a=x∧b=y then 2 else 0 := by
  cases a <;> cases b <;> cases x <;> cases y <;> decide

theorem flip_const (a:Bool) : flip (constWire a)=constWire (!a) := by cases a <;> decide

theorem bad_const_lower (b:Bool) : badCount (constWire false) (constWire b)=0 := by
  cases b <;> decide

theorem bad_const_upper (a:Bool) : badCount (constWire a) (constWire true)=0 := by
  cases a <;> decide

theorem neq_const_same (a:Bool) : neqCount (constWire a) (constWire a)=0 := by
  cases a <;> decide

def detA (N C:ℕ)(x:AInput N C) : Bool := decide (N<2*x.1.val)
def detB (N C:ℕ)(y:BInput N C) : Bool :=
  match y with
  | none=>true
  | some y=>decide (N<2*y.1.val+1)

def detWA (N C:ℕ)(x:AInput N C) : Wire := constWire (detA N C x)
def detWB (N C:ℕ)(y:BInput N C) : Wire := constWire (detB N C y)

def detTable (N C:ℕ)(x:AInput N C)(y:BInput N C)(o p:Bool) : ℝ :=
  if detA N C x=o ∧ detB N C y=p then 1 else 0

theorem const_table_count (N C:ℕ)(x:AInput N C)(y:BInput N C)(o p:Bool) :
    (count (detWA N C x) (detWB N C y) o p:ℝ)/2 = detTable N C x y o p := by
  unfold detWA detWB detTable
  rw [count_const]
  split <;> norm_num

theorem base_det {N C r j:ℕ}(hr:r≤2*N)(hj:j<C) :
    baseWire (detWA N C) (detWB N C) r j = constWire (decide (N<r)) := by
  by_cases ha:r%2=0
  · rw [base_even _ _ hr ha hj]
    simp [detWA,detA,aRep,show 2*(r/2)=r by omega]
  · have hb:r%2=1:=by omega
    rw [base_odd _ _ hr hb hj]
    simp [detWB,detB,bRep,show 2*(r/2)+1=r by omega]

def detLift {N C:ℕ}(hC:0<C) : GridWire (2*N) C :=
  liftGrid hC (detWA N C) (detWB N C)

def detVert (N C r j:ℕ) : Bool :=
  if j=C then !(decide (N<2*N-r)) else decide (N<r)

theorem det_lift_value {N C r j:ℕ}(hC:0<C)(hr:r≤2*N)(hj:j≤C) :
    (detLift (N:=N) hC).v r j=constWire (detVert N C r j) := by
  by_cases he:j=C
  · simp only [detLift,liftGrid,detVert,he,ite_true]
    rw [base_det (by omega) (by omega),flip_const]
  · simp only [detLift,liftGrid,detVert,he,ite_false]
    rw [base_det hr (by omega)]

theorem det_vert_below {N C r j:ℕ}(h:r<N) : detVert N C r j=false := by
  unfold detVert
  by_cases he:j=C
  · simp [he,show N<2*N-r by omega]
  · simp [he,show ¬N<r by omega]

theorem det_vert_above {N C r j:ℕ}(h:N<r) : detVert N C r j=true := by
  unfold detVert
  by_cases he:j=C
  · simp [he,show ¬N<2*N-r by omega]
  · simp [he,h]

theorem det_up_zero {N C r j k:ℕ}(hC:0<C)(hr:r<2*N)(hj:j≤C)(hk:k≤C) :
    badCount ((detLift (N:=N) hC).v r j) ((detLift (N:=N) hC).v (r+1) k)=0 := by
  rw [det_lift_value hC (by omega) hj,det_lift_value hC (by omega) hk]
  by_cases hb:r<N
  · rw [det_vert_below hb]
    exact bad_const_lower _
  · rw [det_vert_above (show N<r+1 by omega)]
    exact bad_const_upper _

theorem det_lift_pole {N C:ℕ}(hC:0<C) :
    (detLift (N:=N) hC).pole=constWire true := rfl

theorem det_lift_zero {N C:ℕ}(hN:0<N)(hC:0<C) : badTotal (detLift (N:=N) hC)=0 := by
  unfold badTotal
  have hrows : (∑ r∈Finset.range (2*N),rowBad (detLift (N:=N) hC) r)=0 := by
    apply Finset.sum_eq_zero
    intro r hr
    have hr' := Finset.mem_range.mp hr
    unfold rowBad
    have h1 : (∑ j∈Finset.range (C+1),
        badCount ((detLift (N:=N) hC).v r j) ((detLift (N:=N) hC).v (r+1) j))=0 := by
      apply Finset.sum_eq_zero
      intro j hj
      have hj' := Finset.mem_range.mp hj
      exact det_up_zero hC hr' (by omega) (by omega)
    have h2 : (∑ j∈Finset.range C,
        (badCount ((detLift (N:=N) hC).v r j) ((detLift (N:=N) hC).v (r+1) (j+1))+
         badCount ((detLift (N:=N) hC).v r (j+1)) ((detLift (N:=N) hC).v (r+1) j)))=0 := by
      apply Finset.sum_eq_zero
      intro j hj
      have hj' := Finset.mem_range.mp hj
      rw [det_up_zero hC hr' (by omega) (by omega),det_up_zero hC hr' (by omega) (by omega)]
      simp
    rw [h1,h2]
    simp
  have hends : (∑ j∈Finset.range (C+1),endBad (detLift (N:=N) hC) j)=0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have hj' := Finset.mem_range.mp hj
    unfold endBad
    rw [det_lift_pole,flip_const,det_lift_value hC (by omega) (by omega),
      det_lift_value hC le_rfl (by omega),det_vert_below hN,det_vert_above (show N<2*N by omega)]
    decide
  rw [hrows,hends]

/-- The original qubit table mixed with the deterministic pole-compatible
table. This is the actual behavior of the unequal two-amplitude block
inside a higher-rank pure state. No conditional/postselected table. -/
def mixTarget (lam q:ℝ)(N m:ℕ)(x:AInput N (2*m))(y:BInput N (2*m))(o p:Bool) : ℝ :=
  lam*target q N m x y o p+(1-lam)*detTable N (2*m) x y o p

/-- The strict Hardy-grid witness survives ANY positive dilution by the
zero-score deterministic sector, using linear averaging with signed
coefficients only as an algebraic identity, not a physical model. -/
theorem unequal_mix_no_one_PR (q lam:ℝ)(hq:0<q)(hq1:q<1)(hlam:0<lam) :
    ∃ N m:ℕ,0<N∧0<m∧¬OnePR (mixTarget lam q N m) := by
  obtain ⟨N,m,hN,hm,hlt⟩ := choose_small_score hq hq1
  refine ⟨N,m,hN,hm,?_⟩
  intro hone
  obtain ⟨K,w,a,b,hw,hs,hP⟩ := onePR_canonical hone
  let C := 2*m
  have hC : 0<C := by dsimp [C]; omega
  let W : Fin (K+1)→ℝ := Fin.cases (-(1-lam)/lam) (fun i=>w i/lam)
  let A : Fin (K+1)→AInput N C→Wire := Fin.cases (detWA N C) a
  let B : Fin (K+1)→BInput N C→Wire := Fin.cases (detWB N C) b
  have hp : ∀ x y o p, bornFormula q (aDir q N m x) (bDir q N m y) o p =
      avgCount W (fun z=>A z x) (fun z=>B z y) o p := by
    intro x y o p
    unfold avgCount
    rw [Fin.sum_univ_succ]
    simp only [W,A,B,Fin.cases_zero,Fin.cases_succ]
    rw [const_table_count]
    have htail : (∑ i,w i/lam*((count (a i x) (b i y) o p:ℝ)/2)) =
        (∑ i,w i*((count (a i x) (b i y) o p:ℝ)/2))/lam := by
      calc
        _ = ∑ i,(w i*((count (a i x) (b i y) o p:ℝ)/2))*lam⁻¹ := by
          apply Finset.sum_congr rfl
          intro i hi
          ring
        _ = _ := by rw [←Finset.sum_mul,div_eq_mul_inv]
    rw [htail,←hP x y o p, mixTarget,target,born_formula]
    field_simp [ne_of_gt hlam] <;> ring
  have hPole := expected_pole hm W A B hp
  have hScore := expected_score hq hm W A B hp
  rw [Fin.sum_univ_succ] at hPole hScore
  simp only [W,A,B,Fin.cases_zero,Fin.cases_succ] at hPole hScore
  have hd : (2-(plusCount (detWB N C none):ℝ))/2=0 := by
    norm_num [detWB,detB,constWire,plusCount]
  rw [hd,mul_zero,zero_add] at hPole
  have hdz : badTotal (liftGrid (show 0<2*m by omega) (detWA N (2*m)) (detWB N (2*m)))=0 :=
    det_lift_zero hN (show 0<2*m by omega)
  rw [hdz,Nat.cast_zero,mul_zero,zero_add] at hScore
  have hb := weighted_bound
    (fun z=>liftGrid (show 0<2*m by omega) (a z) (b z))
      (fun z=>w z/lam) (fun z=>div_nonneg (hw z) hlam.le) (by omega)
  change (∑ z,w z/lam*((2-(plusCount (b z none):ℝ))/2))≤
    ∑ z,w z/lam*(badTotal (liftGrid (show 0<2*m by omega) (a z) (b z)):ℝ) at hb
  rw [hPole,hScore] at hb
  exact (not_lt_of_ge hb) hlt

#print axioms unequal_mix_no_one_PR
end BinaryOnePR
