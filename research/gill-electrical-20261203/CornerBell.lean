module
public import CornerPhysics
public import CornerScalar
public import Mathlib.Tactic.Linarith

@[expose] public section
namespace GillBell
open scoped BigOperators
noncomputable section
variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

def classicalScore (r : A → ℝ) (s : B → ℝ) (C : A → B → ℝ)
    (a : A → ℝ) (b : B → ℝ) : ℝ :=
  (∑ i, r i * a i) + (∑ j, s j * b j) + ∑ i, ∑ j, C i j * a i * b j

def quantumScore (r : A → ℝ) (s : B → ℝ) (C : A → B → ℝ)
    (ε : ℝ) (u : A → ℝ) (v : B → ℝ) : ℝ :=
  (∑ i, r i * (stateZ ε * cosParam (u i))) +
  (∑ j, s j * (stateZ ε * cosParam (v j))) +
  ∑ i, ∑ j, C i j * (cosParam (u i) * cosParam (v j) +
    stateX ε * sinParam (u i) * sinParam (v j))

def singleParam {T : Type} [DecidableEq T] (i : T) (v : ℝ) (j : T) : ℝ :=
  if j=i then v else 0

@[simp] theorem cosParam_zero : cosParam 0 = 1 := by norm_num [cosParam]
@[simp] theorem sinParam_zero : sinParam 0 = 0 := by norm_num [sinParam]
@[simp] theorem cosParam_neg (r : ℝ) : cosParam (-r) = cosParam r := by simp [cosParam]
@[simp] theorem sinParam_neg (r : ℝ) : sinParam (-r) = -sinParam r := by simp [sinParam, mul_neg, neg_div]

theorem cross_sum_single (C : A → B → ℝ) (ε : ℝ) (x : A) (y : B) (u v : ℝ) :
    (∑ i, ∑ j, C i j * (cosParam (singleParam x u i) * cosParam (singleParam y v j) +
      stateX ε * sinParam (singleParam x u i) * sinParam (singleParam y v j))) =
    (∑ i, ∑ j, C i j) - (1-cosParam u)*(∑ j, C x j) -
      (1-cosParam v)*(∑ i, C i y) +
      C x y*((1-cosParam u)*(1-cosParam v)+stateX ε*sinParam u*sinParam v) := by
  have hid (i : A) (j : B) : C i j *
      (cosParam (singleParam x u i) * cosParam (singleParam y v j) +
      stateX ε * sinParam (singleParam x u i) * sinParam (singleParam y v j)) =
      C i j - (if i=x then (1-cosParam u)*C i j else 0) -
        (if j=y then (1-cosParam v)*C i j else 0) +
        (if i=x then if j=y then C i j*((1-cosParam u)*(1-cosParam v)+stateX ε*sinParam u*sinParam v) else 0 else 0) := by
    by_cases hi : i=x <;> by_cases hj : j=y <;> simp [singleParam,hi,hj] <;> ring
  simp_rw [hid,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  rw [show (∑ i, ∑ j, if i=x then (1-cosParam u)*C i j else 0) =
      (1-cosParam u)*(∑ j, C x j) by
        rw [Finset.sum_comm]; simp [Finset.mul_sum]]
  rw [show (∑ i, ∑ j, if j=y then (1-cosParam v)*C i j else 0) =
      (1-cosParam v)*(∑ i, C i y) by simp [Finset.mul_sum]]
  simp only [Finset.sum_ite_irrel, Finset.sum_ite_eq',Finset.mem_univ,ite_true,Finset.sum_const_zero]

private theorem marginal_single {T : Type} [Fintype T] [DecidableEq T]
    (r : T → ℝ) (ε : ℝ) (x : T) (u : ℝ) :
    (∑ i, r i*(stateZ ε*cosParam (singleParam x u i))) =
      stateZ ε*(∑ i,r i) - (1-cosParam u)*(stateZ ε*r x) := by
  have hid (i:T) : r i*(stateZ ε*cosParam (singleParam x u i)) =
      stateZ ε*r i-(if i=x then (1-cosParam u)*(stateZ ε*r i) else 0) := by
    by_cases hi:i=x <;> simp [singleParam,hi] <;> ring
  simp_rw [hid,Finset.sum_sub_distrib]
  rw [←Finset.mul_sum]; simp

theorem quantum_single_gain (r : A → ℝ) (s : B → ℝ) (C : A → B → ℝ)
    (ε : ℝ) (x : A) (y : B) (u v : ℝ) :
    quantumScore r s C ε (singleParam x u) (singleParam y v) -
      quantumScore r s C ε (fun _=>0) (fun _=>0) =
    -(1-cosParam u)*(stateZ ε*r x+∑ j,C x j) -
      (1-cosParam v)*(stateZ ε*s y+∑ i,C i y) +
      C x y*((1-cosParam u)*(1-cosParam v)+stateX ε*sinParam u*sinParam v) := by
  unfold quantumScore
  rw [marginal_single r ε x u,marginal_single s ε y v,cross_sum_single C ε x y u v]
  simp only [cosParam_zero,sinParam_zero,mul_one,mul_zero,add_zero]
  simp_rw [show ∀ (a:ℝ), a*stateZ ε = stateZ ε*a from fun a=>mul_comm _ _]
  rw [←Finset.mul_sum,←Finset.mul_sum]
  ring

omit [DecidableEq A] [DecidableEq B] in theorem reference_score (r : A → ℝ) (s : B → ℝ) (C : A → B → ℝ) (K ε : ℝ)
    (hplus : classicalScore r s C (fun _=>1) (fun _=>1)=K)
    (hminus : classicalScore r s C (fun _=>-1) (fun _=>-1)=K) :
    quantumScore r s C ε (fun _=>0) (fun _=>0)=K := by
  simp [classicalScore,Finset.sum_neg_distrib] at hplus hminus
  have hm : (∑ i,r i)+(∑ j,s j)=0 := by linarith
  have hc : (∑ i,∑ j,C i j)=K := by linarith
  simp [quantumScore,mul_comm _ (stateZ ε),←Finset.mul_sum,hc]
  linarith [congrArg (fun x:ℝ => stateZ ε*x) hm]

private theorem cos_loss (t:ℝ) : 1-cosParam t=2*t^2/(1+t^2) := by
  unfold cosParam; field_simp [show 1+t^2 ≠ 0 from by positivity]; ring

/-- Actual two-qubit strict Bell gain if the two opposite deterministic
strategies saturate, and each of two interacting selected settings ties at the
first strategy and is locally optimal at the second. -/
theorem corner_violation (r : A → ℝ) (s : B → ℝ) (C : A → B → ℝ) (K : ℝ)
    (x : A) (y : B)
    (hplus : classicalScore r s C (fun _=>1) (fun _=>1)=K)
    (hminus : classicalScore r s C (fun _=>-1) (fun _=>-1)=K)
    (htA : r x+∑ j,C x j=0) (htB : s y+∑ i,C i y=0)
    (hr : r x≤0) (hs : s y≤0) (hC : C x y≠0) :
    ∃ ε : ℝ, 0<ε ∧ ∃ u : A → ℝ, ∃ v : B → ℝ, K<quantumScore r s C ε u v := by
  obtain ⟨ε,hε,hle,hgain⟩ := cornerGain_pos (-2*r x) (-2*s y) (C x y) (by linarith) (by linarith) hC
  let v₀ : ℝ := if 0<C x y then ε else -ε
  refine ⟨ε,hε,singleParam x ε,singleParam y v₀,?_⟩
  have hvCos : cosParam v₀=cosParam ε := by by_cases h:0<C x y <;> simp [v₀,h]
  have hvSin : C x y*(sinParam ε*sinParam v₀)=|C x y| *(sinParam ε)^2 := by
    by_cases h:0<C x y
    · simp [v₀,h,abs_of_pos h,pow_two]
    · have hn : C x y<0 := lt_of_le_of_ne (le_of_not_gt h) hC
      rw [show v₀ = -ε by simp [v₀,h], sinParam_neg, abs_of_neg hn]; ring
  have hgradA : stateZ ε*r x+(∑ j,C x j)=ε^2*(-2*r x)/(1+ε^2) := by
    have h := htA
    unfold stateZ; field_simp [show 1+ε^2≠0 from by positivity]
    nlinarith
  have hgradB : stateZ ε*s y+(∑ i,C i y)=ε^2*(-2*s y)/(1+ε^2) := by
    have h := htB
    unfold stateZ; field_simp [show 1+ε^2≠0 from by positivity]
    nlinarith
  have hg := quantum_single_gain r s C ε x y ε v₀
  rw [reference_score r s C K ε hplus hminus,hvCos,hgradA,hgradB] at hg
  have hmixed : C x y*((1-cosParam ε)*(1-cosParam ε)+stateX ε*sinParam ε*sinParam v₀) =
      C x y*(1-cosParam ε)^2 + stateX ε*(|C x y| *(sinParam ε)^2) := by
    calc
      _ = C x y*(1-cosParam ε)^2 + stateX ε*(C x y*(sinParam ε*sinParam v₀)) := by ring
      _ = _ := by rw [hvSin]
  rw [hmixed,cos_loss] at hg
  unfold stateX sinParam at hg
  have heq : quantumScore r s C ε (singleParam x ε) (singleParam y v₀)-K =
      cornerGain (-2*r x) (-2*s y) (C x y) ε := by
    rw [hg]; unfold cornerGain; ring
  linarith

/-- Physical Bell score written directly in terms of the real two-qubit
Born probabilities. Reference parameter 0 is a permissible auxiliary
measurement for evaluating a marginal, which is independent of that choice
by `prob_A` and `prob_B`. -/
def bornScore (r : A → ℝ) (s : B → ℝ) (C : A → B → ℝ)
    (ε : ℝ) (u : A → ℝ) (v : B → ℝ) : ℝ :=
  (∑ i, r i * (∑ a : Bit, ∑ b : Bit, bitSign a * prob ε (u i) 0 a b)) +
  (∑ j, s j * (∑ a : Bit, ∑ b : Bit, bitSign b * prob ε 0 (v j) a b)) +
  ∑ i, ∑ j, C i j * (∑ a : Bit, ∑ b : Bit, bitSign a * bitSign b * prob ε (u i) (v j) a b)

omit [DecidableEq A] [DecidableEq B] in theorem bornScore_eq (r : A → ℝ) (s : B → ℝ) (C : A → B → ℝ)
    (ε : ℝ) (u : A → ℝ) (v : B → ℝ) : bornScore r s C ε u v = quantumScore r s C ε u v := by
  simp only [bornScore,quantumScore,prob_A,prob_B,prob_AB]

theorem corner_violation_born (r : A → ℝ) (s : B → ℝ) (C : A → B → ℝ) (K : ℝ)
    (x : A) (y : B)
    (hplus : classicalScore r s C (fun _=>1) (fun _=>1)=K)
    (hminus : classicalScore r s C (fun _=>-1) (fun _=>-1)=K)
    (htA : r x+∑ j,C x j=0) (htB : s y+∑ i,C i y=0)
    (hr : r x≤0) (hs : s y≤0) (hC : C x y≠0) :
    ∃ ε : ℝ, 0<ε ∧ ∃ u : A → ℝ, ∃ v : B → ℝ, K<bornScore r s C ε u v := by
  obtain ⟨ε,hε,u,v,hv⟩ := corner_violation r s C K x y hplus hminus htA htB hr hs hC
  exact ⟨ε,hε,u,v,(bornScore_eq r s C ε u v).symm ▸ hv⟩

#print axioms corner_violation_born
#print axioms corner_violation
end
end GillBell
