module
public import ResourceTree
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Card
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
@[expose] public section
noncomputable section

open scoped BigOperators
open FiniteQuantumNoUnit
namespace OptimalModPR
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section ExactMarginal
variable {d:ℕ} [NeZero d]

/-- Literal perfect modular box support a+xy=b mod d. -/
def PerfectMod (P:NSBehavior Bool Bool (ZMod d) (ZMod d)) : Prop :=
  ∀ x y a b,b≠a+(if x && y then 1 else 0)→P.prob x y a b=0

theorem support_marginals (P:NSBehavior Bool Bool (ZMod d) (ZMod d))
    (h:PerfectMod P)(x y:Bool)(a:ZMod d) :
    P.left x a=P.right y (a+(if x && y then 1 else 0)) := by
  let s:ZMod d:=if x&&y then 1 else 0
  have hL : (∑ b:ZMod d,P.prob x y a b)=P.prob x y a (a+s) := by
    rw [Finset.sum_eq_single (a+s)]
    · intro b hb hne
      exact h x y a b hne
    · simp
  have hR : (∑ b:ZMod d,P.prob x y b (a+s))=P.prob x y a (a+s) := by
    rw [Finset.sum_eq_single a]
    · intro b hb hne
      apply h x y b (a+s)
      intro he
      have hEq : a+s=b+s := he
      exact hne (add_right_cancel hEq).symm
    · simp
  calc
    P.left x a=∑ b:ZMod d,P.prob x y a b := (P.left_mass x y a).symm
    _=P.prob x y a (a+s) := hL
    _=∑ b:ZMod d,P.prob x y b (a+s) := hR.symm
    _=P.right y (a+s) := P.right_mass x y (a+s)

/-- Every fixed ordinary seed of an exact NS modular simulation is
already uniform, because the four perfect support equations force a
full cyclic translation invariance. -/
theorem perfect_marginal_uniform (P:NSBehavior Bool Bool (ZMod d) (ZMod d))
    (h:PerfectMod P) : ∀ x a,P.left x a=1/(d:ℝ) := by
  have h00 (a:ZMod d):P.left false a=P.right false a := by
    simpa using support_marginals P h false false a
  have h01 (a:ZMod d):P.left false a=P.right true a := by
    simpa using support_marginals P h false true a
  have h10 (a:ZMod d):P.left true a=P.right false a := by
    simpa using support_marginals P h true false a
  have h11 (a:ZMod d):P.left true a=P.right true (a+1) := by
    simpa using support_marginals P h true true a
  have hinv (a:ZMod d) : P.left false (a+1)=P.left false a := by
    rw [h01,←h11, h10,←h00]
  have hnat (k:ℕ) : P.left false (k:ZMod d)=P.left false 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ,hinv,ih]
  have hconst (a:ZMod d):P.left false a=P.left false 0 := by
    rw [←ZMod.natCast_zmod_val a]
    exact hnat a.val
  have hsum:=P.left_norm false
  simp_rw [hconst] at hsum
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,ZMod.card] at hsum
  have h0 : P.left false 0=1/(d:ℝ) := by
    apply (eq_div_iff (Nat.cast_ne_zero.mpr (NeZero.ne d))).mpr
    linarith
  intro x a
  cases x
  · rw [hconst,h0]
  · rw [h10,←h00,hconst,h0]

#print axioms perfect_marginal_uniform
end ExactMarginal

/-- Exact classical fair-bit leaf residual tail. -/
def residualCount (d n:ℕ):ℕ := 2^n % d
def optimalTail (d n:ℕ):ℝ := (residualCount d n:ℝ)/(2:ℝ)^n
def optimalMean (d:ℕ):ℝ := ∑' n:ℕ,optimalTail d n

abbrev PrefixBits (n:ℕ) := Fin n→Bool

/-- The actual local halt status after reading n independent fair
PR outputs. The order/labels can be adaptive; chronological returned
bits remain independent fair bits for each fixed ordinary tape. -/
abbrev HaltPrefix (d:ℕ) := (n:ℕ)→PrefixBits n→Option (Fin d)

def prefixRestrict {n m:ℕ}(h:n≤m)(w:PrefixBits m):PrefixBits n :=
  fun i=>w ⟨i.val,lt_of_lt_of_le i.isLt h⟩

def PrefixStable (H:HaltPrefix d) : Prop :=
  ∀ {n m:ℕ}(h:n≤m)(w:PrefixBits m)(a:Fin d),
    H n (prefixRestrict h w)=some a→H m w=some a

def stoppedCount {d:ℕ}(H:HaltPrefix d)(n:ℕ)(a:Fin d):ℕ :=
  (Finset.univ.filter (fun w:PrefixBits n=>H n w=some a)).card

def stoppedMass {d:ℕ}(H:HaltPrefix d)(n:ℕ)(a:Fin d):ℝ :=
  (stoppedCount H n a:ℝ)/(2:ℝ)^n

def eventualMass {d:ℕ}(H:HaltPrefix d)(a:Fin d):ℝ :=
  sSup (Set.range (fun n=>stoppedMass H n a))

def tailMass {d:ℕ}(H:HaltPrefix d)(n:ℕ):ℝ :=
  1-∑ a:Fin d,stoppedMass H n a

lemma prefix_card (n:ℕ):Fintype.card (PrefixBits n)=2^n := by
  simp [PrefixBits,Fintype.card_fun]

lemma stopped_mass_le_one {d:ℕ}(H:HaltPrefix d)(n:ℕ)(a:Fin d) :
    stoppedMass H n a≤1 := by
  unfold stoppedMass
  apply (div_le_iff₀ (by positivity : 0<(2:ℝ)^n)).mpr
  rw [one_mul]
  have h : stoppedCount H n a≤2^n := by
    unfold stoppedCount
    rw [←prefix_card]
    exact Finset.card_le_univ _
  exact_mod_cast h

lemma stopped_mass_le_eventual {d:ℕ}(H:HaltPrefix d)(n:ℕ)(a:Fin d) :
    stoppedMass H n a≤eventualMass H a := by
  unfold eventualMass
  apply le_csSup
  · exact ⟨1,by rintro x ⟨m,rfl⟩; exact stopped_mass_le_one H m a⟩
  · exact Set.mem_range_self n

/-- Exact dyadic bound on each uniformly distributed final label:
among the 2^n equally probable chronological bit prefixes, at most
floor(2^n/d) may already have stopped at a certain label. -/
theorem stopped_count_bound {d:ℕ}(hd:0<d)(H:HaltPrefix d)
    (hu:∀ a,eventualMass H a=1/(d:ℝ))(n:ℕ)(a:Fin d) :
    stoppedCount H n a≤2^n/d := by
  have h:=stopped_mass_le_eventual H n a
  rw [hu,stoppedMass] at h
  have hR := (div_le_div_iff₀ (by positivity : 0<(2:ℝ)^n)
    (Nat.cast_pos.mpr hd)).mp h
  rw [one_mul] at hR
  apply (Nat.le_div_iff_mul_le hd).mpr
  exact_mod_cast hR

/-- Universal sharp lower bound on the tail after n local fair-bit
queries, independently of any order in which distinct PR labels
were selected or what the other party does. -/
theorem tail_lower {d:ℕ}(hd:0<d)(H:HaltPrefix d)
    (hu:∀ a,eventualMass H a=1/(d:ℝ))(n:ℕ) :
    optimalTail d n≤tailMass H n := by
  have hpoint(a:Fin d):stoppedMass H n a≤((2^n/d:ℕ):ℝ)/(2:ℝ)^n := by
    unfold stoppedMass
    exact div_le_div_of_nonneg_right (by exact_mod_cast stopped_count_bound hd H hu n a)
      (by positivity)
  have hsum := Finset.sum_le_sum (fun a (_:a∈(Finset.univ:Finset (Fin d)))=>hpoint a)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
  have he : ((residualCount d n:ℕ):ℝ)+(d:ℝ)*((2^n/d:ℕ):ℝ)=(2:ℝ)^n := by
    unfold residualCount
    exact_mod_cast Nat.mod_add_div (2^n) d
  unfold optimalTail tailMass
  apply (div_le_iff₀ (by positivity : 0<(2:ℝ)^n)).mpr
  have h' : (∑ a:Fin d,stoppedMass H n a)*(2:ℝ)^n≤
      (d:ℝ)*((2^n/d:ℕ):ℝ) := by
    have hp : (2:ℝ)^n≠0:=by positivity
    have hh:=mul_le_mul_of_nonneg_right hsum (by positivity : 0≤(2:ℝ)^n)
    calc
      _≤((d:ℝ)*(((2^n/d:ℕ):ℝ)/(2:ℝ)^n))*(2:ℝ)^n:=hh
      _=_:=by field_simp [hp] <;> ring
  rw [sub_mul,one_mul]
  linarith

theorem optimalTail_summable {d:ℕ}(hd:0<d) : Summable (optimalTail d) := by
  have hg : Summable (fun n:ℕ=>(d:ℝ)*(1/2:ℝ)^n) :=
    (summable_geometric_of_norm_lt_one (by norm_num : ‖(1/2:ℝ)‖<1)).mul_left _
  apply hg.of_nonneg_of_le
  · intro n; unfold optimalTail; positivity
  · intro n
    unfold optimalTail residualCount
    rw [div_pow,one_pow,←mul_div_assoc,mul_one]
    exact div_le_div_of_nonneg_right
      (by exact_mod_cast (Nat.mod_lt (2^n) hd).le) (by positivity)

theorem expected_lower {d:ℕ}(hd:0<d)(H:HaltPrefix d)
    (hu:∀ a,eventualMass H a=1/(d:ℝ))
    (hfinite:Summable (tailMass H)) :
    optimalMean d≤∑' n:ℕ,tailMass H n := by
  unfold optimalMean
  exact (optimalTail_summable hd).tsum_le_tsum (tail_lower hd H hu) hfinite

#print axioms stopped_count_bound
#print axioms tail_lower
#print axioms expected_lower
end OptimalModPR
