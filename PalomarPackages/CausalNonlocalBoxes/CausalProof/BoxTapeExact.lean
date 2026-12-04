module

public import CausalProof.BoxTape

@[expose] public section

/-! The deterministic mixed-radix strategy realizes the same exact target
for an arbitrary normalized tape measure (simply ignore the tape). Thus the
necessity conditioned on arbitrary classical randomness is an iff in the
literal eventual-output law as well. -/
namespace SameOrderBox
open MeasureTheory Finset
open scoped BigOperators ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

variable {Ω M : Type*} [FunLike M (Set Ω) ℝ≥0∞] [OuterMeasureClass M Ω]
variable {d : ℕ→ℕ} [∀ j,NeZero (d j)] {e n : ℕ} [NeZero e]

theorem qratio_zero_enn (c D : ℕ) (hD : 0<D)
    (h : (c:ℚ)/(D:ℚ)=0) :
    (c:ℝ≥0∞)/(D:ℝ≥0∞)=0 := by
  have hDq : (0:ℚ)<D := by exact_mod_cast hD
  have hc : (c:ℚ)=0 := (div_eq_zero_iff.mp h).resolve_right hDq.ne'
  have hcz : c=0 := by exact_mod_cast hc
  simp [hcz]

theorem qratio_recip_enn (c D e : ℕ) (hD : 0<D) (he : 0<e)
    (h : (c:ℚ)/(D:ℚ)=1/(e:ℚ)) :
    (c:ℝ≥0∞)/(D:ℝ≥0∞)=1/(e:ℝ≥0∞) := by
  have hDq : (0:ℚ)<D := by exact_mod_cast hD
  have heq : (0:ℚ)<e := by exact_mod_cast he
  have hceq := (div_eq_div_iff hDq.ne' heq.ne').mp h
  rw [one_mul] at hceq
  have hce : c*e=D := by exact_mod_cast hceq
  have hc : c≠0 := by
    intro hz
    rw [hz,zero_mul] at hce
    omega
  have hc0 : (c:ℝ≥0∞)≠0 := by exact_mod_cast hc
  have hcf : (c:ℝ≥0∞)≠∞ := ENNReal.natCast_ne_top _
  rw [←hce,Nat.cast_mul]
  simpa only [mul_one] using
    (ENNReal.mul_div_mul_left (1:ℝ≥0∞) (e:ℝ≥0∞) hc0 hcf)

theorem tapeFixed_as (μ : M) (f : Inputs d) (out : Bool→History d n→ZMod e) :
    TapeAS μ (fun _ => fixedLocal f out) := by
  intro x m ε hε
  let k := max m n
  have hn : n≤k := le_max_right _ _
  refine ⟨k,le_max_left _ _,?_⟩
  have hh (a : History d k) : Halt (fixedLocal f out) x k a :=
    ⟨out x (restrict d n k hn a),by simp [fixedLocal,hn]⟩
  unfold tapeHaltDeficit tapeEventMass
  simpa [hh] using hε

theorem tapeFixed_pair_after (μ : M) (hμ : μ Set.univ=1)
    (P : FiniteProtocol d e n) (hP : finiteSupport P) (x y : Bool)
    (m : ℕ) (hm : n≤m) (v w : ZMod e) :
    tapePairMass μ (fun _ => fixedProtocol P) x y m v w =
      tapeTarget e x y v w := by
  classical
  have ht := tapeEventMass_constant μ hμ
    (fun a : History d m => (fixedProtocol P).alice.output x m a=some v ∧
      (fixedProtocol P).bob.output y m ((protocolMap (fixedProtocol P) x y).apply m a)=some w)
  change tapePairMass μ (fun _ => fixedProtocol P) x y m v w =
    ((pairSet (fixedProtocol P) x y m v w).card:ℝ≥0∞)/(capacity d m:ℝ≥0∞) at ht
  rw [ht]
  have hq := fixed_pairMass_after P x y m hm v w
  rw [perfect_support_actual_law P hP,targetLaw_formula] at hq
  change ((pairSet (fixedProtocol P) x y m v w).card:ℚ)/(capacity d m:ℚ)=_ at hq
  by_cases h : w=v+bitProduct x y e
  · rw [tapeTarget,ite_eq_left h]
    rw [ite_eq_left h] at hq
    exact qratio_recip_enn _ _ _ (capacity_pos d m) (Nat.pos_of_ne_zero (NeZero.ne e)) hq
  · rw [tapeTarget,ite_eq_right h]
    rw [ite_eq_right h] at hq
    exact qratio_zero_enn _ _ (capacity_pos d m) hq

theorem tapeFixed_pair_before (μ : M) (hμ : μ Set.univ=1)
    (P : FiniteProtocol d e n) (x y : Bool)
    (m : ℕ) (hm : m<n) (v w : ZMod e) :
    tapePairMass μ (fun _ => fixedProtocol P) x y m v w=0 := by
  classical
  have ht := tapeEventMass_constant μ hμ
    (fun a : History d m => (fixedProtocol P).alice.output x m a=some v ∧
      (fixedProtocol P).bob.output y m ((protocolMap (fixedProtocol P) x y).apply m a)=some w)
  change tapePairMass μ (fun _ => fixedProtocol P) x y m v w =
    ((pairSet (fixedProtocol P) x y m v w).card:ℝ≥0∞)/(capacity d m:ℝ≥0∞) at ht
  rw [ht]
  exact qratio_zero_enn _ _ (capacity_pos d m) (fixed_pairMass_before P x y m hm v w)

theorem tapeFixed_exact (μ : M) (hμ : μ Set.univ=1)
    (P : FiniteProtocol d e n) (hP : finiteSupport P) :
    TapeExact μ (fun _ => fixedProtocol P) := by
  refine ⟨tapeFixed_as μ P.inputA P.outputA,tapeFixed_as μ P.inputB P.outputB,?_⟩
  intro x y v w
  apply le_antisymm
  · apply iSup_le
    intro m
    by_cases hm : n≤m
    · rw [tapeFixed_pair_after μ hμ P hP x y m hm]
    · rw [tapeFixed_pair_before μ hμ P x y m (by omega)]
      exact zero_le
  · rw [←tapeFixed_pair_after μ hμ P hP x y n le_rfl]
    exact le_iSup (fun m : ℕ => tapePairMass μ (fun _ : Ω => fixedProtocol P) x y m v w) n

/-- Exact common fixed definite order, all normalized classical tape laws,
all finite resource alphabet sequences, and arbitrary a.s. stopping. -/
theorem randomized_same_order_exact_iff (μ : M) (hμ : μ Set.univ=1)
    (hd : ∀ j,2≤d j) :
    (∃ P : Ω→Protocol d e, TapeExact μ P) ↔ ∃ n,e∣capacity d n := by
  constructor
  · rintro ⟨P,hP⟩
    exact tape_exact_necessary μ hμ P hP
  · rintro ⟨n,hn⟩
    exact ⟨fun _ => fixedProtocol (carryProtocol d e n),
      tapeFixed_exact μ hμ _ (carry_support_of_dvd hd hn)⟩

/-- In particular the literal measure-theoretic model for any probability
space of all shared and private randomness. -/
theorem probability_tapes_same_order_exact_iff {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (hμ : μ Set.univ=1) (hd : ∀ j,2≤d j) :
    (∃ P : Ω→Protocol d e, TapeExact μ P) ↔ ∃ n,e∣capacity d n :=
  randomized_same_order_exact_iff μ hμ hd

#print axioms randomized_same_order_exact_iff
#print axioms probability_tapes_same_order_exact_iff
end SameOrderBox

