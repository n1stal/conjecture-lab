module

public import CausalProof.BoxStopped
public import Mathlib.MeasureTheory.OuterMeasure.AE
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Basic.ENNReal.BigOperators

@[expose] public section

/-! Actual shared/private classical tapes. Fixing all tapes leaves deterministic
local strategies; their joint tape law can be arbitrary. The finite resource
histories are still independent and exactly uniform. We work with any normalized
outer measure (in particular, the outer measure of an arbitrary probability
space), so no extra regularity assumption on the local tape space is needed for
the necessity argument. For measurable protocols these are the usual physical
cylinder-event probabilities. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace SameOrderBox
open MeasureTheory
open scoped BigOperators ENNReal
open Finset

variable {Ω : Type*} {M : Type*} [FunLike M (Set Ω) ℝ≥0∞]
  [OuterMeasureClass M Ω]
variable {d : ℕ → ℕ} [∀ j, NeZero (d j)] {e : ℕ}

/-- Independent uniform resource cylinder and arbitrary external tape law. -/
noncomputable def tapeEventMass (μ : M) {n : ℕ}
    (p : Ω → History d n → Prop) : ℝ≥0∞ :=
  (∑ a : History d n, μ {ω | p ω a}) / (capacity d n : ℝ≥0∞)

/-- The mass of all as-yet-unhalted histories on one side at level n. -/
noncomputable def tapeHaltDeficit (μ : M) (S : Ω → LocalStrategy d e)
    (x : Bool) (n : ℕ) : ℝ≥0∞ :=
  tapeEventMass μ (fun ω a => ¬Halt (S ω) x n a)

def TapeAS (μ : M) (S : Ω → LocalStrategy d e) : Prop :=
  ∀ x n (ε : ℝ≥0∞), 0 < ε →
    ∃ m, n ≤ m ∧ tapeHaltDeficit μ S x m < ε

/-- Each joint finite output event uses the true paired local histories of
the recursive common-order wiring (at a fixed joint tape). -/
noncomputable def tapePairMass (μ : M) (P : Ω → Protocol d e)
    (x y : Bool) (n : ℕ) (v w : ZMod e) : ℝ≥0∞ :=
  tapeEventMass μ (fun ω a =>
    (P ω).alice.output x n a = some v ∧
    (P ω).bob.output y n ((protocolMap (P ω) x y).apply n a) = some w)

noncomputable def tapeTarget (e : ℕ) (x y : Bool) (v w : ZMod e) : ℝ≥0∞ :=
  if w = v + bitProduct x y e then 1/(e:ℝ≥0∞) else 0

/-- Cumulative cylinder law. Since local output determinations are stable,
the supremum in n is exactly the probability of the eventual output event. -/
def TapeExact (μ : M) (P : Ω → Protocol d e) : Prop :=
  TapeAS μ (fun ω => (P ω).alice) ∧
  TapeAS μ (fun ω => (P ω).bob) ∧
  ∀ x y v w, (⨆ n, tapePairMass μ P x y n v w) = tapeTarget e x y v w

theorem encap_ne_zero (d : ℕ→ℕ) [∀ j,NeZero (d j)] (n : ℕ) :
    (capacity d n : ℝ≥0∞) ≠ 0 := by
  exact_mod_cast (Nat.ne_of_gt (capacity_pos d n))

/-- A whole literal prefix cylinder of resource histories has positive
probability 1/D_n, independently of the tape event B. -/
theorem tape_cylinder_lower (μ : M) {n m : ℕ} (hnm : n ≤ m)
    (a : History d n) (B : Set Ω) (p : Ω → History d m → Prop)
    (hB : ∀ b, Extends d n m a b → B ⊆ {ω | p ω b}) :
    μ B / (capacity d n : ℝ≥0∞) ≤ tapeEventMass μ p := by
  classical
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hnm
  let Q : ℕ := capacity (fun j => d (n+j)) k
  let V : Finset (History d (n+k)) :=
    Finset.univ.map (appendEmbedding d a k)
  have hV : V.card=Q := by simp [V,Q,Finset.card_map]
  have hs : (∑ b ∈ V, μ B) ≤ ∑ b : History d (n+k), μ {ω | p ω b} := by
    calc
      _ ≤ ∑ b ∈ V, μ {ω | p ω b} := by
        apply Finset.sum_le_sum
        intro b hb
        obtain ⟨u,_,he⟩ := Finset.mem_map.mp hb
        change append d a k u = b at he
        subst b
        exact measure_mono (hB _ (append_extends d a k u))
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => bot_le)
  have hsum : (∑ b ∈ V, μ B) = (Q : ℝ≥0∞)*μ B := by
    rw [Finset.sum_const,hV,nsmul_eq_mul]
  have hQ0 : (Q : ℝ≥0∞) ≠ 0 := encap_ne_zero (fun j => d (n+j)) k
  have hQf : (Q : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top Q
  unfold tapeEventMass
  rw [capacity_append,Nat.cast_mul]
  calc
    _ = ((Q:ℝ≥0∞)*μ B)/((Q:ℝ≥0∞)*(capacity d n:ℝ≥0∞)) :=
      (ENNReal.mul_div_mul_left _ _ hQ0 hQf).symm
    _ = (∑ b ∈ V, μ B)/((capacity d n:ℝ≥0∞)*(Q:ℝ≥0∞)) := by rw [hsum,mul_comm (Q:ℝ≥0∞) (capacity d n:ℝ≥0∞)]
    _ ≤ _ := ENNReal.div_le_div_right hs _

/-- Almost-sure physical stopping forces every local prefix to have a
halting extension for almost every fixed classical tape. -/
theorem tape_dense_ae (μ : M) (S : Ω → LocalStrategy d e)
    (hS : TapeAS μ S) : ∀ᵐ ω ∂μ, DenseHalt (S ω) := by
  classical
  unfold DenseHalt
  apply ae_all_iff.mpr
  intro x
  apply ae_all_iff.mpr
  intro n
  apply ae_all_iff.mpr
  intro a
  apply ae_iff.mpr
  let B : Set Ω := {ω | ¬ ∃ (m : ℕ) (b : History d m),
      Extends d n m a b ∧ Halt (S ω) x m b}
  change μ B = 0
  by_contra h0
  have hε : 0 < μ B/(capacity d n:ℝ≥0∞) :=
    ENNReal.div_pos h0 (ENNReal.natCast_ne_top _)
  obtain ⟨m,hm,hl⟩ := hS x n _ hε
  have hb : μ B/(capacity d n:ℝ≥0∞) ≤ tapeHaltDeficit μ S x m := by
    apply tape_cylinder_lower μ hm a B
    intro b he ω hω hh
    exact hω ⟨m,b,he,hh⟩
  exact (not_lt_of_ge hb) hl

/-- Every illegal finite paired output event has zero mass, so for almost
every fixed tape all finite jointly halted prefix relations are legal. -/
theorem tape_support_ae (μ : M) (P : Ω → Protocol d e)
    (hP : TapeExact μ P) [NeZero e] :
    ∀ᵐ ω ∂μ, PrefixSupport (P ω) := by
  classical
  unfold PrefixSupport
  apply ae_all_iff.mpr; intro x
  apply ae_all_iff.mpr; intro y
  apply ae_all_iff.mpr; intro n
  apply ae_all_iff.mpr; intro a
  apply ae_all_iff.mpr; intro v
  apply ae_all_iff.mpr; intro w
  by_cases h : w=v+bitProduct x y e
  · exact ae_of_all μ (fun _ _ _ => h)
  · let E : Set Ω := {ω |
      (P ω).alice.output x n a=some v ∧
      (P ω).bob.output y n ((protocolMap (P ω) x y).apply n a)=some w}
    have hz : tapePairMass μ P x y n v w=0 := by
      apply le_antisymm _ bot_le
      have hu := le_iSup (fun k => tapePairMass μ P x y k v w) n
      rw [hP.2.2 x y v w,tapeTarget,ite_eq_right h] at hu
      exact hu
    have hle : μ E/(capacity d n:ℝ≥0∞) ≤ tapePairMass μ P x y n v w := by
      unfold tapePairMass tapeEventMass
      apply ENNReal.div_le_div_right
      exact Finset.single_le_sum
        (f:=fun b : History d n => μ {ω |
          (P ω).alice.output x n b=some v ∧
          (P ω).bob.output y n ((protocolMap (P ω) x y).apply n b)=some w})
        (fun _ _ => zero_le) (Finset.mem_univ a)
    have hE : μ E=0 := by
      rw [hz] at hle
      have hh : μ E/(capacity d n:ℝ≥0∞)=0 := le_antisymm hle bot_le
      exact (ENNReal.div_eq_zero_iff.mp hh).resolve_right (ENNReal.natCast_ne_top _)
    apply ae_iff.mpr
    apply measure_mono_null _ hE
    intro ω hω
    by_contra hn
    exact hω (fun ha hb => False.elim (hn ⟨ha,hb⟩))

/-- Full necessity for arbitrarily randomized local protocols (joint tape
law any probability measure). No finite bound on the stopping time or
support of the classical randomness is assumed. -/
theorem tape_exact_necessary (μ : M) (hμ : μ Set.univ=1)
    (P : Ω → Protocol d e) [NeZero e] (hP : TapeExact μ P) :
    ∃ n, e ∣ capacity d n := by
  have ha := tape_dense_ae μ (fun ω => (P ω).alice) hP.1
  have hb := tape_dense_ae μ (fun ω => (P ω).bob) hP.2.1
  have hp := tape_support_ae μ P hP
  by_contra hn
  have hf : ∀ᵐ ω ∂μ, False := by
    filter_upwards [ha,hb,hp] with ω ha hb hp
    exact hn (dense_no_exact (P ω) ha hb hp)
  have hz := ae_iff.mp hf
  simp [hμ] at hz

/-- Constant tapes reduce exactly to the counted finite cylinder law. -/
theorem tapeEventMass_constant (μ : M) (hμ : μ Set.univ=1) {n : ℕ}
    (p : History d n → Prop) [DecidablePred p] :
    tapeEventMass μ (fun _ a => p a) =
      (((Finset.univ : Finset (History d n)).filter p).card : ℝ≥0∞) /
        (capacity d n : ℝ≥0∞) := by
  classical
  unfold tapeEventMass
  congr 1
  have h (a : History d n) : μ {ω | p a} = if p a then 1 else 0 := by
    by_cases hp : p a <;> simp [hp,hμ]
  simp only [h,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]

end SameOrderBox

#print axioms SameOrderBox.tape_dense_ae
#print axioms SameOrderBox.tape_support_ae
#print axioms SameOrderBox.tape_exact_necessary
