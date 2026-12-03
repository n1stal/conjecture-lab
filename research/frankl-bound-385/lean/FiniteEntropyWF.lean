import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators
noncomputable section
namespace FranklEntropy

structure Law (A : Type*) [Fintype A] where
  mass : A → ℝ
  nonneg : ∀ a, 0 ≤ mass a
  total : ∑ a, mass a = 1

variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]

def Hmass (w : A → ℝ) : ℝ := ∑ a, Real.negMulLog (w a)
def H (P : Law A) : ℝ := Hmass P.mass

theorem mass_le_one (P : Law A) (a:A) : P.mass a ≤ 1 := by
  rw [← P.total]
  exact Finset.single_le_sum (fun i _=>P.nonneg i) (Finset.mem_univ a)

theorem H_nonneg (P:Law A) : 0≤H P :=
  Finset.sum_nonneg (fun a _=> Real.negMulLog_nonneg (P.nonneg a) (mass_le_one P a))

def pushMass (w:A→ℝ) (f:A→B) (b:B) : ℝ := by
  classical
  exact ∑ a, if f a = b then w a else 0

theorem pushMass_total (w:A→ℝ) (f:A→B) : (∑ b,pushMass w f b)=(∑ a,w a) := by
  classical
  unfold pushMass
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  simp

def push (P:Law A) (f:A→B) : Law B := by
  classical
  exact ⟨pushMass P.mass f, (fun b=>Finset.sum_nonneg (fun a _=>by split <;> simp [P.nonneg])),
    by rw [pushMass_total,P.total]⟩

@[simp] theorem push_mass (P:Law A) (f:A→B) (b:B) : (push P f).mass b=pushMass P.mass f b:=rfl

def leftMarg (P:Law (A×B)) : Law A :=
  ⟨fun a=>∑ b,P.mass (a,b),
    fun a=>Finset.sum_nonneg (fun b _=>P.nonneg (a,b)),
    by rw [← Fintype.sum_prod_type]; exact P.total⟩

def rightMarg (P:Law (A×B)) : Law B :=
  ⟨fun b=>∑ a,P.mass (a,b),
    fun b=>Finset.sum_nonneg (fun a _=>P.nonneg (a,b)),
    by rw [Finset.sum_comm, ← Fintype.sum_prod_type]; exact P.total⟩

theorem Law.ext_mass {P Q:Law A} (h:P.mass=Q.mass) : P=Q := by
  cases P; cases Q; cases h; rfl

theorem leftMarg_eq_push (P:Law (A×B)) : leftMarg P=push P Prod.fst := by
  classical
  apply Law.ext_mass
  funext a
  simp only [leftMarg,push_mass,pushMass]
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  simp

def condMass (P:Law (A×B)) (a:A) (b:B) : ℝ := P.mass (a,b)/(leftMarg P).mass a

theorem cond_nonneg (P:Law (A×B)) (a:A) (b:B) :0≤condMass P a b :=
  div_nonneg (P.nonneg _) ((leftMarg P).nonneg _)

theorem entry_le_left (P:Law (A×B)) (a:A) (b:B) :
    P.mass (a,b) ≤ (leftMarg P).mass a := by
  exact Finset.single_le_sum (fun j _=>P.nonneg (a,j)) (Finset.mem_univ b)

theorem cond_le_one (P:Law (A×B)) (a:A) (b:B) : condMass P a b≤1 := by
  unfold condMass
  by_cases h:(leftMarg P).mass a=0
  · simp [h]
  · have hp:0<(leftMarg P).mass a := lt_of_le_of_ne ((leftMarg P).nonneg a) (Ne.symm h)
    exact (div_le_iff₀ hp).mpr (by simpa using entry_le_left P a b)

theorem cond_factor (P:Law (A×B)) (a:A) (b:B) :
    P.mass (a,b)=(leftMarg P).mass a * condMass P a b := by
  unfold condMass
  by_cases h:(leftMarg P).mass a=0
  · have hz : P.mass (a,b)=0 := le_antisymm ((entry_le_left P a b).trans h.le) (P.nonneg _)
    simp [h,hz]
  · field_simp

theorem cond_total (P:Law (A×B)) (a:A) (ha:(leftMarg P).mass a≠0) :
    ∑ b,condMass P a b=1 := by
  unfold condMass
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul]
  change (leftMarg P).mass a * ((leftMarg P).mass a)⁻¹=1
  exact mul_inv_cancel₀ ha

/-- Exact Shannon chain rule, allowing zero marginal rows. -/
theorem H_chain (P:Law (A×B)) :
    H P=H (leftMarg P)+∑ a,(leftMarg P).mass a * Hmass (condMass P a) := by
  unfold H Hmass
  rw [Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  calc
    (∑ b,Real.negMulLog (P.mass (a,b))) =
        ∑ b, (condMass P a b * Real.negMulLog ((leftMarg P).mass a)
             + (leftMarg P).mass a * Real.negMulLog (condMass P a b)) := by
          apply Finset.sum_congr rfl
          intro b _
          rw [cond_factor P a b,Real.negMulLog_mul]
    _ = Real.negMulLog ((leftMarg P).mass a) +
           (leftMarg P).mass a * ∑ b,Real.negMulLog (condMass P a b) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
          by_cases h:(leftMarg P).mass a=0
          · simp [h]
          · rw [cond_total P a h,one_mul]

theorem H_left_le (P:Law (A×B)) : H (leftMarg P)≤H P := by
  rw [H_chain]
  have h:0≤∑ a,(leftMarg P).mass a*Hmass (condMass P a) :=
    Finset.sum_nonneg (fun a _=>mul_nonneg ((leftMarg P).nonneg a)
      (Finset.sum_nonneg (fun b _=>Real.negMulLog_nonneg (cond_nonneg P a b) (cond_le_one P a b))))
  linarith

def independent (P:Law A) (Q:Law B) : Law (A×B) :=
  ⟨fun ab=>P.mass ab.1*Q.mass ab.2, fun ab=>mul_nonneg (P.nonneg _) (Q.nonneg _),
    by rw [Fintype.sum_prod_type]; simp [← Finset.mul_sum,P.total,Q.total]⟩

theorem H_independent (P:Law A) (Q:Law B) : H (independent P Q)=H P+H Q := by
  unfold H Hmass independent
  simp only [Fintype.sum_prod_type,Real.negMulLog_mul]
  simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,Q.total,one_mul]
  simp [← Finset.sum_mul,P.total]

#print axioms H_chain
#print axioms H_independent
end FranklEntropy
