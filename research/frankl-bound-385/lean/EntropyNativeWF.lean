import EntropyConditionalWF
import Mathlib.Data.Fin.Tuple.Basic
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
namespace FranklEntropy
attribute [local instance] Classical.propDecidable
variable {Ω A B:Type*} [Fintype Ω] [Fintype A] [Fintype B]

def history {n:ℕ} (bits:Ω→Fin n→Bool) (i:Fin n) (ω:Ω) : Fin i.val→Bool :=
  fun j=>bits ω (j.castLT (lt_trans j.isLt i.isLt))
def bit {n:ℕ} (bits:Ω→Fin n→Bool) (i:Fin n) (ω:Ω) : Bool := bits ω i

def native {n:ℕ} (P:Law Ω) (bits:Ω→Fin n→Bool) (i:Fin n)
    (u:Fin i.val→Bool) : ℝ :=
  condMass (joint P (bit bits i) (history bits i)) u false

def histLaw {n:ℕ} (P:Law Ω) (bits:Ω→Fin n→Bool) (i:Fin n) : Law (Fin i.val→Bool) :=
  push P (history bits i)

theorem native_nonneg {n:ℕ} (P:Law Ω) (bits:Ω→Fin n→Bool) (i:Fin n) (u:Fin i.val→Bool):
    0≤native P bits i u := cond_nonneg _ _ _
theorem native_le_one {n:ℕ} (P:Law Ω) (bits:Ω→Fin n→Bool) (i:Fin n) (u:Fin i.val→Bool):
    native P bits i u≤1 := cond_le_one _ _ _

theorem condH_native {n:ℕ} (P:Law Ω) (bits:Ω→Fin n→Bool) (i:Fin n) :
    condH P (bit bits i) (history bits i) =
      ∑ u,(histLaw P bits i).mass u*Real.binEntropy (native P bits i u) := by
  exact native_conditional_entropy _ _ _

theorem joint_right (P:Law Ω) (x:Ω→A) (y:Ω→B) :
    rightMarg (joint P x y)=push P x := by
  classical
  apply Law.ext_mass
  funext a
  simp only [rightMarg,joint,push_mass,pushMass]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ω _
  by_cases h:x ω=a
  · simp [Prod.mk.injEq,h]
  · simp [Prod.mk.injEq,h]

theorem native_mean {n:ℕ} (P:Law Ω) (bits:Ω→Fin n→Bool) (i:Fin n) :
    (∑ u,(histLaw P bits i).mass u*native P bits i u)=(push P (bit bits i)).mass false := by
  let Q:=joint P (bit bits i) (history bits i)
  have hL:leftMarg Q=histLaw P bits i := joint_left _ _ _
  have hR:rightMarg Q=push P (bit bits i) := joint_right _ _ _
  rw [←hR]
  change (∑ u,(histLaw P bits i).mass u*condMass Q u false)=∑ u,Q.mass (u,false)
  rw [←hL]
  simp_rw [←cond_factor]

theorem H_zero_vector (P:Law Ω) (bits:Ω→Fin 0→Bool) : H (push P bits)=0 := by
  have h:=H_max (push P bits)
  have hc:Fintype.card (Fin 0→Bool)=1 := by simp
  rw [hc] at h
  simp only [Nat.cast_one,Real.log_one] at h
  exact le_antisymm h (H_nonneg _)

/-- Exact Shannon decomposition into native prefix conditional binary entropies. -/
theorem H_native_chain (n:ℕ) (P:Law Ω) (bits:Ω→Fin n→Bool) :
    H (push P bits) = ∑ i:Fin n,condH P (bit bits i) (history bits i) := by
  induction n with
  | zero =>
    simp [H_zero_vector]
  | succ n ih =>
    let preBits:Ω→Fin n→Bool:=fun ω j=>bits ω j.castSucc
    let f:(Fin (n+1)→Bool)→(Fin n→Bool)×Bool:=
      fun a=>(fun j=>a j.castSucc,a (Fin.last n))
    have hf:Function.Injective f := by
      intro a b h
      funext j
      refine Fin.lastCases ?_ (fun k=>?_) j
      · exact congrArg Prod.snd h
      · exact congrFun (congrArg Prod.fst h) k
    have hJ:joint P (bit bits (Fin.last n)) (history bits (Fin.last n))=
        push (push P bits) f := by
      rw [push_comp]
      unfold joint
      rfl
    have hHist:history bits (Fin.last n)=preBits := rfl
    rw [Fin.sum_univ_castSucc]
    have hLast:condH P (bit bits (Fin.last n)) (history bits (Fin.last n))=
        H (push P bits)-H (push P preBits) := by
      rw [condH_eq_sub,hJ,H_push_inj _ hf,hHist]
    rw [hLast]
    have hp:(∑ i:Fin n,condH P (bit bits i.castSucc) (history bits i.castSucc))=
        H (push P preBits) := by
      rw [ih preBits]
      rfl
    rw [hp]
    ring

theorem H_native_chain_explicit (n:ℕ) (P:Law Ω) (bits:Ω→Fin n→Bool) :
    H (push P bits) =
      ∑ i:Fin n,∑ u,(histLaw P bits i).mass u*Real.binEntropy (native P bits i u) := by
  rw [H_native_chain]
  simp_rw [condH_native]

#print axioms native_mean
#print axioms H_native_chain_explicit
end FranklEntropy
