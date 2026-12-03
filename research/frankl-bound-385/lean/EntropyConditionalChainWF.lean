import EntropyNativeWF
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
namespace FranklEntropy
attribute [local instance] Classical.propDecidable
variable {Ω D A B:Type*} [Fintype Ω] [Fintype D] [Fintype A] [Fintype B]

theorem H_joint_swap (P:Law Ω) (x:Ω→A) (y:Ω→B) :
    H (joint P x y)=H (joint P y x) := by
  let f:(B×A)→A×B:=Prod.swap
  have hf:Function.Injective f:=by
    intro a b h
    exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
  have he:joint P y x=push (joint P x y) f := by
    unfold joint
    rw [push_comp]
    rfl
  rw [he,H_push_inj _ hf]

theorem condH_sym_information (P:Law Ω) (x:Ω→A) (y:Ω→B):
    H (push P x)-condH P x y=H (push P y)-condH P y x := by
  rw [condH_eq_sub,condH_eq_sub,H_joint_swap P x y]
  ring

theorem condH_zero_vector (P:Law Ω) (bits:Ω→Fin 0→Bool) (d:Ω→D) :
    condH P bits d=0 := by
  have hi:Function.Injective (Prod.fst:D×(Fin 0→Bool)→D) := by
    intro a b h
    apply Prod.ext h
    funext i
    exact Fin.elim0 i
  rw [condH_eq_sub,←joint_left P bits d,leftMarg_eq_push,H_push_inj _ hi,sub_self]

/-- Shannon prefix chain with arbitrary additional finite side information. -/
theorem condH_native_chain (n:ℕ) (P:Law Ω) (bits:Ω→Fin n→Bool) (d:Ω→D) :
    condH P bits d = ∑ i:Fin n,condH P (bit bits i) (fun ω=>(d ω,history bits i ω)) := by
  induction n with
  | zero => simp [condH_zero_vector]
  | succ n ih =>
    let preBits:Ω→Fin n→Bool:=fun ω j=>bits ω j.castSucc
    let f:(D×(Fin (n+1)→Bool))→(D×(Fin n→Bool))×Bool:=
      fun da=>((da.1,fun j=>da.2 j.castSucc),da.2 (Fin.last n))
    have hf:Function.Injective f := by
      intro a b h
      apply Prod.ext
      · exact congrArg (fun p=>p.1.1) h
      · funext j
        refine Fin.lastCases ?_ (fun k=>?_) j
        · exact congrArg Prod.snd h
        · exact congrFun (congrArg (fun p=>p.1.2) h) k
    have hJ:joint P (bit bits (Fin.last n)) (fun ω=>(d ω,history bits (Fin.last n) ω))=
        push (joint P bits d) f := by
      unfold joint
      rw [push_comp]
      rfl
    have hHist:history bits (Fin.last n)=preBits:=rfl
    have hLast:condH P (bit bits (Fin.last n)) (fun ω=>(d ω,history bits (Fin.last n) ω))=
        condH P bits d-condH P preBits d := by
      rw [condH_eq_sub,hJ,H_push_inj _ hf,hHist,condH_eq_sub,condH_eq_sub]
      unfold joint
      ring
    rw [Fin.sum_univ_castSucc,hLast]
    have hp:(∑ i:Fin n,condH P (bit bits i.castSucc) (fun ω=>(d ω,history bits i.castSucc ω)))=
        condH P preBits d := by
      rw [ih preBits]
      rfl
    rw [hp]
    ring

def nativeInfo {n:ℕ} (P:Law Ω) (bits:Ω→Fin n→Bool) (d:Ω→D) (i:Fin n):ℝ:=
    condH P (bit bits i) (history bits i) -
      condH P (bit bits i) (fun ω=>(d ω,history bits i ω))

theorem nativeInfo_nonneg {n:ℕ} (P:Law Ω) (bits:Ω→Fin n→Bool) (d:Ω→D) (i:Fin n):
    0≤nativeInfo P bits d i := by
  apply sub_nonneg.mpr
  exact condH_reduce P (bit bits i) (fun ω=>(d ω,history bits i ω)) Prod.snd

theorem nativeInfo_le_nativeH {n:ℕ} (P:Law Ω) (bits:Ω→Fin n→Bool) (d:Ω→D) (i:Fin n):
    nativeInfo P bits d i≤condH P (bit bits i) (history bits i) := by
  unfold nativeInfo
  exact sub_le_self _ (CE_nonneg _)

/-- Exact stochastic-side-information mutual-information budget. No assumption
that the auxiliary vector is deterministic from the original sample. -/
theorem nativeInfo_total {n:ℕ} (P:Law Ω) (bits:Ω→Fin n→Bool) (d:Ω→D):
    (∑ i:Fin n,nativeInfo P bits d i)=H (push P d)-condH P d bits := by
  unfold nativeInfo
  rw [Finset.sum_sub_distrib,←H_native_chain n P bits,←condH_native_chain n P bits d,
    condH_sym_information]

#print axioms condH_native_chain
#print axioms nativeInfo_total
end FranklEntropy
