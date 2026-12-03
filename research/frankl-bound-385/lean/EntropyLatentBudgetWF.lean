import EntropyLatentInfoWF
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
namespace FranklEntropy
attribute [local instance] Classical.propDecidable
variable {Ω A B T:Type*} [Fintype Ω] [Fintype A] [Fintype B] [Fintype T]

theorem condH_push_factors (P:Law Ω) (f:Ω→T) (x:T→A) (u:T→B):
    condH (push P f) x u=condH P (x∘f) (u∘f) := by
  unfold condH joint
  rw [push_comp]
  rfl

theorem latent_base_condH {n:ℕ} (P:Law (Fin n→Bool)) (M:Fin n→StatusMap) (i:Fin n):
    condH (latentJoint P M) (bit Prod.fst i) (history Prod.fst i)=nativeH P i := by
  have h:push (latentJoint P M) Prod.fst=P:=by
    rw [←leftMarg_eq_push,latentJoint_left]
  have hh:= condH_push_factors (latentJoint P M) Prod.fst (bit id i) (history id i)
  rw [h] at hh
  rw [condH_native] at hh
  exact hh.symm

def latentE {n:ℕ} (P:Law (Fin n→Bool)) (M:Fin n→StatusMap) (i:Fin n):ℝ :=
  ∑ u,(histLaw P id i).mass u*Real.binEntropy ((M i).pi (native P id i u))

def latentL {n:ℕ} (P:Law (Fin n→Bool)) (M:Fin n→StatusMap) (i:Fin n):ℝ :=
  nativeH P i-∑ u,(histLaw P id i).mass u*(M i).pi (native P id i u)*
    Real.binEntropy (native P id i u / (M i).pi (native P id i u))

def latentI {n:ℕ} (P:Law (Fin n→Bool)) (M:Fin n→StatusMap) (i:Fin n):ℝ :=
  nativeInfo (latentJoint P M) Prod.fst Prod.snd i

def latentIg {n:ℕ} (P:Law (Fin n→Bool)) (M:Fin n→StatusMap):ℝ :=
  ∑ i:Fin n,(latentI P M i-latentL P M i)

theorem latentL_local_info {n:ℕ} (P:Law (Fin n→Bool)) (M:Fin n→StatusMap) (i:Fin n):
    latentL P M i =
      condH (latentJoint P M) (bit Prod.fst i) (history Prod.fst i)-
      condH (latentJoint P M) (bit Prod.fst i) (fun xd=>(history Prod.fst i xd,xd.2 i)) := by
  unfold latentL
  rw [latent_base_condH]
  congr 1
  exact (latent_bit_given_label_entropy P M i).symm

theorem latentL_le_latentI {n:ℕ} (P:Law (Fin n→Bool)) (M:Fin n→StatusMap) (i:Fin n):
    latentL P M i≤latentI P M i:=by
  rw [latentL_local_info,latentI,nativeInfo]
  apply sub_le_sub_left
  let f: (Fin n→Bool)×(Fin i.val→Bool) → (Fin i.val→Bool)×Bool := fun z=>(z.2,z.1 i)
  exact condH_reduce (latentJoint P M) (bit Prod.fst i)
    (fun xd=>(xd.2,history Prod.fst i xd)) f

theorem latentIg_nonneg {n:ℕ} (P:Law (Fin n→Bool)) (M:Fin n→StatusMap):
    0≤latentIg P M:=by
  unfold latentIg
  apply Finset.sum_nonneg
  intro i _
  exact sub_nonneg.mpr (latentL_le_latentI P M i)

theorem latent_intrinsic_scalar {n:ℕ} (P:Law (Fin n→Bool)) (M:Fin n→StatusMap):
    condH (latentJoint P M) Prod.snd Prod.fst=∑ i:Fin n,(latentE P M i-latentL P M i):=by
  rw [latent_intrinsic_entropy]
  apply Finset.sum_congr rfl
  intro i _
  rw [←latent_label_given_bit_history,latentL_local_info]
  have hh:=conditional_info_sym (latentJoint P M) (bit Prod.fst i) (fun xd=>xd.2 i) (history Prod.fst i)
  have he:latentE P M i=condH (latentJoint P M) (fun xd=>xd.2 i) (history Prod.fst i):=
    (latent_label_cond_entropy P M i).symm
  rw [he]
  change condH (latentJoint P M) (fun xd=>xd.2 i) (fun xd=>(history Prod.fst i xd,bit Prod.fst i xd)) =
    condH (latentJoint P M) (fun xd=>xd.2 i) (history Prod.fst i) -
      (condH (latentJoint P M) (bit Prod.fst i) (history Prod.fst i) -
        condH (latentJoint P M) (bit Prod.fst i) (fun xd=>(history Prod.fst i xd,xd.2 i)))
  linarith

/-- Exact global latent information budget: the status entropy equals the
average local status entropy plus nonnegative additional information. -/
theorem latent_H_eq_budget {n:ℕ} (P:Law (Fin n→Bool)) (M:Fin n→StatusMap):
    H (push (latentJoint P M) Prod.snd)=latentIg P M+(∑ i:Fin n,latentE P M i):=by
  have hi:=nativeInfo_total (latentJoint P M) Prod.fst Prod.snd
  have hL:=latent_intrinsic_scalar P M
  unfold latentIg
  simp only [latentI,Finset.sum_sub_distrib] at *
  linarith

#print axioms latentL_le_latentI
#print axioms latentIg_nonneg
#print axioms latent_intrinsic_scalar
#print axioms latent_H_eq_budget
end FranklEntropy
