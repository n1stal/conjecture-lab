import EntropyPushWF
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
namespace FranklEntropy
attribute [local instance] Classical.propDecidable

variable {A B C Ω : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype Ω]

def CE (P:Law (B×A)) : ℝ := ∑ b,(leftMarg P).mass b*Hmass (condMass P b)

theorem CE_nonneg (P:Law (B×A)) :0≤CE P :=
  Finset.sum_nonneg (fun b _=>mul_nonneg ((leftMarg P).nonneg b)
    (Finset.sum_nonneg (fun a _=>Real.negMulLog_nonneg (cond_nonneg P b a) (cond_le_one P b a))))

theorem CE_eq_sub (P:Law (B×A)) : CE P=H P-H (leftMarg P) := by
  have h:=H_chain P
  change H P=H (leftMarg P)+CE P at h
  linarith

def coarsen (P:Law (B×A)) (f:B→C) : Law (C×A) :=
  push P (fun ba=>(f ba.1,ba.2))

theorem coarsen_mass (P:Law (B×A)) (f:B→C) (c:C) (a:A) :
    (coarsen P f).mass (c,a)= ∑ b, if f b=c then P.mass (b,a) else 0 := by
  classical
  unfold coarsen
  simp only [push_mass,pushMass]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro b _
  by_cases h:f b=c
  · simp [Prod.mk.injEq,h]
  · simp [Prod.mk.injEq,h]

theorem coarsen_marg (P:Law (B×A)) (f:B→C) :
    leftMarg (coarsen P f)=push (leftMarg P) f := by
  rw [leftMarg_eq_push, coarsen, push_comp, leftMarg_eq_push, push_comp]
  rfl

theorem coarsen_marg_mass (P:Law (B×A)) (f:B→C) (c:C) :
    (leftMarg (coarsen P f)).mass c =
      ∑ b, if f b=c then (leftMarg P).mass b else 0 := by
  classical
  rw [coarsen_marg]
  rfl

def fiberMass (P:Law (B×A)) (f:B→C) (c:C) (b:B) : ℝ := by
  classical
  exact if f b=c then (leftMarg P).mass b else 0

def fiberWeight (P:Law (B×A)) (f:B→C) (c:C) (b:B) : ℝ :=
  fiberMass P f c b/(leftMarg (coarsen P f)).mass c

theorem fiber_nonneg (P:Law (B×A)) (f:B→C) (c:C) (b:B) :
    0≤fiberMass P f c b := by
  unfold fiberMass
  split <;> simp [(leftMarg P).nonneg]

theorem fiber_sum (P:Law (B×A)) (f:B→C) (c:C) :
    (∑ b,fiberMass P f c b)=(leftMarg (coarsen P f)).mass c := by
  rw [coarsen_marg_mass]
  rfl

theorem fiber_weight_nonneg (P:Law (B×A)) (f:B→C) (c:C) (b:B) :
    0≤fiberWeight P f c b :=
  div_nonneg (fiber_nonneg P f c b) ((leftMarg (coarsen P f)).nonneg c)

theorem fiber_weight_total (P:Law (B×A)) (f:B→C) (c:C)
    (hc:(leftMarg (coarsen P f)).mass c≠0) :
    ∑ b,fiberWeight P f c b=1 := by
  unfold fiberWeight
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul,fiber_sum]
  exact mul_inv_cancel₀ hc

theorem fiber_factor (P:Law (B×A)) (f:B→C) (c:C) (b:B) :
    (leftMarg (coarsen P f)).mass c*fiberWeight P f c b=fiberMass P f c b := by
  unfold fiberWeight
  by_cases hc:(leftMarg (coarsen P f)).mass c=0
  · have hle:fiberMass P f c b≤(leftMarg (coarsen P f)).mass c := by
      rw [←fiber_sum]
      exact Finset.single_le_sum (fun j _=>fiber_nonneg P f c j) (Finset.mem_univ _)
    have hz:fiberMass P f c b=0:=le_antisymm (hle.trans hc.le) (fiber_nonneg P f c b)
    simp [hc,hz]
  · field_simp

theorem cond_coarsen_mix (P:Law (B×A)) (f:B→C) (c:C) (a:A) :
    condMass (coarsen P f) c a = ∑ b,fiberWeight P f c b*condMass P b a := by
  classical
  unfold fiberWeight
  simp_rw [div_eq_mul_inv]
  calc
    condMass (coarsen P f) c a =
        (∑ b,if f b=c then P.mass (b,a) else 0) * ((leftMarg (coarsen P f)).mass c)⁻¹ := by
          rw [condMass,coarsen_mass,div_eq_mul_inv]
    _ = ∑ b, (if f b=c then P.mass (b,a) else 0)*((leftMarg (coarsen P f)).mass c)⁻¹ := by
      rw [Finset.sum_mul]
    _ = ∑ b,fiberMass P f c b*((leftMarg (coarsen P f)).mass c)⁻¹*condMass P b a := by
      apply Finset.sum_congr rfl
      intro b _
      by_cases hb:f b=c
      · simp only [hb,ite_true,fiberMass]
        rw [cond_factor P b a]
        ring
      · simp [fiberMass,hb]

/-- Conditional entropy is concave in a finite mixture of histories. -/
theorem cond_coarsen_Hmass (P:Law (B×A)) (f:B→C) (c:C)
    (hc:(leftMarg (coarsen P f)).mass c≠0) :
    (∑ b,fiberWeight P f c b*Hmass (condMass P b))≤Hmass (condMass (coarsen P f) c) := by
  unfold Hmass
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro a _
  have hj:=Real.concaveOn_negMulLog.le_map_sum
    (t:=Finset.univ) (w:=fiberWeight P f c) (p:=fun b=>condMass P b a)
    (fun b _=>fiber_weight_nonneg P f c b) (fiber_weight_total P f c hc)
    (fun b _=>cond_nonneg P b a)
  simpa only [smul_eq_mul,←cond_coarsen_mix P f c a] using hj

/-- Conditioning on a finer variable does not increase Shannon conditional entropy. -/
theorem CE_coarsen_ge (P:Law (B×A)) (f:B→C) : CE P≤CE (coarsen P f) := by
  classical
  have hrow (c:C):
      ∑ b,fiberMass P f c b*Hmass (condMass P b)
        ≤ (leftMarg (coarsen P f)).mass c*Hmass (condMass (coarsen P f) c) := by
    have he:(∑ b,fiberMass P f c b*Hmass (condMass P b))=
        (leftMarg (coarsen P f)).mass c*
          ∑ b,fiberWeight P f c b*Hmass (condMass P b) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      rw [←mul_assoc,fiber_factor]
    rw [he]
    by_cases hc:(leftMarg (coarsen P f)).mass c=0
    · simp [hc]
    · exact mul_le_mul_of_nonneg_left (cond_coarsen_Hmass P f c hc) ((leftMarg _).nonneg _)
  calc
    CE P=∑ c,∑ b,fiberMass P f c b*Hmass (condMass P b) := by
      unfold CE
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b _
      simp [fiberMass]
    _ ≤ CE (coarsen P f) := Finset.sum_le_sum (fun c _=>hrow c)

def joint (P:Law Ω) (x:Ω→A) (y:Ω→B) : Law (B×A) :=
  push P (fun z=>(y z,x z))

def condH (P:Law Ω) (x:Ω→A) (y:Ω→B) : ℝ := CE (joint P x y)

theorem joint_left (P:Law Ω) (x:Ω→A) (y:Ω→B) :
    leftMarg (joint P x y)=push P y := by
  rw [leftMarg_eq_push, joint, push_comp]
  rfl

theorem condH_eq_sub (P:Law Ω) (x:Ω→A) (y:Ω→B) :
    condH P x y=H (joint P x y)-H (push P y) := by
  rw [condH,CE_eq_sub,joint_left]

theorem joint_coarsen (P:Law Ω) (x:Ω→A) (y:Ω→B) (f:B→C) :
    joint P x (f∘y)=coarsen (joint P x y) f := by
  unfold joint coarsen
  rw [push_comp]
  rfl

theorem condH_reduce (P:Law Ω) (x:Ω→A) (y:Ω→B) (f:B→C) :
    condH P x y≤condH P x (f∘y) := by
  rw [condH,condH,joint_coarsen]
  exact CE_coarsen_ge _ _

theorem H_binary_condMass (P:Law (B×Bool)) (b:B)
    (hb:(leftMarg P).mass b≠0) :
    Hmass (condMass P b)=Real.binEntropy (condMass P b false) := by
  let Q:Law Bool:=⟨condMass P b,cond_nonneg P b,cond_total P b hb⟩
  exact H_bool Q

theorem CE_bool (P:Law (B×Bool)) :
    CE P=∑ b,(leftMarg P).mass b*Real.binEntropy (condMass P b false) := by
  unfold CE
  apply Finset.sum_congr rfl
  intro b _
  by_cases hb:(leftMarg P).mass b=0
  · simp [hb]
  · rw [H_binary_condMass P b hb]

theorem native_conditional_entropy (P:Law Ω) (x:Ω→Bool) (y:Ω→B) :
    condH P x y =
      ∑ b,(push P y).mass b*Real.binEntropy (condMass (joint P x y) b false) := by
  rw [condH,CE_bool,joint_left]

#print axioms CE_coarsen_ge
#print axioms condH_reduce
#print axioms native_conditional_entropy
end FranklEntropy
