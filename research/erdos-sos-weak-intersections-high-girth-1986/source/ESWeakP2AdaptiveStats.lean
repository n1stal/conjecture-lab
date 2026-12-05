module
public import ESWeakP2AdaptiveSetup

@[expose] public section
namespace ErdosSos1986.P2
open Finset
open scoped BigOperators Pointwise Classical

structure PlanStats {n:ℕ} (C:ℚ) (f:Bits n→ℚ) : Prop where
  probs : ∀x i,0≤(makePlan C n f x).p i ∧ (makePlan C n f x).p i≤1
  drift_nonneg : ∀x,0≤drift C f x
  centered : mean (fun x=>result C f x-drift C f x)=mean f
  budget_mean : mean (budget C f)=C*mean (drift C f)/2
  variance : mean (fun x=>(result C f x-drift C f x-mean f)^2) ≤ mean (drift C f)/C

theorem plan_stats {C:ℚ} (hC:0<C) (hC':C≤1) :
    ∀ {n:ℕ} (f:Bits n→ℚ), (∀x,0≤f x∧f x≤1) → PlanStats C f := by
  intro n
  induction n with
  | zero =>
    intro f hf
    have hres : ∀x:Bits 0,result C f x=f x := by
      intro x
      have hz : ∀y:Bits 0,y=0:=fun y=>Subsingleton.elim _ _
      simp [result,noiseEval,noiseMass,hz]
    have hdr : ∀x:Bits 0,drift C f x=0 := by intro x; rfl
    have hbu : ∀x:Bits 0,budget C f x=0 := by intro x; simp [budget]
    have hmf : ∀x:Bits 0,mean f=f x := by
      intro x
      have he : f=(fun _=>f x):=by funext y; rw [Subsingleton.elim y x]
      rw [he,mean_const]
    have hbu' : budget C f = (fun _=>0) := funext hbu
    have hdr' : drift C f = (fun _=>0) := funext hdr
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro x i
      exact Fin.elim0 i
    · simp [hdr]
    · simp [hres,hdr]
    · simp [hbu',hdr',mean_const]
    · have hv:(fun x:Bits 0=>(result C f x-drift C f x-mean f)^2)=(fun _=>0):=by
        funext x
        rw [hres,hdr,hmf x]
        ring
      rw [hv,mean_const]
      simp [hdr',mean_const]
  | succ n ih =>
    intro f hf
    have hCb : 0≤C∧C≤1:=⟨hC.le,hC'⟩
    let F : ZMod 2 → Bits n→ℚ := mixSlice C f
    have st (b:ZMod 2) : PlanStats C (F b):=ih (F b) (mixSlice_bounds hCb hf b)
    let O := oscillation f
    have hplan (b:ZMod 2)(z:Bits n) :
        makePlan C (n+1) f (Fin.cons b z) =
        ⟨Fin.cons (flipProb C f b) (makePlan C n (F b) z).p,
          C*O^2+(makePlan C n (F b) z).drift⟩ := by
      simp [makePlan,F,O]
    have hr (b:ZMod 2)(z:Bits n) :
        result C f (Fin.cons b z)=result C (F b) z := result_cons C f b z
    have hd (b:ZMod 2)(z:Bits n) :
        drift C f (Fin.cons b z)=C*O^2+drift C (F b) z := drift_cons C f b z
    have hb (b:ZMod 2)(z:Bits n) :
        budget C f (Fin.cons b z)=flipProb C f b^2+budget C (F b) z :=
      budget_cons C f b z
    have hDm : mean (drift C f)=C*O^2+(mean (drift C (F 0))+mean (drift C (F 1)))/2 := by
      rw [mean_split]
      simp only [hd,mean_add,mean_const]
      ring
    have hbranch : (mean (F 0)+mean (F 1))/2=mean f+C*O^2:=branch_mean_sum C f
    have hbudgets :
        (flipProb C f 0^2+flipProb C f 1^2)/2=C^2*O^2/2:=branch_budget_sum C f
    have hcenter (b:ZMod 2) :
        mean (fun z=>result C (F b) z-drift C (F b) z-mean (F b))=0 := by
      rw [mean_sub,(st b).centered,mean_const,sub_self]
    have hbranchVar (b:ZMod 2) :
        mean (fun z:Bits n=>(result C f (Fin.cons b z)-drift C f (Fin.cons b z)-mean f)^2)
            ≤ mean (drift C (F b))/C+O^2 := by
      let Z : Bits n→ℚ := fun z=>result C (F b) z-drift C (F b) z-mean (F b)
      let c : ℚ := mean (F b)-mean f-C*O^2
      have hfun :
          (fun z:Bits n=>(result C f (Fin.cons b z)-drift C f (Fin.cons b z)-mean f)^2)
          = (fun z=>(Z z+c)^2) := by
        funext z
        rw [hr,hd]
        dsimp [Z,c]
        ring
      rw [hfun,mean_sq_shift]
      have hzero:mean Z=0:=hcenter b
      rw [hzero]
      simp only [mul_zero,add_zero]
      have hv : mean (fun z=>(Z z)^2)≤mean (drift C (F b))/C := (st b).variance
      have hc : c^2≤O^2:=branch_shift_sq hCb hf b
      linarith
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro x i
      have hx:Fin.cons (x 0) (Fin.tail x)=x:=Fin.cons_self_tail x
      rw [←hx,hplan]
      cases i using Fin.cases with
      | zero => exact flipProb_bounds hCb hf (x 0)
      | succ i => exact (st (x 0)).probs (Fin.tail x) i
    · intro x
      have hx:Fin.cons (x 0) (Fin.tail x)=x:=Fin.cons_self_tail x
      rw [←hx,hd]
      exact add_nonneg (by positivity) ((st (x 0)).drift_nonneg (Fin.tail x))
    · rw [mean_split]
      simp only [hr,hd]
      have hg (b:ZMod 2) :
          mean (fun z=>result C (F b) z-(C*O^2+drift C (F b) z))
            =mean (F b)-C*O^2 := by
        have he:(fun z:Bits n=>result C (F b) z-(C*O^2+drift C (F b) z))
            =(fun z=> (result C (F b) z-drift C (F b) z)-C*O^2):=by
          funext z; ring
        rw [he,mean_sub,(st b).centered,mean_const]
      rw [hg,hg]
      linarith
    · rw [mean_split,hDm]
      simp only [hb,mean_add,mean_const,(st 0).budget_mean,(st 1).budget_mean]
      linarith [hbudgets]
    · rw [mean_split,hDm]
      have h0:=hbranchVar 0
      have h1:=hbranchVar 1
      calc
        _ ≤ ((mean (drift C (F 0))/C+O^2)+(mean (drift C (F 1))/C+O^2))/2 :=
          div_le_div_of_nonneg_right (add_le_add h0 h1) (by norm_num)
        _ = _ := by field_simp; ring

theorem result_bounds {n:ℕ} {C:ℚ} (hC:0<C) (hC':C≤1)
    {f:Bits n→ℚ}(hf:∀x,0≤f x∧f x≤1)(x:Bits n) :
    0≤result C f x∧result C f x≤1 := noiseEval_bounds
      ((plan_stats hC hC' f hf).probs x) hf x

theorem drift_mean_eq {n:ℕ}{C:ℚ}(hC:0<C)(hC':C≤1)
    {f:Bits n→ℚ}(hf:∀x,0≤f x∧f x≤1):
    mean (result C f)-mean f=mean (drift C f) := by
  have h:mean (result C f)-mean (drift C f)=mean f:=by
    rw [←mean_sub]
    exact (plan_stats hC hC' f hf).centered
  linarith

end ErdosSos1986.P2
