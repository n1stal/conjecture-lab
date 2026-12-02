module
public import MomentSecondVariation

@[expose] public section
namespace WangMomentSharp
open Set Finset Polynomial
noncomputable section
set_option linter.unusedSectionVars false
variable {I:Type*} [Fintype I] [DecidableEq I]
variable {k:ℕ} {τ:I} {x:I→ℝ}

def momentSlope (c:ℝ)(h:ℝ[X])(r:ℝ):ℝ:=2*c*(1-2*r*h.derivative.eval (r^2))

def TangentHessian (k:ℕ)(τ:I)(x:I→ℝ)(h:ℝ[X]):Prop:=
  ∀v:I→ℝ,freeTangent x v→(∀j:Fin k,∑i,x i^(2*j.val+2)*v i=0)→
    2*(v τ)^2≤∑i,momentSlope (momentObjective τ x) h (x i)*(v i)^2

theorem tangent_split_stability {h:ℝ[X]}(hH:TangentHessian k τ x h)
    (i j:I)(hij:i≠j)(hi:i≠τ)(hj:j≠τ)(hxi:-1<x i)(hxj:-1<x j)
    (he:x i=x j):
    0≤momentSlope (momentObjective τ x) h (x i):=by
  classical
  let v:I→ℝ:=Pi.single i 1-Pi.single j 1
  have hmin:freeTangent x v:=by
    intro l hl
    have hli:l≠i:=by intro h;subst l;linarith
    have hlj:l≠j:=by intro h;subst l;linarith
    simp [v,Pi.single_eq_of_ne hli,Pi.single_eq_of_ne hlj]
  have hsum (f:I→ℝ):∑l,f l*v l=f i-f j:=by
    unfold v
    simp only [Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]
    simp [Pi.single_apply]
  have hm(l:Fin k):∑e,x e^(2*l.val+2)*v e=0:=by rw [hsum,he,sub_self]
  have H:=hH v hmin hm
  have hvτ:v τ=0:=by simp [v,Pi.single_eq_of_ne (Ne.symm hi),Pi.single_eq_of_ne (Ne.symm hj)]
  have hsq(l:I):(v l)^2=(if l=i then 1 else 0)+(if l=j then 1 else 0):=by
    by_cases hli:l=i
    · subst l
      simp [v,hij]
    · by_cases hlj:l=j
      · subst l
        simp [v,hij.symm]
      · simp [v,hli,hlj]
  rw [hvτ] at H
  simp_rw [hsq,mul_add] at H
  rw [Finset.sum_add_distrib] at H
  simp_rw [mul_ite,mul_one,mul_zero] at H
  simp only [Finset.sum_ite_eq'] at H
  simp [he] at H
  simpa [he] using H

structure MomentOptConditions (k:ℕ)(τ:I)(x:I→ℝ)(h:ℝ[X]):Prop where
  stationarity:MomentStationaryData k τ x h
  hessian:TangentHessian k τ x h
  splitting:∀i j:I,i≠j→i≠τ→j≠τ→-1<x i→-1<x j→x i=x j→
     0≤momentSlope (momentObjective τ x) h (x i)

/-- Complete actual optimizer conditions of Wang Lemma 3.2, including
the genuine tangent-constrained second variation and two-copy splitting. -/
theorem optimizer_conditions (hx:MomentOptimizer k τ x)(hc:0<momentObjective τ x):
    ∃h:ℝ[X],MomentOptConditions k τ x h:=by
  obtain ⟨lam,hlam⟩:=exists_momentMultipliers hx hc
  let h:=multiplierPoly lam (momentObjective τ x)
  have H:MomentStationaryData k τ x h:=multiplier_stationaryData hx hc lam hlam
  have HH:TangentHessian k τ x h:=by
    intro v hv hm
    exact optimizer_hessian hx hc lam H v hv hm
  exact ⟨h,⟨H,HH,tangent_split_stability HH⟩⟩

#print axioms optimizer_conditions
end
end WangMomentSharp
