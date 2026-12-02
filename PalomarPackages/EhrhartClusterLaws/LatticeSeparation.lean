module
public import Mathlib.LinearAlgebra.FreeModule.PID
public import DualLimit
public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
@[expose] public section
open Finset Set Module
namespace EhrhartCluster
/-- Each failure of integer divisibility is detected by a circle character. -/
theorem circle_separates_dvd (a z:ℤ)(bad:¬a∣z):
    ∃t:UnitAddCircle,a • t=0 ∧ z • t≠0:=by
  have aux(q:ℤ)(hq:q≠0)(ha:q∣a)(hz:¬q∣z):
      ∃t:UnitAddCircle,a • t=0 ∧ z • t≠0:=by
    let t:UnitAddCircle:=((1/(q:ℝ):ℝ):UnitAddCircle)
    have test(b:ℤ):b • t=0 ↔ q∣b:=by
      change b • (((1/(q:ℝ)):ℝ):AddCircle (1:ℝ))=0 ↔ q∣b
      rw [←AddCircle.coe_zsmul,AddCircle.coe_eq_zero_iff]
      simp only [zsmul_eq_mul,mul_one,mul_one_div]
      constructor
      · rintro ⟨j,hj⟩
        refine ⟨j,?_⟩
        have hreal:= (eq_div_iff (by exact_mod_cast hq)).mp hj
        exact_mod_cast (show (b:ℝ)=(q:ℝ)*(j:ℝ) by linarith only [hreal, mul_comm (j:ℝ) (q:ℝ)])
      · rintro ⟨j,rfl⟩
        refine ⟨j,?_⟩
        push_cast
        field_simp [show (q:ℝ)≠0 by exact_mod_cast hq]
    exact ⟨t,(test a).mpr ha,fun e=>hz ((test z).mp e)⟩
  by_cases h:a=0
  · subst a
    have hn:z≠0:=by simpa using bad
    apply aux (2*z) (mul_ne_zero (by decide) hn) (dvd_zero _)
    rintro ⟨j,hj⟩
    have eq:z*(1-2*j)=0:=by nlinarith only [hj]
    have e:1-2*j=0:=(mul_eq_zero.mp eq).resolve_left hn
    omega
  · exact aux a h (dvd_refl _) bad

variable {ι:Type*} [Fintype ι]
/-- The actual double-annihilator property for every integer subgroup, including
lower rank and nonprimitive ones. No assumption of duality or saturation. -/
theorem integer_lattice_separation (N:Submodule ℤ (ι→ℤ)) (w:ι→ℤ)(bad:w∉N):
    ∃x:UnitAddTorus ι,(∀v∈N,∑i,v i • x i=0)∧∑i,w i • x i≠0:=by
  classical
  obtain ⟨r,s⟩:=N.smithNormalForm (Pi.basisFun ℤ ι)
  obtain ⟨j,hj⟩:∃j:ι,s.bM.repr w j • s.bM j∉N:=by
    by_contra! h
    apply bad
    rw [←s.bM.sum_repr w]
    exact N.sum_mem fun i _=>h i
  have ex:∃t:UnitAddCircle,(∀v∈N,(s.bM.coord j v) • t=0)∧
      (s.bM.coord j w) • t≠0:=by
    by_cases h:j∈range s.f
    · obtain ⟨i,rfl⟩:=h
      have nd:¬s.a i∣s.bM.coord (s.f i) w:=by
        rintro ⟨k,hk⟩
        apply hj
        change (s.bM.coord (s.f i) w) • s.bM (s.f i)∈N
        rw [hk,mul_comm, mul_smul, ←s.snf]
        exact N.smul_mem k (s.bN i).property
      obtain ⟨t,ta,tw⟩:=circle_separates_dvd _ _ nd
      refine ⟨t,?_,tw⟩
      intro v hv
      have eq:=s.repr_apply_embedding_eq_repr_smul (m:=⟨v,hv⟩) (i:=i)
      change s.bM.repr v (s.f i) • t=0
      rw [eq,map_smul,Finsupp.smul_apply,smul_eq_mul,mul_comm,mul_smul,ta,smul_zero]
    · have nd:¬(0:ℤ)∣s.bM.coord j w:=by
        rintro ⟨k,hk⟩
        apply hj
        change s.bM.coord j w • s.bM j∈N
        simp [hk]
      obtain ⟨t,_,tw⟩:=circle_separates_dvd _ _ nd
      refine ⟨t,?_,tw⟩
      intro v hv
      change s.bM.repr v j • t=0
      rw [s.repr_eq_zero_of_notMem_range ⟨v,hv⟩ h,zero_smul]
  obtain ⟨t,hN,hw⟩:=ex
  let e:=Pi.basisFun ℤ ι
  let x:UnitAddTorus ι:=fun i=>s.bM.coord j (e i) • t
  have form(v:ι→ℤ):(∑i,v i • x i)=(s.bM.coord j v) • t:=by
    change (∑i,v i • (s.bM.coord j (e i) • t))=_
    simp_rw [←mul_smul]
    rw [←Finset.sum_smul]
    congr 1
    have hu:(∑i,v i • e i)=v:=by simpa [e] using e.sum_repr v
    have H:=congrArg (s.bM.coord j) hu
    simpa only [map_sum,map_smul,smul_eq_mul] using H
  exact ⟨x,fun v hv=>by rw [form,hN v hv],by rw [form];exact hw⟩
#print axioms integer_lattice_separation
end EhrhartCluster
