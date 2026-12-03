module
public import FinitePositiveCovariance
public import FiniteIidWick
public import Mathlib.LinearAlgebra.Multilinear.Basic

@[expose] public section
open Finset Matrix Complex PPTBoundary
open scoped BigOperators ComplexConjugate
namespace SchmidtCollar
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option maxHeartbeats 1100000
variable {I K:Type*}[Fintype I][DecidableEq I][Fintype K][DecidableEq K]

def varMono (a:I→Fin 3)(x:I→NoiseΩ):ℂ:=∏i,noise (x i)^(a i).val
def varDegree (a:I→Fin 3):ℕ:=∑i,(a i).val

/-- Finite homogeneous holomorphic vector polynomial, with individual
variable exponents bounded by two. The coefficient array is literal. -/
def HoloPoly (d:ℕ)(z:(I→NoiseΩ)→K→ℂ):Prop:=
  ∃c:(I→Fin 3)→K→ℂ,(∀a,c a≠0→varDegree a=d) ∧
    ∀x,z x=∑a,varMono a x •c a

theorem holo_of_terms {T:Type*}[Fintype T]
    (d:ℕ)(a:T→I→Fin 3)(v:T→K→ℂ)
    (hd:∀t,v t≠0→varDegree (a t)=d):
    HoloPoly d (fun x=>∑t,varMono (a t) x •v t):=by
  let c(b:I→Fin 3):K→ℂ:=∑t,if a t=b then v t else 0
  refine ⟨c,?_,?_⟩
  · intro b hb
    by_contra! h
    apply hb
    unfold c
    apply sum_eq_zero
    intro t _
    by_cases e:a t=b
    · rw [ite_eq_left e]
      by_contra! h'
      exact h (e ▸ hd t h')
    · simp [e]
  · intro x
    unfold c
    simp_rw [smul_sum]
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro t _
    simp only [smul_ite,smul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]

def slotCount {n:ℕ}(s:Fin n→I)(i:I):ℕ:=∑j,if s j=i then 1 else 0
def slotExponent {n:ℕ}(s:Fin n→I)(h:∀i,slotCount s i≤2)(i:I):Fin 3:=
  ⟨slotCount s i,by have e:=h i;omega⟩

theorem slotExponent_degree {n:ℕ}(s:Fin n→I)(h:∀i,slotCount s i≤2):
    varDegree (slotExponent s h)=n:=by
  unfold varDegree slotExponent slotCount
  rw [Finset.sum_comm]
  simp

theorem slotExponent_mono {n:ℕ}(s:Fin n→I)(h:∀i,slotCount s i≤2)(x:I→NoiseΩ):
    varMono (slotExponent s h) x=∏j,noise (x (s j)):=by
  unfold varMono slotExponent slotCount
  simp_rw [←Finset.prod_pow_eq_pow_sum]
  rw [Finset.prod_comm]
  apply prod_congr rfl
  intro j _
  rw [Finset.prod_eq_single (s j)]
  · simp
  · intro i _ hi
    simp [Ne.symm hi]
  · simp

theorem covariance_full_moment {d:ℕ}{z:(I→NoiseΩ)→K→ℂ}(hz:HoloPoly d z)
    (H:Matrix K K ℂ)(hh:H.IsHermitian)(hp:∀x,0≤(ses H (z x) (z x)).re):
    (1/4:ℝ)^(2*d)*(H*covariance z*H*covariance z).trace.re≤
      (52:ℝ)^(4*d)*((H*covariance z).trace.re)^2:=by
  obtain ⟨c,hc,he⟩:=hz
  let n:=Fintype.card I
  let e:I≃Fin n:=Fintype.equivFin I
  let ex:(I→Fin 3)≃HoloExponent n:=Equiv.arrowCongr e (Equiv.refl _)
  let sx:(I→NoiseΩ)≃SampleTuple n:=Equiv.arrowCongr e (Equiv.refl _)
  let c'(a:HoloExponent n):K→ℂ:=c (ex.symm a)
  have dg(a:I→Fin 3):varDegree a=holoDegree (ex a):=by
    unfold varDegree holoDegree
    apply Fintype.sum_equiv e
    intro i
    change (a i).val=(a (e.symm (e i))).val
    rw [Equiv.symm_apply_apply]
  have hc'(a:HoloExponent n)(h:c' a≠0):holoDegree a=d:=by
    have eq:=dg (ex.symm a)
    rw [Equiv.apply_symm_apply] at eq
    exact eq.symm.trans (hc _ h)
  have mo(a:I→Fin 3)(x:I→NoiseΩ):varMono a x=holoMono (ex a) (sx x):=by
    unfold varMono holoMono
    apply Fintype.prod_equiv e
    intro i
    change noise (x i)^(a i).val=noise (x (e.symm (e i)))^(a (e.symm (e i))).val
    rw [Equiv.symm_apply_apply]
  have ze(x:SampleTuple n):holoEval c' x=z (sx.symm x):=by
    rw [he]
    unfold holoEval
    symm
    apply Fintype.sum_equiv ex
    intro a
    rw [mo,Equiv.apply_symm_apply]
    simp [c']
  have cv:covariance (holoEval c')=covariance z:=by
    ext i j
    unfold covariance
    symm
    apply Fintype.expect_equiv sx
    intro x
    rw [ze,Equiv.symm_apply_apply]
  have h:=finite_positive_covariance n d c' hc' H hh (fun x=>by rw [ze];exact hp _)
  rwa [cv] at h

variable {J L:Type*}[Fintype J][DecidableEq J][Fintype L][DecidableEq L]

/-- Multilinear composition on disjoint independent variable blocks
preserves the individual exponent bound and adds homogeneous degrees. -/
theorem holo_multilinear (F:MultilinearMap (RingHom.id ℂ) (fun _ :J=>K→ℂ) (L→ℂ))
    (d:J→ℕ)(z:J→(I→NoiseΩ)→K→ℂ)(h:∀j,HoloPoly (d j) (z j)):
    HoloPoly (∑j,d j) (fun x:(J×I)→NoiseΩ=>F (fun j=>z j (fun i=>x (j,i)))):=by
  choose c hc he using h
  let a (r:J→I→Fin 3):J×I→Fin 3:=fun p=>r p.1 p.2
  let v(r:J→I→Fin 3):L→ℂ:=F (fun j=>c j (r j))
  have deg(r:J→I→Fin 3)(hr:v r≠0):varDegree (a r)=∑j,d j:=by
    have nz(j:J):c j (r j)≠0:=by
      intro e
      apply hr
      exact F.map_coord_zero j e
    unfold varDegree a
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro j _
    exact hc j (r j) (nz j)
  have eq(x:(J×I)→NoiseΩ):
      F (fun j=>z j (fun i=>x (j,i)))=∑r,varMono (a r) x •v r:=by
    simp_rw [he]
    rw [MultilinearMap.map_sum]
    apply sum_congr rfl
    intro r _
    rw [MultilinearMap.map_smul_univ]
    simp only [RingHom.id_apply]
    unfold varMono a v
    rw [Fintype.prod_prod_type]
  have t:=holo_of_terms (∑j,d j) a v deg
  obtain ⟨c',hc',he'⟩:=t
  exact ⟨c',hc',fun x=>(eq x).trans (he' x)⟩

#print axioms holo_of_terms
#print axioms slotExponent_degree
#print axioms covariance_full_moment
#print axioms holo_multilinear
end
end SchmidtCollar
