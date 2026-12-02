module
public import FMPPolyRing
public import FMPOrdered
public import Mathlib.LinearAlgebra.ExteriorAlgebra.OfAlternating
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
@[expose] public section
namespace FMPPolyExterior
open Polynomial FMPPolyRing FMPExterior
open scoped BigOperators Polynomial
noncomputable section

abbrev Vec (n:ℕ) := Fin n→ℚ
abbrev Ext (n:ℕ) := ExteriorAlgebra ℚ (Vec n)
abbrev PolyVec (n:ℕ) := Fin n→ℚ[X]

def wedge {n:ℕ} : Vec n→ₗ[ℚ]Ext n := ExteriorAlgebra.ι ℚ

def basisVec {n:ℕ} (i:Fin n) : Vec n := Pi.single i 1

def basisWedge {n:ℕ} (i:Fin n) : Ext n := wedge (basisVec i)

def evalVec {n:ℕ} (f:PolyVec n) (x:ℚ) : Vec n := fun i=>(f i).eval x

def coeffVec {n:ℕ} (f:PolyVec n) (k:ℕ) : Vec n := fun i=>(f i).coeff k

theorem basis_expansion {n:ℕ} (v:Vec n) : ∑ i:Fin n,v i • basisVec i=v := by
  classical
  ext j
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply,basisVec,Pi.single_apply,smul_eq_mul]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i hi hne
    simp [Ne.symm hne]
  · simp

theorem wedge_coords {n:ℕ} (v:Vec n) :
    wedge v = ∑ i:Fin n,algebraMap ℚ (Ext n) (v i)*basisWedge i := by
  have h:=congrArg (wedge (n:=n)) (basis_expansion v)
  rw [map_sum] at h
  rw [←h]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,Algebra.smul_def]
  rfl

theorem wedge_pair_coords {n:ℕ} (v w:Vec n) :
    wedge v*wedge w =
      ∑ i:Fin n,∑ j:Fin n,algebraMap ℚ (Ext n) (v i*w j)*(basisWedge i*basisWedge j) := by
  rw [wedge_coords v,wedge_coords w,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_mul]
  have hc : basisWedge i*algebraMap ℚ (Ext n) (w j)=algebraMap ℚ (Ext n) (w j)*basisWedge i :=
    (Algebra.commutes (w j) (basisWedge i)).symm
  rw [mul_assoc,←mul_assoc (basisWedge i),hc]
  noncomm_ring

def polyWedge {n:ℕ} (f:PolyVec n) : (Ext n)[X] :=
  ∑ i:Fin n,embed (f i)*C (basisWedge i)

theorem polyWedge_ev {n:ℕ} (f:PolyVec n) (x:ℚ) :
    ev x (polyWedge f)=wedge (evalVec f x) := by
  unfold polyWedge
  rw [map_sum,wedge_coords]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul,ev_embed,ev_C]
  rfl

theorem polyWedge_coeff {n:ℕ} (f:PolyVec n) (k:ℕ) :
    (polyWedge f).coeff k=wedge (coeffVec f k) := by
  unfold polyWedge
  rw [Polynomial.finsetSum_coeff,wedge_coords]
  apply Finset.sum_congr rfl
  intro i _
  rw [Polynomial.coeff_mul_C,embed_coeff]
  rfl

def sumVec {n:ℕ} (f:PolyVec n) : (Ext n)[X] :=
  polyWedge (fun i=>FMPAlgebra.sumPoly (f i))

def pairVec {n:ℕ} (f:PolyVec n) : (Ext n)[X] :=
  ∑ i:Fin n,∑ j:Fin n,
    embed (FMPAlgebra.sumPoly (f i*FMPAlgebra.sumPoly (f j)))*C (basisWedge i*basisWedge j)

def tailList {n:ℕ} (f:PolyVec n) (t:ℕ) : List (Ext n) :=
  ((List.range t).reverse).map (fun s : ℕ=>wedge (evalVec f (s:ℚ)))

theorem tailList_succ {n:ℕ} (f:PolyVec n) (t:ℕ) :
    tailList f (t+1)=wedge (evalVec f (t:ℚ))::tailList f t := by
  simp [tailList,List.range_succ]

theorem anti_wedges {n:ℕ} (vs:List (Vec n)) : Anti (vs.map wedge) := by
  constructor
  · intro x hx
    obtain ⟨v,hv,rfl⟩:=List.mem_map.mp hx
    exact ExteriorAlgebra.ι_sq_zero (R:=ℚ) v
  · intro x hx y hy
    obtain ⟨v,hv,rfl⟩:=List.mem_map.mp hx
    obtain ⟨w,hw,rfl⟩:=List.mem_map.mp hy
    exact eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap (R:=ℚ) v w)

theorem tailList_anti {n:ℕ} (f:PolyVec n) (t:ℕ) : Anti (tailList f t) := by
  unfold tailList
  change Anti (((List.range t).reverse).map (wedge ∘ fun s : ℕ=>evalVec f (s:ℚ)))
  rw [←List.map_map]
  exact anti_wedges _

theorem tailList_sum {n:ℕ} (f:PolyVec n) (t:ℕ) :
    (tailList f t).sum = wedge (fun i=>(FMPAlgebra.sumPoly (f i)).eval (t:ℚ)) := by
  induction t with
  | zero =>
    have h : (fun i:Fin n=>(FMPAlgebra.sumPoly (f i)).eval (0:ℚ))=0 := by
      ext i
      simpa using FMPAlgebra.sumPoly_eval (f i) 0
    simp only [Nat.cast_zero]
    rw [h,map_zero]
    rfl
  | succ t ih =>
    rw [tailList_succ,List.sum_cons,ih,←map_add]
    congr 1
    ext i
    change (f i).eval (t:ℚ)+(FMPAlgebra.sumPoly (f i)).eval (t:ℚ)=
      (FMPAlgebra.sumPoly (f i)).eval ((t+1:ℕ):ℚ)
    rw [FMPAlgebra.sumPoly_eval,FMPAlgebra.sumPoly_eval,Finset.sum_range_succ]
    abel

theorem sumVec_ev {n:ℕ} (f:PolyVec n) (t:ℕ) :
    ev (t:ℚ) (sumVec f)=(tailList f t).sum := by
  rw [sumVec,polyWedge_ev,tailList_sum]
  rfl

theorem pairSum_range {n:ℕ} (f:PolyVec n) (t:ℕ) :
    pairSum (tailList f t) =
      ∑ s∈Finset.range t,wedge (evalVec f (s:ℚ))*
        wedge (fun i=>(FMPAlgebra.sumPoly (f i)).eval (s:ℚ)) := by
  induction t with
  | zero => simp [tailList,pairSum]
  | succ t ih =>
    rw [tailList_succ,pairSum,tailList_sum,ih,Finset.sum_range_succ]
    abel

theorem pairVec_ev {n:ℕ} (f:PolyVec n) (t:ℕ) :
    ev (t:ℚ) (pairVec f)=pairSum (tailList f t) := by
  unfold pairVec
  rw [map_sum,pairSum_range]
  simp only [map_sum,map_mul,ev_embed,ev_C]
  -- Expand inside each ordered sum using the bilinear coordinate formula.
  have h (s:ℕ) : wedge (evalVec f (s:ℚ))*
      wedge (fun i=>(FMPAlgebra.sumPoly (f i)).eval (s:ℚ)) =
      ∑ i:Fin n,∑ j:Fin n,algebraMap ℚ (Ext n) ((f i).eval (s:ℚ)*(FMPAlgebra.sumPoly (f j)).eval (s:ℚ))*
        (basisWedge i*basisWedge j) := by
    rw [wedge_pair_coords]
    rfl
  rw [Finset.sum_congr rfl (fun s _=>h s)]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [FMPAlgebra.sumPoly_eval]
  simp only [Polynomial.eval_mul,map_sum,Finset.sum_mul]

theorem sumVec_zero {n:ℕ} (f:PolyVec n) : (sumVec f).coeff 0=0 := by
  rw [sumVec,polyWedge_coeff]
  have h : coeffVec (fun i=>FMPAlgebra.sumPoly (f i)) 0=0 := by ext i; exact sumPoly_coeff_zero (f i)
  rw [h,map_zero]

theorem pairVec_zero {n:ℕ} (f:PolyVec n) : (pairVec f).coeff 0=0 := by
  unfold pairVec
  simp only [Polynomial.finsetSum_coeff,Polynomial.coeff_mul_C,embed_coeff,sumPoly_coeff_zero,map_zero,zero_mul,Finset.sum_const_zero]

theorem sumVec_linear {n:ℕ} (f:PolyVec n) :
    (sumVec f).coeff 1=wedge (fun i=>FMPAlgebra.linSum (f i)) := by
  rw [sumVec,polyWedge_coeff]
  rfl

theorem pairVec_linear {n:ℕ} (f:PolyVec n) :
    (pairVec f).coeff 1 =
      ∑ i:Fin n,∑ j:Fin n,
        algebraMap ℚ (Ext n) (FMPAlgebra.linSum (f i*FMPAlgebra.sumPoly (f j)))*
          (basisWedge i*basisWedge j) := by
  unfold pairVec
  simp only [Polynomial.finsetSum_coeff,Polynomial.coeff_mul_C,embed_coeff,FMPAlgebra.linSum]

#print axioms pairVec_ev
#print axioms pairVec_linear
end
end FMPPolyExterior
