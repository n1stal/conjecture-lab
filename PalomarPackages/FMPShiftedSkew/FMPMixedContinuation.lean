module
public import FMPDetProjection
@[expose] public section
namespace FMPPolyExterior
open Polynomial FMPExterior FMPPolyRing
open scoped BigOperators Polynomial
noncomputable section

def tailCols {n:ℕ} (f:PolyVec n) (t:ℕ) : List (Vec n) :=
  ((List.range t).reverse).map (fun s:ℕ=>evalVec f (s:ℚ))

theorem tailList_cols {n:ℕ} (f:PolyVec n) (t:ℕ) : tailList f t=(tailCols f t).map wedge := by
  simp [tailList,tailCols,List.map_map,Function.comp_def]

def fixedWedgePoly {n:ℕ} (fixed:List (PolyVec n)) : (Ext n)[X] :=
  (fixed.map polyWedge).prod

def tailMixPoly {n:ℕ} (base:List (Vec n)) (f:PolyVec n) (q:ℕ) : (Ext n)[X] :=
  ∑ j∈Finset.range (q+1),
    tailPoly (sumVec f) (pairVec f) j * C (orderedCoeff (base.map wedge) (q-j))

def mixedContinuation {n:ℕ} (fixed:List (PolyVec n)) (base:List (Vec n))
    (f:PolyVec n) (q:ℕ) : ℚ[X] :=
  project (detLift n) (fixedWedgePoly fixed*tailMixPoly base f q)

theorem fixedWedge_ev {n:ℕ} (fixed:List (PolyVec n)) (x:ℚ) :
    ev x (fixedWedgePoly fixed)=(fixed.map (fun b=>wedge (evalVec b x))).prod := by
  induction fixed with
  | nil => simp [fixedWedgePoly,map_one]
  | cons b bs ih =>
    change ev x (polyWedge b*fixedWedgePoly bs)=wedge (evalVec b x)*(bs.map (fun b=>wedge (evalVec b x))).prod
    rw [map_mul,polyWedge_ev,ih]

theorem fixedWedge_zero {n:ℕ} (fixed:List (PolyVec n)) :
    (fixedWedgePoly fixed).coeff 0=(fixed.map (fun b=>wedge (evalVec b 0))).prod := by
  induction fixed with
  | nil => simp [fixedWedgePoly]
  | cons b bs ih =>
    change (polyWedge b*fixedWedgePoly bs).coeff 0=
      wedge (evalVec b 0)*(bs.map (fun b=>wedge (evalVec b 0))).prod
    rw [Polynomial.mul_coeff_zero,polyWedge_coeff,ih]
    have h:coeffVec b 0=evalVec b 0:=by
      ext i
      change (b i).coeff 0=(b i).eval 0
      exact Polynomial.coeff_zero_eq_eval_zero (b i)
    rw [h]

theorem tailMix_ev {n:ℕ} (base:List (Vec n)) (f:PolyVec n) (q t:ℕ) :
    ev (t:ℚ) (tailMixPoly base f q)=
      orderedCoeff (((tailCols f t)++base).map wedge) q := by
  unfold tailMixPoly
  rw [map_sum,List.map_append,orderedCoeff_append,←tailList_cols]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_mul,ev_C,tailPoly_ev _ _ _ _ _ (tailList_anti f t) (sumVec_ev f t) (pairVec_ev f t)]

/-- Polynomial continuation of the exact descending-tail mixed determinant sum. -/
theorem mixedContinuation_eval {n:ℕ} (fixed:List (PolyVec n)) (base:List (Vec n))
    (f:PolyVec n) (q t:ℕ) (hn:fixed.length+q=n) :
    (mixedContinuation fixed base f q).eval (t:ℚ) =
      mixedDetSum n (fixed.map (fun b=>evalVec b (t:ℚ))) (tailCols f t++base) q := by
  unfold mixedContinuation
  rw [project_eval,map_mul,fixedWedge_ev,tailMix_ev]
  have h : (fixed.map (fun b=>wedge (evalVec b (t:ℚ)))).prod =
      ((fixed.map (fun b=>evalVec b (t:ℚ))).map wedge).prod := by
    rw [List.map_map]
    rfl
  rw [h]
  exact det_mixed _ _ _ (by simpa using hn)

theorem tailMix_zero {n:ℕ} (base:List (Vec n)) (f:PolyVec n) (q:ℕ)
    (hb:base.length<q) : (tailMixPoly base f q).coeff 0=0 := by
  unfold tailMixPoly
  rw [Polynomial.finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro j _
  rw [Polynomial.mul_coeff_zero,Polynomial.coeff_C_zero,tailPoly_zero _ _ _ (sumVec_zero f) (pairVec_zero f)]
  by_cases hj:j=0
  · subst j
    rw [ite_eq_left rfl,Nat.sub_zero,orderedCoeff_over_length _ _ (by simpa using hb),mul_zero]
  · rw [ite_eq_right hj,zero_mul]

theorem tailMix_linear {n:ℕ} (base:List (Vec n)) (f:PolyVec n) (q:ℕ)
    (hq:2≤q) :
    (tailMixPoly base f q).coeff 1=
      (sumVec f).coeff 1*orderedCoeff (base.map wedge) (q-1)+
      (pairVec f).coeff 1*orderedCoeff (base.map wedge) (q-2) := by
  unfold tailMixPoly
  simp only [Polynomial.finsetSum_coeff,Polynomial.coeff_mul_C,
    tailPoly_linear _ _ _ (sumVec_zero f) (pairVec_zero f)]
  let S:=Finset.range (q+1)
  let g:ℕ→Ext n:=fun j=>(if j=1 then (sumVec f).coeff 1 else if j=2 then (pairVec f).coeff 1 else 0)*
      orderedCoeff (base.map wedge) (q-j)
  change (∑ j∈S,g j)=_
  have h1:1∈S:=Finset.mem_range.mpr (by omega)
  have h2:2∈S.erase 1:=Finset.mem_erase.mpr ⟨by decide,Finset.mem_range.mpr (by omega)⟩
  rw [←Finset.sum_erase_add _ _ h1,←Finset.sum_erase_add _ _ h2]
  have hz : ∑ j∈(S.erase 1).erase 2,g j=0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have hj2: j≠2:=(Finset.mem_erase.mp hj).1
    have hj1:j≠1:=(Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
    simp [g,hj1,hj2]
  rw [hz,zero_add]
  have hg1:g 1=(sumVec f).coeff 1*orderedCoeff (base.map wedge) (q-1):=by simp [g]
  have hg2:g 2=(pairVec f).coeff 1*orderedCoeff (base.map wedge) (q-2):=by simp [g]
  rw [hg1,hg2]
  abel

/-- The first-order term is exactly the sum of the singleton and pair contributions.
The fixed-column derivatives vanish because there are too few base free columns. -/
theorem mixedContinuation_linear {n:ℕ} (fixed:List (PolyVec n)) (base:List (Vec n))
    (f:PolyVec n) (q:ℕ) (hq:2≤q) (hb:base.length<q) :
    (mixedContinuation fixed base f q).coeff 1 =
      detLift n ((fixed.map (fun b=>wedge (evalVec b 0))).prod *
        ((sumVec f).coeff 1*orderedCoeff (base.map wedge) (q-1)+
         (pairVec f).coeff 1*orderedCoeff (base.map wedge) (q-2))) := by
  unfold mixedContinuation
  rw [project_coeff,Polynomial.mul_coeff_one,fixedWedge_zero,
    tailMix_zero _ _ _ hb,mul_zero,add_zero,tailMix_linear _ _ _ hq]

#print axioms mixedContinuation_eval
#print axioms mixedContinuation_linear
end
end FMPPolyExterior
