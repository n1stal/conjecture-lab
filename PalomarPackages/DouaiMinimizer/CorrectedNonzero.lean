module
public import CorrectedBalance
public import TipIndependence
public import CircuitVolume
@[expose] public section
namespace DouaiSharp
open Finset

theorem vertical_balance_real {k n:ℕ}(u:ℕ→Fin n→ℤ)(j:Fin n):
    (verticalNormal k u j:ℝ)=-(den k:ℝ)*(∑i∈range k,term i*(u i j:ℝ)):=by
  unfold verticalNormal
  push_cast
  rw [mul_sum,←sum_neg_distrib]
  apply sum_congr rfl
  intro i hi
  rw [coef_eq k i (mem_range.mp hi)]
  ring

theorem corrected_large_ne_vertical {k:ℕ}(u:ℕ→Fin (k+1)→ℤ)(b:ℕ→ℝ)
    (hb:∀i≤k+1,0<b i)(ht:pref b (k+2)=1)
    (haff:AffineIndependent ℝ (fun i:Fin (k+2)=>realVec (u i)))
    (hbal:∀j,∑i∈range (k+2),b i*(u i j:ℝ)=0)
    (q:ℕ→ℕ):correctedTail (k:=k) u q k≠verticalNormal k u:=by
  intro e
  let A:Matrix (Fin (k+1)) (Fin (k+1)) ℝ:=fun i j=>(u i j:ℝ)
  have hdet:A.det≠0:=DouaiBarycentric.circuit_rows_det_nonzero (fun j:Fin (k+2)=>u j) (fun j:Fin (k+2)=>b j)
    (fun j=>hb j (by have:=j.isLt;omega))
    ((Fin.sum_univ_eq_sum_range b (k+2)).trans ht)
    (fun j=>(Fin.sum_univ_eq_sum_range (fun i=>b i*(u i j:ℝ)) (k+2)).trans (hbal j)) haff
  let f:ℕ→ℝ:=fun i=>(q i:ℝ)/(syl i:ℝ)
  let S:ℝ:=∑i∈range k,f i
  let c:Fin (k+1)→ℝ:=Fin.lastCases 1 (fun i:Fin k=>(1-S)*(coef k i:ℝ)-f i)
  have cn:c≠0:=by
    intro cc
    have h:=congrFun cc (Fin.last k)
    simp [c] at h
  have hzero:Matrix.vecMul c A=0:=by
    funext j
    change (∑i:Fin (k+1),c i*(u i j:ℝ))=0
    rw [Fin.sum_univ_castSucc]
    simp only [c,Fin.lastCases_castSucc,Fin.lastCases_last,Fin.val_castSucc,Fin.val_last,one_mul]
    rw [Fin.sum_univ_eq_sum_range (fun i=>((1-S)*(coef k i:ℝ)-f i)*(u i j:ℝ)) k]
    have eq:(u k j:ℝ)+(∑i∈range k,(q i:ℝ)*(tipCoord k u i j:ℝ))=(verticalNormal k u j:ℝ):=by
      have z:=congrFun e j
      change u k j+∑i∈range k,(q i:ℤ)*tipCoord k u i j=verticalNormal k u j at z
      exact_mod_cast z
    have hi(i:ℕ)(hi:i<k):(q i:ℝ)*(tipCoord k u i j:ℝ)=f i*((verticalNormal k u j:ℝ)-(u i j:ℝ)):=by
      have H: (syl i:ℝ)*(tipCoord k u i j:ℝ)=(verticalNormal k u j:ℝ)-(u i j:ℝ):=by exact_mod_cast tipCoord_mul hi u j
      rw [←H]
      dsimp [f]
      have p:0<(syl i:ℝ):=by exact_mod_cast syl_pos i
      field_simp
    rw [sum_congr rfl (fun i hi' => hi i (mem_range.mp hi')),sum_congr rfl (fun i hi'=>mul_sub _ _ _),sum_sub_distrib,←sum_mul] at eq
    change (u k j:ℝ)+(S*(verticalNormal k u j:ℝ)-_)=_ at eq
    have vstar:(verticalNormal k u j:ℝ)= -(∑i∈range k,(coef k i:ℝ)*(u i j:ℝ)):=by simp [verticalNormal]
    rw [vstar] at eq
    rw [sum_congr rfl (fun i hi=>sub_mul _ _ _),sum_sub_distrib]
    have hsum:(∑i∈range k,(1-S)*(coef k i:ℝ)*(u i j:ℝ))=(1-S)*(∑i∈range k,(coef k i:ℝ)*(u i j:ℝ)):=by
      rw [mul_sum]
      apply sum_congr rfl
      intro i hi
      ring
    rw [hsum]
    nlinarith only [eq]
  exact hdet (Matrix.exists_vecMul_eq_zero_iff.mp ⟨c,cn,hzero⟩)

#print axioms corrected_large_ne_vertical
end DouaiSharp
