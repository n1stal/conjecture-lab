module
public import TipIntegerSpan
@[expose] public section
namespace DouaiSharp
open DouaiBarycentric DouaiStellar DouaiStar Finset
theorem select_actual_tip_pair {k:ℕ}(P:ReflexiveHV (Fin (k+1)))(v g:Fin k→Fin (k+1)→ℤ)
    (dual:∀i j,scalar (castVec (v i)) (castVec (g j))=if i=j then 1 else 0)
    (hv:∀i,v i∈P.vertices)(A O C:Fin (k+1)→ℤ)(gamma:ℝ)(hgamma:0<gamma)(hne:A≠O)
    (ha:∀p∈P.vertices,scalar (castVec A) (castVec p)≤1)
    (hc:∀p∈P.vertices,scalar (castVec C) (castVec p)≤1)
    (hfixA:∀i,scalar (castVec A) (castVec (v i))=1)
    (hfixO:∀i,scalar (castVec O) (castVec (v i))=1)
    (hfixC:∀i,scalar (castVec C) (castVec (v i))=1)
    (hC:∀j,(C j:ℝ)-(O j:ℝ)= -gamma*((A j:ℝ)-(O j:ℝ))):
    ∃ U∈P.normals,∃ W∈P.normals,
    (∀i,scalar (castVec U) (castVec (v i))=1) ∧ (∀i,scalar (castVec W) (castVec (v i))=1) ∧
    2≤latticeLength U W ∧ (latticeLength U W=2→U=A ∧ W=C ∧ gamma=1):=by
  obtain ⟨j,hj⟩:∃j,A j≠O j:=by by_contra! h;exact hne (funext h)
  have hjr:((A j:ℝ)≠(O j:ℝ)):=by exact_mod_cast hj
  let f:=tipParam (castVec O) (castVec A) j
  have jA:f (castVec A)=1:=div_self (sub_ne_zero.mpr hjr)
  have jC:f (castVec C)= -gamma:=by
    apply (div_eq_iff (sub_ne_zero.mpr hjr)).mpr;exact hC j
  obtain ⟨U,hU,hsU,hi⟩:=(actual_tip_endpoints P v (castVec O) (castVec A) (castVec A) j ha hv hfixA).1
  obtain ⟨W,hW,hsW,lo⟩:=(actual_tip_endpoints P v (castVec O) (castVec A) (castVec C) j hc hv hfixC).2
  change f (castVec A)≤f (castVec U) at hi;rw [jA] at hi
  change f (castVec W)≤f (castVec C) at lo;rw [jC] at lo
  have eval (X:Fin (k+1)→ℤ)(hs:∀i,scalar (castVec X) (castVec (v i))=1):
      tipEval v (castVec X)=tipEval v (castVec O):=by
    funext i;change scalar (castVec (v i)) (castVec X)=scalar (castVec (v i)) (castVec O)
    rw [scalar_comm_fin (castVec (v i)) _,scalar_comm_fin _ (castVec O),hs,hfixO]
  have line (X:Fin (k+1)→ℤ)(hs:∀i,scalar (castVec X) (castVec (v i))=1)(l):
      (X l:ℝ)-(O l:ℝ)=f (castVec X)*((A l:ℝ)-(O l:ℝ)):=by
    have H:=congrFun (point_at_param v g dual (castVec A) (castVec O) j hjr (eval A hfixA) (castVec X) (eval X hs)) l
    change (X l:ℝ)=(O l:ℝ)+f (castVec X)*((A l:ℝ)-(O l:ℝ)) at H;linarith
  exact ⟨U,hU,W,hW,hsU,hsW,integer_tip_span U W A O C _ _ gamma hi lo hgamma hne (line _ hsU) (line _ hsW) hC⟩
#print axioms select_actual_tip_pair
end DouaiSharp
