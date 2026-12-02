module
public import TipLine
@[expose] public section
namespace DouaiSharp
open DouaiBarycentric DouaiStellar DouaiStar Finset
noncomputable def tipParam {n:ℕ}(o a:Fin n→ℝ)(j:Fin n)(x:Fin n→ℝ):ℝ:=(x j-o j)/(a j-o j)
theorem point_at_param {k:ℕ}(v g:Fin k→Fin (k+1)→ℤ)
    (dual:∀i j,scalar (castVec (v i)) (castVec (g j))=if i=j then 1 else 0)
    (a o:Fin (k+1)→ℝ)(j:Fin (k+1))(hne:a j≠o j)(ha:tipEval v a=tipEval v o)
    (z:Fin (k+1)→ℝ)(hz:tipEval v z=tipEval v o):
    z=o+tipParam o a j z • (a-o):=by
  obtain ⟨c,hc⟩:=unique_tip_line v g dual a o (fun he=>hne (congrFun he j)) ha z hz
  have hp:tipParam o a j z=c:=by
    unfold tipParam;apply (div_eq_iff (sub_ne_zero.mpr hne)).mpr
    have eq:=congrFun hc j;change z j=o j+c*(a j-o j) at eq;linarith
  rw [hp];exact hc
theorem weighted_param {n:ℕ}(A:Finset (Fin n→ℤ))(c:(Fin n→ℤ)→ℝ)(o a z:Fin n→ℝ)(j:Fin n)
    (hs:∑u∈A,c u=1)(hr:(∑u∈A,c u • castVec u)=z):
    ∑u∈A,c u*tipParam o a j (castVec u)=tipParam o a j z:=by
  unfold tipParam
  simp only [←mul_div_assoc,←sum_div,mul_sub,sum_sub_distrib,←sum_mul,hs,one_mul]
  have eval:=congrFun hr j
  change (∑u∈A,c u • castVec u) j=z j at eval
  rw [Finset.sum_apply j A (fun u=>c u • castVec u)] at eval
  change (∑u∈A,c u*castVec u j)=z j at eval
  rw [eval]
theorem positive_weight_above {I:Type*}(A:Finset I)(c f:I→ℝ)(hc:∀u∈A,0≤c u)
    (hs:∑u∈A,c u=1)(p:ℝ)(he:∑u∈A,c u*f u=p):
    ∃u∈A,0<c u ∧ p≤f u:=by
  by_contra! h
  have hcpos:∃u∈A,0<c u:=by by_contra! hn;linarith [sum_nonpos hn]
  obtain ⟨z,hz,hzc⟩:=hcpos
  have strict:∑u∈A,c u*f u<∑u∈A,c u*p:=by
    apply sum_lt_sum
    · intro u hu;by_cases pos:0<c u
      · exact (mul_lt_mul_of_pos_left (h u hu pos) pos).le
      · simp [le_antisymm (le_of_not_gt pos) (hc u hu)]
    · exact ⟨z,hz,mul_lt_mul_of_pos_left (h z hz hzc) hzc⟩
  rw [←sum_mul,hs,one_mul,he] at strict;exact (lt_irrefl _ strict)
theorem actual_tip_endpoints {k n:ℕ}(P:ReflexiveHV (Fin n))(v:Fin k→Fin n→ℤ)(o a y:Fin n→ℝ)(j:Fin n)
    (hy:∀p∈P.vertices,scalar y (castVec p)≤1)(hv:∀i,v i∈P.vertices)
    (hfix:∀i,scalar y (castVec (v i))=1):
    (∃U∈P.normals,(∀i,scalar (castVec U) (castVec (v i))=1) ∧ tipParam o a j y≤tipParam o a j (castVec U)) ∧
    (∃U∈P.normals,(∀i,scalar (castVec U) (castVec (v i))=1) ∧ tipParam o a j (castVec U)≤tipParam o a j y):=by
  obtain ⟨c,hc,hs,hr,sat⟩:=polar_combo_on_tips P y v hy hv hfix
  let f:=fun u:Fin n→ℤ=>tipParam o a j (castVec u)
  have he:∑u∈P.normals,c u*f u=tipParam o a j y:=weighted_param _ c o a y j hs hr
  obtain ⟨U,hU,pU,mu⟩:=positive_weight_above P.normals c f hc hs _ he
  have hneg:∑u∈P.normals,c u*(-f u)= -tipParam o a j y:=by simp [he]
  obtain ⟨W,hW,pW,mw⟩:=positive_weight_above P.normals c (fun u=>-f u) hc hs _ hneg
  exact ⟨⟨U,hU,sat U hU pU,mu⟩,⟨W,hW,sat W hW pW,neg_le_neg_iff.mp mw⟩⟩
#print axioms actual_tip_endpoints
end DouaiSharp
