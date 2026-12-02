module
public import ActualFanJet

@[expose] public section


namespace DouaiBarycentric
open DouaiStellar DouaiStar DouaiSharp MeasureTheory Set ENNReal Finset Matrix Classical Polynomial
variable {k:Nat}

theorem coneWeight_real (P:ReflexiveHV (Dim k)) (F:Fan (L k) k)
    (hray:∀ r,F.ray r=r) {s t:Finset (L k)} (hs:s∈F.maxCones) (ht:t⊆s) :
    (Douai.coneWeight t (heightSafe P):ℝ)=wallWeight P t := by
  unfold Douai.coneWeight wallWeight
  push_cast
  apply prod_congr rfl
  intro r hr
  rw [heightSafe_on_ray P F hray hs (ht hr)]
  have hh:((P.height r:ℕ):ℤ)=P.heightZ r:=P.int_height r
  exact_mod_cast congrArg (fun x:ℤ=>(x:ℝ)⁻¹) hh

theorem actualFanV_real (P:ReflexiveHV (Dim k)) (G:MatrixFan (Dim k))
    (hG:RefinesGeneral G P.radialFan) (hu:∀ A∈G.cones,A.det.natAbs=1) :
    (actualFanV P (smoothMatrixFanToFan G hu):ℝ)=
      ((k+2).factorial:ℝ)*(volume (bodyFin P)).toReal := by
  let F:=smoothMatrixFanToFan G hu
  rw [bodyFin_normalized_volume P G hG hu]
  unfold actualFanV
  push_cast
  change (∑ s:↥F.maxCones,(Douai.coneWeight s.val (heightSafe P):ℝ))=_
  calc
    _=∑ s:↥F.maxCones,wallWeight P s.val:=by
      apply sum_congr rfl
      intro s _
      exact coneWeight_real P F (fun _=>rfl) s.property (Finset.Subset.refl _)
    _=_:=sum_attach _ _

theorem heightSafe_int (P:ReflexiveHV (Dim k)) (F:Fan (L k) k)
    (hray:∀ r,F.ray r=r) {s:Finset (L k)} (hs:s∈F.maxCones)
    {r:L k} (hr:r∈s) :
    ((heightSafe P r:ℕ):ℤ)=P.heightZ r := by
  rw [heightSafe_on_ray P F hray hs hr,P.int_height]

theorem wallOuterHeight_bend (P:ReflexiveHV (Dim k)) (F:Fan (L k) k)
    (hray:∀ r,F.ray r=r) (t:↥(walls F)) :
    wallOuterHeight P F t-∑ i∈t.val,(wallCoefficient F t.val i:ℚ)*(heightSafe P i:ℚ)
      =(bend P F t.val (wallNeighbor F t):ℚ) := by
  let N:=wallNeighbor F t
  have hleft:=heightSafe_int P F hray N.left_present (mem_insert_self _ _)
  have hright:=heightSafe_int P F hray N.right_present (mem_insert_self _ _)
  have hwall:∀ i∈t.val,((heightSafe P i:ℕ):ℤ)=P.heightZ i :=
    fun i hi=>heightSafe_int P F hray N.left_present (mem_insert_of_mem hi)
  unfold wallOuterHeight bend
  change (heightSafe P N.left:ℚ)+(heightSafe P N.right:ℚ)-_=
    ((P.heightZ N.left+P.heightZ N.right-∑ i∈t.val,wallCoefficient F t.val i*P.heightZ i:ℤ):ℚ)
  push_cast
  have he:∑ i∈t.val,(wallCoefficient F t.val i:ℚ)*(heightSafe P i:ℚ)=
      ∑ i∈t.val,(wallCoefficient F t.val i:ℚ)*(P.heightZ i:ℚ) := by
    apply sum_congr rfl
    intro i hi
    have hq:(heightSafe P i:ℚ)=(P.heightZ i:ℚ):=by exact_mod_cast hwall i hi
    rw [hq]
  have hl:(heightSafe P N.left:ℚ)=(P.heightZ N.left:ℚ):=by exact_mod_cast hleft
  have hr:(heightSafe P N.right:ℚ)=(P.heightZ N.right:ℚ):=by exact_mod_cast hright
  rw [he,hl,hr]

/-- Geometric realization of the algebraic wall correction:
its real value is exactly half the ordered actual ridge-volume sum. -/
theorem actualFanG_real (P:ReflexiveHV (Dim k)) (F:Fan (L k) k)
    (hray:∀ r,F.ray r=r)
    (hprof:∀ s∈F.maxCones,∃ z,NormalProfile P s z)
    (hstrict:∀ u∈P.normals,FacetStrict P u) :
    (actualFanG P F:ℝ)=
      (∑ p∈adjacentPairs P,(dualLength p.1 p.2:ℝ)*ridgeNormVolume P p.1 p.2)/2 := by
  rw [sum_bend_eq_ridges P F hray hprof hstrict]
  unfold actualFanG
  have hsum: (↑(∑ t:↥(walls F),(wallOuterHeight P F t-
      ∑ i∈t.val,(wallCoefficient F t.val i:ℚ)*(heightSafe P i:ℚ))*
        Douai.coneWeight t.val (heightSafe P)):ℝ)=
      ∑ t:↥(walls F),(bend P F t.val (wallNeighbor F t):ℝ)*wallWeight P t.val := by
    push_cast
    apply sum_congr rfl
    intro t _
    have he:=wallOuterHeight_bend P F hray t
    have hw:=coneWeight_real P F hray (wallNeighbor F t).left_present (subset_insert _ _)
    have hc:=congrArg (fun x:ℚ=>(x:ℝ)) he
    push_cast at hc
    rw [hc,hw]
  rw [hsum]
  ring

#print axioms actualFanV_real
#print axioms actualFanG_real
end DouaiBarycentric


