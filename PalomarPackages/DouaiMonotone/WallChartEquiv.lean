module
public import WallChart

@[expose] public section


namespace DouaiBarycentric
open DouaiStellar DouaiStar DouaiSharp MeasureTheory Set ENNReal Finset Matrix Classical
variable {k:Nat}

def ridgeProject (R:Type*) [Semiring R] (k:ℕ) :
    (R×(R×(Fin k→R)))→ₗ[R] (R×(Fin k→R)) where
  toFun x:=(x.1,x.2.2)
  map_add' _ _:=rfl
  map_smul' _ _:=rfl

theorem normalDiffDot (P:ReflexiveHV (Dim k)) (F:Fan (L k) k)
    (hray:∀ r,F.ray r=r) {w:Finset (L k)}
    (N:WallNeighbors F w) {u z:L k}
    (hu:NormalProfile P (insert N.left w) u)
    (hz:NormalProfile P (insert N.right w) z)
    (x:L k) :
    dotI u x-dotI z x=bend P F w N*dotZ (F.dual (insert N.left w) N.left) x := by
  rw [←dotI_sub_left]
  unfold dotI dotZ
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  change (u i-z i)*x i=_
  rw [normal_difference_dual P F hray N hu hz i]
  ring

theorem chart_second_wall (P:ReflexiveHV (Dim k)) (F:Fan (L k) k)
    (hray:∀ r,F.ray r=r) {w:Finset (L k)} (N:WallNeighbors F w)
    (hw:w.card=k+1) {u z:L k}
    (hu:NormalProfile P (insert N.left w) u)
    (hz:NormalProfile P (insert N.right w) z) (hne:u≠z)
    (C:RidgeChart u z) (c:Fin (k+1)→ℤ) :
    (C.integral (wallLin w hw c)).2.1=0 := by
  let x:=wallLin w hw c
  have hzero:=wallLin_dual_zero F hray N hw c
  have hb:bend P F w N≠0:=fun h=>hne ((bend_zero_iff P F hray N hu hz).mp h)
  have hlen:(dualLength u z:ℤ)≠0:=by rwa [←bend_eq_dualLength P F hray N hu hz]
  have hd:=normalDiffDot P F hray N hu hz x
  rw [show x=wallLin w hw c from rfl,hzero,mul_zero] at hd
  have he:=C.second x
  rw [C.first x] at he
  have hm:(dualLength u z:ℤ)*(C.integral x).2.1=0:=by linarith only [he,hd]
  exact (mul_eq_zero.mp hm).resolve_left hlen

/-- The smooth wall basis and the saturated ridge chart differ by
an actual integral linear equivalence in dimension k+1. -/
noncomputable def wallChartEquiv (P:ReflexiveHV (Dim k)) (F:Fan (L k) k)
    (hray:∀ r,F.ray r=r) {w:Finset (L k)} (N:WallNeighbors F w)
    (hw:w.card=k+1) {u z:L k}
    (hu:NormalProfile P (insert N.left w) u)
    (hz:NormalProfile P (insert N.right w) z) (hne:u≠z) (C:RidgeChart u z) :
    (Fin (k+1)→ℤ)≃ₗ[ℤ](Fin (k+1)→ℤ) := by
  let f: (Fin (k+1)→ℤ)→ₗ[ℤ](Fin (k+1)→ℤ):=
     (headEquiv ℤ k).symm.toLinearMap.comp ((ridgeProject ℤ k).comp (C.integral.toLinearMap.comp (wallLin w hw)))
  apply LinearEquiv.ofBijective f
  constructor
  · intro c d h
    have he:= congrArg (headEquiv ℤ k) h
    change headEquiv ℤ k ((headEquiv ℤ k).symm (ridgeProject ℤ k (C.integral (wallLin w hw c)))) =
      headEquiv ℤ k ((headEquiv ℤ k).symm (ridgeProject ℤ k (C.integral (wallLin w hw d)))) at he
    simp only [LinearEquiv.apply_symm_apply] at he
    have hc:=chart_second_wall P F hray N hw hu hz hne C c
    have hd:=chart_second_wall P F hray N hw hu hz hne C d
    have hh:C.integral (wallLin w hw c)=C.integral (wallLin w hw d) := by
      apply Prod.ext
      · have hfst:=congrArg Prod.fst he
        exact hfst
      · apply Prod.ext
        · exact hc.trans hd.symm
        · have hsnd:=congrArg Prod.snd he
          exact hsnd
    have hwall:=C.integral.injective hh
    funext j
    have hj:=congrArg (dotZ (F.dual (insert N.left w) (wallIndex w hw j).val)) hwall
    rwa [wallLin_coord F hray N hw c j,wallLin_coord F hray N hw d j] at hj
  · intro d
    let a:=headEquiv ℤ k d
    let x:=C.integral.symm (a.1,0,a.2)
    have hx:C.integral x=(a.1,0,a.2):=C.integral.apply_symm_apply _
    have hd1:=C.first x
    have hd2:=C.second x
    rw [hx] at hd1 hd2
    have hz0:dotI u x-dotI z x=0 := by simp at hd2; linarith
    have hh:=normalDiffDot P F hray N hu hz x
    rw [hz0] at hh
    have hb:bend P F w N≠0:=fun h=>hne ((bend_zero_iff P F hray N hu hz).mp h)
    have hdual:dotZ (F.dual (insert N.left w) N.left) x=0:=
      (mul_eq_zero.mp hh.symm).resolve_left hb
    let c:Fin (k+1)→ℤ:=fun j=>dotZ (F.dual (insert N.left w) (wallIndex w hw j).val) x
    have hc:wallLin w hw c=x:=wallLin_reconstruct F hray N hw x hdual
    refine ⟨c,?_⟩
    change (headEquiv ℤ k).symm (ridgeProject ℤ k (C.integral (wallLin w hw c)))=d
    rw [hc,hx]
    exact (headEquiv ℤ k).symm_apply_apply d

theorem wallChartEquiv_apply (P:ReflexiveHV (Dim k)) (F:Fan (L k) k)
    (hray:∀ r,F.ray r=r) {w:Finset (L k)} (N:WallNeighbors F w)
    (hw:w.card=k+1) {u z:L k}
    (hu:NormalProfile P (insert N.left w) u)
    (hz:NormalProfile P (insert N.right w) z) (hne:u≠z) (C:RidgeChart u z)
    (c:Fin (k+1)→ℤ):
    headEquiv ℤ k (wallChartEquiv P F hray N hw hu hz hne C c)=
      ridgeProject ℤ k (C.integral (wallLin w hw c)) := by
  unfold wallChartEquiv
  exact (headEquiv ℤ k).apply_symm_apply _

#print axioms wallChartEquiv
end DouaiBarycentric


