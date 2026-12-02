module
public import FMPPathPolys
public import FMPOffsetChoices
public import FMPMixedContinuation
@[expose] public section
namespace FMPShifted
open FMPPolyExterior Polynomial FMPAlgebra
noncomputable section
set_option maxHeartbeats 1000000

theorem pathDet_polynomial (S:Shape) {t:ℕ} (ht:0<t) (h:MixedSources S t):
    ((pathMatrix (shapeSrc S h) (shapeSink S t)).det:ℚ) =
    listDet S.n ((fixedPolys S).map (fun b=>evalVec b (t:ℚ)) ++
      (offsetList S t h).map (freeCol S)) := by
  rw [listDet,←Matrix.det_transpose]
  change (Int.castRingHom ℚ) _ = _
  rw [RingHom.map_det]
  congr 1
  ext j i
  change (Nat.card (NEPath (shapeSrc S h j) (shapeSink S t i)):ℚ)=_
  let xs := (fixedPolys S).map (fun b=>evalVec b (t:ℚ))
  let ys := (offsetList S t h).map (freeCol S)
  have hx:xs.length=S.r:=by simp [xs,fixedPolys]
  have hy:ys.length=S.n-S.r:=by simp [ys,offsetList]
  have hn:(xs++ys).length=S.n:=by simp [List.length_append,hx,hy,Nat.add_sub_of_le S.hr]
  change _=(xs++ys)[j.val]! i
  rw [getElem!_pos _ _ (by rw [hn]; exact j.isLt)]
  by_cases hj:j.val<S.r
  · rw [List.getElem_append_left (by omega : j.val<xs.length)]
    have hget:xs[j.val]! = evalVec (fun i:Fin S.n=>fixedEntryP S i.val j.val) (t:ℚ) := by
      have hm:xs=List.ofFn (fun k:Fin S.r=>evalVec (fun i:Fin S.n=>fixedEntryP S i.val k.val) (t:ℚ)) := by
        simp [xs,fixedPolys,List.map_ofFn,Function.comp_def]
      rw [hm,getElem!_pos _ _ (by simp [hj]),List.getElem_ofFn]
    have hidx:j.val<xs.length:=by omega
    rw [getElem!_pos xs j.val hidx] at hget
    rw [hget]
    exact (fixed_entry_eval S ht h i j hj).symm
  · rw [List.getElem_append_right (by omega : xs.length≤j.val)]
    simp only [ys,List.getElem_map,hx]
    let k:Fin (S.n-S.r):=⟨j.val-S.r,by have hjn:=j.isLt;omega⟩
    have hk:freeIndex S k=j:=by apply Fin.ext; dsimp [freeIndex,k];omega
    have hklen : k.val < (offsetList S t h).length := by simp [offsetList]
    have ho:(offsetList S t h)[k.val] = freeOffset S h j:=by
      have hget := offsetList_get S t h k
      rw [getElem!_pos _ _ (by simp [offsetList,k.isLt])] at hget
      change (offsetList S t h)[k.val]=_ at hget
      rw [hget]
      simp [offsetAt,freeOffset,hk]
    change _ = freeCol S (offsetList S t h)[k.val] i
    rw [ho]
    exact (free_entry_eval S ht h i j (by omega)).symm

theorem mapped_offsets (S:Shape) (t:ℕ) (hq:0<S.n-S.r):
    (freeOffsets S t).map (freeCol S)=tailCols (tailVec S) t++baseCols S := by
  unfold freeOffsets tailCols baseCols
  have hn:t+(S.n-S.r)-1=(S.n-S.r-1)+t:=by omega
  rw [hn,List.range_add,List.reverse_append,List.map_append]
  congr 1
  rw [←List.map_reverse,List.map_map]
  congr 1
  funext x
  funext i
  exact free_tail_shift S hq x i

theorem actual_mixedDetSum (S:Shape) {t:ℕ} (ht:0<t) (hq:0<S.n-S.r):
    (S.orderCount t:ℚ)=mixedDetSum S.n
      ((fixedPolys S).map (fun b=>evalVec b (t:ℚ)))
      (tailCols (tailVec S) t++baseCols S) (S.n-S.r) := by
  have hh:=congrArg (fun z:ℤ=>(z:ℚ)) (mixed_lgv_orderCount S ht)
  change (Int.castRingHom ℚ) ((S.orderCount t:ℤ)) =
    (Int.castRingHom ℚ) (∑ h:MixedSources S t,(pathMatrix (shapeSrc S h) (shapeSink S t)).det) at hh
  rw [map_sum] at hh
  have hh' : (S.orderCount t:ℚ)=∑ h:MixedSources S t,((pathMatrix (shapeSrc S h) (shapeSink S t)).det:ℚ) := by simpa using hh
  rw [hh']
  simp_rw [pathDet_polynomial S ht]
  rw [sum_source_offsets S t ht (fun w=>listDet S.n ((fixedPolys S).map (fun b=>evalVec b (t:ℚ)) ++ w.map (freeCol S)))]
  unfold mixedDetSum
  rw [←mapped_offsets S t hq,FMPExterior.choose_map,List.map_map]
  rfl

def actualContinuation (S:Shape):ℚ[X]:=
    mixedContinuation (fixedPolys S) (baseCols S) (tailVec S) (S.n-S.r)

theorem actualContinuation_eval (S:Shape) {t:ℕ} (ht:0<t) (hq:0<S.n-S.r):
    (actualContinuation S).eval (t:ℚ)=(S.orderCount t:ℚ) := by
  unfold actualContinuation
  rw [mixedContinuation_eval _ _ _ _ _ (by simp [fixedPolys,Nat.add_sub_of_le S.hr])]
  exact (actual_mixedDetSum S ht hq).symm

#print axioms actualContinuation_eval
end
end FMPShifted
