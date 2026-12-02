module
public import FMPActualMatrix
public import FMPSingleton
public import FMPLinearPositive
@[expose] public section
namespace FMPShifted
open FMPPolyExterior FMPAlgebra FMPInverse Polynomial
noncomputable section
set_option maxHeartbeats 1000000

theorem qone_linear (S:Shape) (hc:S.Connected) (hq:S.n-S.r=1)
    {P:ℚ[X]} (hP:S.IsOrderPolynomial P):0≤P.coeff 1 := by
  rcases S with ⟨n,r,L,M,hr,hL,hLs,hM,hMs,hMz,hnon⟩
  cases n with
  | zero => simp at hq
  | succ m =>
    let S : Shape := ⟨m+1,r,L,M,hr,hL,hLs,hM,hMs,hMz,hnon⟩
    change S.n-S.r=1 at hq
    change S.Connected at hc
    change S.IsOrderPolynomial P at hP
    have hrm:r=m:=by dsimp [S] at hq hr; omega
    have hqpos:0<S.n-S.r:=by omega
    have hb:baseCols S=[]:=by simp [baseCols,hq]
    have hlen:(fixedPolys S).length=m:=by simp [fixedPolys,S,hrm]
    have hf:∀ v∈fixedPolys S,evalVec v 0 0=0:=by
      intro v hv
      apply constColumn_first_zero S hqpos 0 rfl
      unfold constColumns
      rw [hb,List.append_nil]
      exact List.mem_map.mp (show evalVec v 0∈(fixedPolys S).map (fun b=>evalVec b 0) from List.mem_map.mpr ⟨v,hv,rfl⟩) |> fun h=> List.mem_map.mpr h
    have hd:lowerDet ((fixedPolys S).map (fun b=>evalVec b 0))=1:=by
      have hC:constColumns S=(fixedPolys S).map (fun b=>evalVec b 0):=by simp [constColumns,hb]
      rw [←hC]
      unfold lowerDet listDet
      let H := Hmatrix (uL (Lbar S)) (mM S.M S.r) (Lbar S 0+1) m
      have he:(fun i j:Fin m=>((constColumns S).map lowerVec)[i.val]! j)=H.transpose:=by
        funext i j
        have hi:i.val<(constColumns S).length:=by rw [constColumns_length S hqpos]; change i.val<m+1-1; omega
        rw [getElem!_pos _ _ (by simpa using hi),List.getElem_map]
        change (constColumns S)[i.val] j.succ=H j i
        rw [←getElem!_pos (constColumns S) i.val hi]
        exact actualH_eq S hqpos j i
      rw [he,Matrix.det_transpose]
      exact Hmatrix_det _ _ _ _ (shape_diagonal S hc) (shape_u_bound S)
    rw [actual_eq_poly S hqpos hP,actualContinuation,hq,hb,mixedContinuation_single _ _ hlen hf,hd,mul_one,hlen]
    let b:=L 0-r-1
    have ha:m+1≤L 0:=by
      have hi:=outer_staircase S (0:Fin (m+1))
      simpa [S] using hi
    have htail:tailVec S (0:Fin (m+1))=f0 b r:=by
      unfold tailVec tailEntryP f0 b
      congr 1
      · dsimp [S]
        omega
      · dsimp [S]
        omega
    rw [htail]
    simpa only [hrm] using (signed_f0_pos b r).le

#print axioms qone_linear
end
end FMPShifted
