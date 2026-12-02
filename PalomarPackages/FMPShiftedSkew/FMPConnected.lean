module
public import FMPFixedPoly
public import FMPActualMatrix

@[expose] public section
open Finset Polynomial FMPInverse FMPAlgebra FMPPolyExterior Matrix
namespace FMPShifted
noncomputable section
open scoped Classical
set_option maxHeartbeats 1500000

theorem connected_linear_ge_two (S:Shape)(hc:S.Connected)(hq:2≤S.n-S.r)
    {P:ℚ[X]}(hP:S.IsOrderPolynomial P):0≤P.coeff 1 := by
  rcases S with ⟨n,r,L,M,hr,hLpos,hLstrict,hMpos,hMstrict,hMzero,hne⟩
  cases n with
  | zero => simp at hq
  | succ m =>
    let S:Shape:=⟨m+1,r,L,M,hr,hLpos,hLstrict,hMpos,hMstrict,hMzero,hne⟩
    change S.IsOrderPolynomial P at hP
    change S.Connected at hc
    change 2≤S.n-S.r at hq
    have hn:S.n=m+1:=rfl
    have hR:S.r=r:=rfl
    have hq0:0<S.n-S.r:=by omega
    let B:List (Vec (m+1)):=(fixedPolys S).map (fun b=>evalVec b 0)
    let Cb:List (Vec (m+1)):=baseCols S
    have hB:B.length=r:=by simp [B,fixedPolys,hR]
    have hCb:Cb.length=S.n-S.r-1:=by simp [Cb,baseCols]
    have hlen:B.length+Cb.length=m:=by omega
    have hConst:constColumns S=B++Cb:=rfl
    have hfirst:(∀ v∈B++Cb,v (0:Fin (m+1))=0):=by
      intro v hv
      exact constColumn_first_zero S hq0 0 (by simp) v (hConst ▸ hv)
    let H:=Hmatrix (uL (Lbar S)) (mM S.M S.r) (Lbar S 0+1) m
    have hU:Antitone (uL (Lbar S)):=by
      intro i j hij
      exact Lbar_anti S (show i+1≤j+1 by omega)
    have hManti:=mM_anti S
    have hdiag:=shape_diagonal S hc
    have hK:=shape_u_bound S
    have hdetH:H.det=1:=Hmatrix_det _ _ _ _ hdiag hK
    have hentry (k j:Fin m):(B++Cb)[j.val]! k.succ=H k j := by
      rw [←hConst]
      exact actualH_eq S hq0 k j
    have hdet:lowerDet (B++Cb)=1:=by
      unfold lowerDet listDet
      have he:(fun i j:Fin m=>((B++Cb).map lowerVec)[i.val]! j)=H.transpose:=by
        funext i j
        have hi:i.val<(B++Cb).length:=by simp;omega
        rw [getElem!_pos ((B++Cb).map lowerVec) i.val (by simpa using hi),List.getElem_map]
        change (B++Cb)[i.val] j.succ=H j i
        rw [←getElem!_pos (B++Cb) i.val hi]
        exact hentry j i
      rw [he,Matrix.det_transpose,hdetH]
    let R:Fin m → ℚ:=Rcof B Cb
    have hRow:Matrix.vecMul R H=target r m := by
      funext j
      rw [Matrix.vecMul,dotProduct]
      change (∑k:Fin m,R k*H k j)=_
      simp_rw [← hentry]
      by_cases hj:j.val < r
      · have hJ:j.val<B.length:=by omega
        have hv:(B++Cb)[j.val]! = B[j.val]! := by
          rw [getElem!_pos (B++Cb) j.val (by simp;omega),getElem!_pos B j.val hJ,List.getElem_append_left]
        rw [hv]
        have hb:B[j.val]!∈B:=by rw [getElem!_pos B j.val hJ];exact List.getElem_mem _
        have hb0:=hfirst B[j.val]! (List.mem_append_left _ hb)
        rw [target,ite_eq_right (not_le.mpr hj)]
        exact Rcof_fixed_relation B Cb _ hb hb0
      · have hjr:r≤j.val:=by omega
        let j':Fin Cb.length:=⟨j.val-r,by have:=j.isLt;omega⟩
        have hv:(B++Cb)[j.val]! = Cb[j'.val]! := by
          rw [getElem!_pos (B++Cb) j.val (by simp;omega),getElem!_pos Cb j'.val j'.isLt,List.getElem_append_right (by omega)]
          congr 1
          dsimp [j']
          omega
        rw [hv]
        have hb:Cb[j'.val]!∈Cb:=by rw [getElem!_pos Cb j'.val j'.isLt];exact List.getElem_mem _
        have hb0:=hfirst Cb[j'.val]! (List.mem_append_right _ hb)
        rw [target,ite_eq_left hjr]
        have h:=Rcof_base_relation B Cb j' hlen hb0
        rw [hdet,mul_one] at h
        exact h
    have hRvec:R = Rvector (uL (Lbar S)) (mM S.M S.r) (Lbar S 0+1) r m := by
      exact Rvector_unique _ _ _ _ _ hU hManti hdiag hK R hRow
    have hfixed:∀ b∈fixedPolys S,evalVec b 0 (0:Fin (m+1))=0:=by
      intro b hb
      exact hfirst _ (List.mem_append_left _ (List.mem_map.mpr ⟨b,hb,rfl⟩))
    have hbase:∀ b∈baseCols S,b (0:Fin (m+1))=0:=by
      intro b hb
      exact hfirst _ (List.mem_append_right _ hb)
    have hcof:=mixedContinuation_cofactor (fixedPolys S) (baseCols S) (tailVec S) (S.n-S.r) hq
      (by simp [fixedPolys,hn,hR]; omega)
      (by simp [baseCols]; omega) hfixed hbase
    change (actualContinuation S).coeff 1 = (-1:ℚ)^(fixedPolys S).length*
      (linSum (tailVec S 0)*lowerDet (B++Cb)+
       ∑ i:Fin m,R i*linSum (tailVec S 0*sumPoly (tailVec S i.succ)-tailVec S i.succ*sumPoly (tailVec S 0))) at hcof
    rw [hdet,mul_one,hRvec] at hcof
    simp only [fixedPolys,List.length_ofFn,hR] at hcof
    let b:=S.L 0-r-1
    have hA:b+r+1=S.L 0:=by
      have ht:=outer_staircase S (0:Fin (m+1))
      simp only [Fin.val_zero,add_zero] at ht
      dsimp [b]
      omega
    have hf0:tailVec S 0=f0 b r:=by
      rw [tailVec_entry]
      change rowF r 0 (S.L 0)=f0 b r
      rw [←hA,rowF_zero]
    have hf (i:Fin m):tailVec S i.succ=rowF r (i.val+1) (Lbar S (i.val+1)):=by
      rw [tailVec_entry,Lbar_in S (by have:=i.isLt;omega)]
      simp [hR,Fin.val_succ]
    rw [hf0] at hcof
    simp_rw [hf] at hcof
    have hp:∀ i < S.n,0<Lbar S i:=by intro i hi;rw [Lbar_in S hi];exact S.outer_pos i hi
    have hsz:∀ i < r,r-i-1≤Lbar S (i+1)-1:=by
      intro i hi
      have hi':i+1<S.n:=by omega
      have hh:=outer_staircase S ⟨i+1,hi'⟩
      change S.n≤S.L (i+1)+(i+1) at hh
      rw [Lbar_in S hi']
      omega
    have hFx:∀ x:ℝ,realEval (fixedPolynomial (Lbar S) S.M r S.n) x =
        -FMP.fixedTail (Lbar S) S.M r S.n x := fun x =>
      fixedPolynomial_eval _ _ _ _ (Lbar_anti S) (by omega) hp (by exact S.inner_pos) hsz x
    have ha:=analytic_linear_nonneg (Lbar S) S.M b r S.n (Lbar_anti S) (by omega) hp hFx
    rw [actual_eq_poly S hq0 hP,hcof]
    exact ha

#print axioms connected_linear_ge_two
end
end FMPShifted
