module
public import FMPCofactor
@[expose] public section
namespace FMPPolyExterior
open Polynomial FMPExterior FMPPolyRing
open scoped BigOperators Polynomial
noncomputable section

theorem det_zero_coord {m:ℕ} (vs:List (Vec (m+1))) (hlen:vs.length=m+1)
    (h0:∀ v∈vs,v 0=0) : detLift (m+1) (wedgeProd vs)=0 := by
  unfold wedgeProd
  rw [det_prod _ hlen]
  let A : Matrix (Fin (m+1)) (Fin (m+1)) ℚ:=fun i j=>vs[i.val]! j
  change A.det=0
  apply Matrix.det_eq_zero_of_column_eq_zero 0
  intro i
  have hi:i.val<vs.length:=by omega
  change vs[i.val]! 0=0
  exact h0 _ (by rw [getElem!_pos vs i.val hi]; exact List.getElem_mem _)

theorem wedgeProd_append {n:ℕ} (a b:List (Vec n)) :
    wedgeProd (a++b)=wedgeProd a*wedgeProd b := by
  simp [wedgeProd,List.map_append,List.prod_append]

theorem list_sum_map_zero {V R:Type*} [AddMonoid R] (xs:List V) (f:V→R)
    (h:∀ x∈xs,f x=0) : (xs.map f).sum=0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [h x (by simp),ih (fun y hy=>h y (by simp [hy]))]

theorem choose_mem_subset {V:Type*} {xs ws:List V} {q:ℕ}
    (hw:ws∈chooseColumns xs q) : ∀ v∈ws,v∈xs := by
  induction xs generalizing ws q with
  | nil =>
    cases q with
    | zero => rw [choose_zero] at hw; simp at hw; subst ws; simp
    | succ q => rw [choose_nil] at hw; simp at hw
  | cons x xs ih =>
    cases q with
    | zero => rw [choose_zero] at hw; simp at hw; subst ws; simp
    | succ q =>
      rw [choose_cons] at hw
      rcases List.mem_append.mp hw with h|h
      · intro v hv; exact List.mem_cons_of_mem x (ih h v hv)
      · obtain ⟨us,hu,rfl⟩:=List.mem_map.mp h
        intro v hv
        rcases List.mem_cons.mp hv with rfl|hv
        · simp
        · exact List.mem_cons_of_mem x (ih hu v hv)

def Sfun {m:ℕ} (fixed base:List (Vec (m+1))) : Vec (m+1)→ₗ[ℚ]ℚ :=
  (detLift (m+1)).comp ((LinearMap.mulRight ℚ (wedgeProd base)).comp
    ((LinearMap.mulLeft ℚ (wedgeProd fixed)).comp wedge))

theorem Sfun_apply {m:ℕ} (fixed base:List (Vec (m+1))) (v:Vec (m+1)) :
    Sfun fixed base v=detLift (m+1) (wedgeProd fixed*wedge v*wedgeProd base) := rfl

theorem Sfun_lower_zero {m:ℕ} (fixed base:List (Vec (m+1))) (v:Vec (m+1))
    (hlen:fixed.length+base.length=m)
    (hf:∀ x∈fixed,x 0=0) (hb:∀ x∈base,x 0=0) (hv:v 0=0) :
    Sfun fixed base v=0 := by
  rw [Sfun_apply]
  have he:wedgeProd fixed*wedge v*wedgeProd base=wedgeProd (fixed++[v]++base) := by
    rw [wedgeProd_append,wedgeProd_append]
    simp [wedgeProd]
  rw [he]
  apply det_zero_coord _ (by simp; omega)
  intro x hx
  simp only [List.mem_append,List.mem_singleton] at hx
  rcases hx with (h|rfl)|h
  · exact hf x h
  · exact hv
  · exact hb x h

theorem Sfun_e0 {m:ℕ} (fixed base:List (Vec (m+1))) (hlen:fixed.length+base.length=m) :
    Sfun fixed base (basisVec 0)=(-1:ℚ)^fixed.length*lowerDet (fixed++base) := by
  rw [Sfun_apply]
  change detLift (m+1) (wedgeProd fixed*basisWedge 0*wedgeProd base)=_
  rw [move_e0,mul_assoc,det_sign,mul_assoc,←wedgeProd_append,det_e0 _ (by simpa using hlen)]

theorem Sfun_formula {m:ℕ} (fixed base:List (Vec (m+1))) (v:Vec (m+1))
    (hlen:fixed.length+base.length=m) (hf:∀ x∈fixed,x 0=0) (hb:∀ x∈base,x 0=0) :
    Sfun fixed base v=(-1:ℚ)^fixed.length*v 0*lowerDet (fixed++base) := by
  have h:=congrArg (Sfun fixed base) (basis_expansion v)
  rw [map_sum] at h
  rw [←h]
  simp only [map_smul,smul_eq_mul,Fin.sum_univ_succ,Sfun_e0 fixed base hlen]
  have hzero : ∑ i:Fin m,v i.succ*Sfun fixed base (basisVec i.succ)=0 := by
    apply Finset.sum_eq_zero
    intro i _
    rw [Sfun_lower_zero fixed base _ hlen hf hb (basisVec_succ_zero m i),mul_zero]
  rw [hzero,add_zero]
  ring

def Pfun {m:ℕ} (fixed base:List (Vec (m+1))) (v w:Vec (m+1)) : ℚ :=
  detLift (m+1) (wedgeProd fixed*wedge v*wedge w*orderedCoeff (base.map wedge) (base.length-1))

theorem Pfun_diag {m:ℕ} (fixed base:List (Vec (m+1))) (v:Vec (m+1)) :
    Pfun fixed base v v=0 := by
  unfold Pfun
  rw [mul_assoc (wedgeProd fixed),show wedge v*wedge v=0 from ExteriorAlgebra.ι_sq_zero (R:=ℚ) v,
    mul_zero,zero_mul,map_zero]

theorem Pfun_swap {m:ℕ} (fixed base:List (Vec (m+1))) (v w:Vec (m+1)) :
    Pfun fixed base v w= -Pfun fixed base w v := by
  unfold Pfun
  rw [mul_assoc (wedgeProd fixed),wedge_anti v w,mul_neg,neg_mul,map_neg,←mul_assoc]

theorem Pfun_e0 {m:ℕ} (fixed base:List (Vec (m+1))) (v:Vec (m+1)) :
    Pfun fixed base (basisVec 0) v=(-1:ℚ)^fixed.length*Rfun fixed base v := by
  unfold Pfun
  change detLift (m+1) (wedgeProd fixed*basisWedge 0*wedge v*orderedCoeff (base.map wedge) (base.length-1))=_
  rw [move_e0,mul_assoc ((-1:Ext (m+1))^fixed.length),mul_assoc ((-1:Ext (m+1))^fixed.length),det_sign,Rfun_apply]

theorem Pfun_lower_zero {m:ℕ} (fixed base:List (Vec (m+1))) (v w:Vec (m+1))
    (hlen:fixed.length+base.length=m) (hbase:0<base.length)
    (hf:∀ x∈fixed,x 0=0) (hb:∀ x∈base,x 0=0) (hv:v 0=0) (hw:w 0=0) :
    Pfun fixed base v w=0 := by
  unfold Pfun
  rw [orderedCoeff_choose,list_sum_left_mul,map_list_sum]
  simp only [List.map_map,Function.comp_def]
  apply list_sum_map_zero
  intro ws hws
  have he:wedgeProd fixed*wedge v*wedge w*(ws.map wedge).prod =
      wedgeProd (fixed++[v,w]++ws) := by
    rw [wedgeProd_append,wedgeProd_append]
    simp only [wedgeProd,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
    noncomm_ring
  rw [he]
  have hwslen:=choose_length hws
  apply det_zero_coord _ (by simp [hwslen]; omega)
  intro x hx
  simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with (h|rfl|rfl)|h
  · exact hf x h
  · exact hv
  · exact hw
  · exact hb x (choose_mem_subset hws x h)

theorem pair_projection {m:ℕ} (fixed base:List (Vec (m+1))) (f:PolyVec (m+1)) :
    detLift (m+1) (wedgeProd fixed*(pairVec f).coeff 1*
      orderedCoeff (base.map wedge) (base.length-1)) =
      ∑ i:Fin (m+1),∑ j:Fin (m+1),
        FMPAlgebra.linSum (f i*FMPAlgebra.sumPoly (f j))*Pfun fixed base (basisVec i) (basisVec j) := by
  let T : Ext (m+1)→ₗ[ℚ]ℚ :=
    (detLift (m+1)).comp ((LinearMap.mulRight ℚ (orderedCoeff (base.map wedge) (base.length-1))).comp
      (LinearMap.mulLeft ℚ (wedgeProd fixed)))
  have hT (z:Ext (m+1)) : T z = detLift (m+1) (wedgeProd fixed*z*orderedCoeff (base.map wedge) (base.length-1)) := rfl
  rw [←hT,pairVec_linear,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [←Algebra.smul_def,map_smul,smul_eq_mul,hT]
  unfold Pfun basisWedge
  simp only [mul_assoc]

theorem pairLin_sub (P Q:ℚ[X]) : FMPAlgebra.linSum (P-Q)=FMPAlgebra.linSum P-FMPAlgebra.linSum Q := by
  unfold FMPAlgebra.linSum
  rw [FMPAlgebra.sumPoly_sub,Polynomial.coeff_sub]

theorem pair_projection_formula {m:ℕ} (fixed base:List (Vec (m+1))) (f:PolyVec (m+1))
    (hlen:fixed.length+base.length=m) (hbase:0<base.length)
    (hf:∀ x∈fixed,x 0=0) (hb:∀ x∈base,x 0=0) :
    detLift (m+1) (wedgeProd fixed*(pairVec f).coeff 1*
      orderedCoeff (base.map wedge) (base.length-1)) =
      (-1:ℚ)^fixed.length*∑ i:Fin m,Rcof fixed base i*
        FMPAlgebra.linSum (f 0*FMPAlgebra.sumPoly (f i.succ)-f i.succ*FMPAlgebra.sumPoly (f 0)) := by
  rw [pair_projection,Fin.sum_univ_succ,Fin.sum_univ_succ]
  rw [Pfun_diag,mul_zero,zero_add]
  have h (i:Fin m) :
      (∑ j:Fin (m+1),FMPAlgebra.linSum (f i.succ*FMPAlgebra.sumPoly (f j))*
        Pfun fixed base (basisVec i.succ) (basisVec j)) =
        FMPAlgebra.linSum (f i.succ*FMPAlgebra.sumPoly (f 0))*
        ( -((-1:ℚ)^fixed.length*Rcof fixed base i)) := by
    rw [Fin.sum_univ_succ,Pfun_swap fixed base (basisVec i.succ) (basisVec 0),Pfun_e0]
    have hz : ∑ j:Fin m,FMPAlgebra.linSum (f i.succ*FMPAlgebra.sumPoly (f j.succ))*
        Pfun fixed base (basisVec i.succ) (basisVec j.succ)=0 := by
      apply Finset.sum_eq_zero
      intro j _
      rw [Pfun_lower_zero _ _ _ _ hlen hbase hf hb (basisVec_succ_zero m i) (basisVec_succ_zero m j),mul_zero]
    rw [hz,add_zero]
    rfl
  rw [Finset.sum_congr rfl (fun i _=>h i)]
  simp only [Pfun_e0,Rcof,pairLin_sub,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Full scalar first-coefficient formula, with the cofactor row equations supplied by
`Rcof_fixed_relation` and `Rcof_base_relation`. -/
theorem mixedContinuation_cofactor {m:ℕ} (fixed:List (PolyVec (m+1))) (base:List (Vec (m+1)))
    (f:PolyVec (m+1)) (q:ℕ) (hq:2≤q) (hlen:fixed.length+q=m+1) (hb:base.length+1=q)
    (hfixed:∀ b∈fixed,evalVec b 0 0=0) (hbase:∀ b∈base,b 0=0) :
    (mixedContinuation fixed base f q).coeff 1 =
      (-1:ℚ)^fixed.length*
        (FMPAlgebra.linSum (f 0)*lowerDet ((fixed.map (fun b=>evalVec b 0))++base)+
         ∑ i:Fin m,Rcof (fixed.map (fun b=>evalVec b 0)) base i*
           FMPAlgebra.linSum (f 0*FMPAlgebra.sumPoly (f i.succ)-f i.succ*FMPAlgebra.sumPoly (f 0))) := by
  let B:=fixed.map (fun b=>evalVec b 0)
  have hB:∀ b∈B,b 0=0:=by intro b hb; obtain ⟨c,hc,rfl⟩:=List.mem_map.mp hb; exact hfixed c hc
  have hLen:B.length+base.length=m:=by simp [B]; omega
  have hBlen:B.length=fixed.length:=by simp [B]
  have h1:q-1=(base.map wedge).length:=by simp; omega
  have h2:q-2=base.length-1:=by omega
  rw [mixedContinuation_linear _ _ _ _ hq (by omega),h1,orderedCoeff_full,h2,sumVec_linear]
  have he : (fixed.map (fun b=>wedge (evalVec b 0))).prod=wedgeProd B:=by simp [B,wedgeProd,List.map_map,Function.comp_def]
  rw [he,mul_add,map_add,←mul_assoc (wedgeProd B),←mul_assoc (wedgeProd B)]
  change Sfun B base (fun i=>FMPAlgebra.linSum (f i))+
    detLift (m+1) (wedgeProd B*(pairVec f).coeff 1*orderedCoeff (base.map wedge) (base.length-1))=_
  rw [Sfun_formula B base _ hLen hB hbase,pair_projection_formula B base f hLen (by omega) hB hbase,hBlen]
  ring

#print axioms mixedContinuation_cofactor
end
end FMPPolyExterior
