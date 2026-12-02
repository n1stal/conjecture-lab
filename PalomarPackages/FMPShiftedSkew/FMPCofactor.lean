module
public import FMPMixedContinuation
public import FMPWedgeMinor
@[expose] public section
namespace FMPPolyExterior
open Polynomial FMPExterior FMPPolyRing
open scoped BigOperators Polynomial
noncomputable section

def wedgeProd {n:ℕ} (vs:List (Vec n)) : Ext n := (vs.map wedge).prod

def lowerVec {m:ℕ} (v:Vec (m+1)) : Vec m := fun i=>v i.succ

def lowerDet {m:ℕ} (vs:List (Vec (m+1))) : ℚ := listDet m (vs.map lowerVec)

theorem basisVec_zero (m:ℕ) : basisVec (0:Fin (m+1)) 0=1 := by simp [basisVec]

theorem basisVec_succ_zero (m:ℕ) (i:Fin m) :
    basisVec i.succ 0=0 := by simp [basisVec,Ne.symm (Fin.succ_ne_zero i)]

theorem basisVec_zero_succ (m:ℕ) (i:Fin m) :
    basisVec (0:Fin (m+1)) i.succ=0 := by simp [basisVec,Fin.succ_ne_zero]

theorem det_e0 {m:ℕ} (vs:List (Vec (m+1))) (hlen:vs.length=m) :
    detLift (m+1) (basisWedge (0:Fin (m+1))*wedgeProd vs)=lowerDet vs := by
  have he : basisWedge (0:Fin (m+1))*wedgeProd vs =
      (((basisVec (0:Fin (m+1)))::vs).map wedge).prod := rfl
  rw [he,det_prod _ (by simp [hlen])]
  let A : Matrix (Fin (m+1)) (Fin (m+1)) ℚ :=
    fun i j=>((basisVec (0:Fin (m+1)))::vs)[i.val]! j
  change A.det=lowerDet vs
  rw [Matrix.det_succ_row_zero,Fin.sum_univ_succ]
  have hA0 : A 0 0=1:=by simp [A,basisVec_zero]
  have hAs (i:Fin m) : A 0 i.succ=0:=by simp [A,basisVec_zero_succ]
  have hs : ∑ i:Fin m, (-1:ℚ)^i.succ.val * A 0 i.succ *
      Matrix.det (A.submatrix Fin.succ i.succ.succAbove)=0 := by
    apply Finset.sum_eq_zero
    intro i _
    rw [hAs,mul_zero,zero_mul]
  rw [hs,hA0]
  simp only [Fin.val_zero,pow_zero,one_mul,add_zero]
  unfold lowerDet listDet
  congr 1
  ext i j
  rw [Fin.succAbove_zero]
  change ((basisVec (0:Fin (m+1)))::vs)[i.succ.val]! j.succ=(vs.map lowerVec)[i.val]! j
  simp only [Fin.val_succ,List.getElem!_cons_succ]
  have hi:i.val<vs.length:=by omega
  rw [getElem!_pos vs i.val hi,getElem!_pos (vs.map lowerVec) i.val (by simpa using hi),List.getElem_map]
  rfl

theorem wedge_anti {n:ℕ} (v w:Vec n) : wedge v*wedge w=-(wedge w*wedge v) :=
  eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap (R:=ℚ) v w)

theorem move_e0 {m:ℕ} (fixed:List (Vec (m+1))) :
    wedgeProd fixed*basisWedge 0=(-1:Ext (m+1))^fixed.length*(basisWedge 0*wedgeProd fixed) := by
  unfold wedgeProd
  have h:=prod_move_right (fixed.map wedge) (basisWedge 0)
    (fun x hx=>by obtain ⟨v,hv,rfl⟩:=List.mem_map.mp hx; exact wedge_anti v (basisVec 0))
  simpa only [List.length_map] using h

theorem det_sign {n:ℕ} (r:ℕ) (z:Ext n) :
    detLift n ((-1:Ext n)^r*z)=(-1:ℚ)^r*detLift n z := by
  have h : (-1:Ext n)^r=algebraMap ℚ (Ext n) ((-1:ℚ)^r) := by rw [map_pow,map_neg,map_one]
  rw [h,←Algebra.smul_def,map_smul,smul_eq_mul]

theorem sign_commutes {n:ℕ} (r:ℕ) (z:Ext n) : Commute z ((-1:Ext n)^r) :=
  (Commute.neg_right (Commute.one_right z)).pow_right _

/-- Linear functional representing insertion after the leading coordinate basis vector. -/
def Rfun {m:ℕ} (fixed base:List (Vec (m+1))) : Vec (m+1)→ₗ[ℚ]ℚ :=
  (detLift (m+1)).comp ((LinearMap.mulRight ℚ (orderedCoeff (base.map wedge) (base.length-1))).comp
    ((LinearMap.mulLeft ℚ (basisWedge 0*wedgeProd fixed)).comp wedge))

theorem Rfun_apply {m:ℕ} (fixed base:List (Vec (m+1))) (v:Vec (m+1)) :
    Rfun fixed base v=detLift (m+1) (basisWedge 0*wedgeProd fixed*wedge v*
       orderedCoeff (base.map wedge) (base.length-1)) := rfl

def Rcof {m:ℕ} (fixed base:List (Vec (m+1))) (i:Fin m) : ℚ :=
  Rfun fixed base (basisVec i.succ)

theorem Rfun_expand {m:ℕ} (fixed base:List (Vec (m+1))) (v:Vec (m+1)) (hv:v 0=0) :
    Rfun fixed base v=∑ i:Fin m,v i.succ*Rcof fixed base i := by
  have he:=congrArg (Rfun fixed base) (basis_expansion v)
  rw [map_sum] at he
  rw [←he]
  simp only [map_smul,smul_eq_mul,Fin.sum_univ_succ,hv,zero_mul,zero_add,Rcof]

theorem Rfun_fixed_zero {m:ℕ} (fixed base:List (Vec (m+1))) (v:Vec (m+1)) (hv:v∈fixed) :
    Rfun fixed base v=0 := by
  have hz : wedgeProd fixed*wedge v=0 :=
    prod_member_zero_right _ (anti_wedges fixed) (List.mem_map.mpr ⟨v,hv,rfl⟩)
  rw [Rfun_apply,mul_assoc (basisWedge 0),hz,mul_zero,zero_mul,map_zero]

theorem Rfun_base_value {m:ℕ} (fixed base:List (Vec (m+1))) (j:Fin base.length)
    (hlen:fixed.length+base.length=m) :
    Rfun fixed base base[j.val]! = (-1:ℚ)^j.val*lowerDet (fixed++base) := by
  let J:Fin (base.map wedge).length:=⟨j.val,by simp [j.isLt]⟩
  have hm:=insert_minor_coeff (base.map wedge) (anti_wedges base) J
  have hget:(base.map wedge)[J.val]! = (wedge base[j.val]!) := by
    rw [getElem!_pos (base.map wedge) J.val J.isLt,getElem!_pos base j.val j.isLt,List.getElem_map]
  rw [hget] at hm
  simp only [List.length_map] at hm
  change wedge base[j.val]!*orderedCoeff (base.map wedge) (base.length-1)=
    (-1:Ext (m+1))^j.val*wedgeProd base at hm
  rw [Rfun_apply,mul_assoc (basisWedge 0*wedgeProd fixed),hm]
  rw [←mul_assoc, (sign_commutes j.val (basisWedge 0*wedgeProd fixed)).eq,mul_assoc,det_sign]
  rw [mul_assoc]
  have he : wedgeProd fixed*wedgeProd base=wedgeProd (fixed++base) := by simp [wedgeProd,List.map_append,List.prod_append]
  rw [he,det_e0 _ (by simp [hlen])]

theorem Rcof_fixed_relation {m:ℕ} (fixed base:List (Vec (m+1))) (v:Vec (m+1))
    (hv:v∈fixed) (h0:v 0=0) :
    ∑ i:Fin m,Rcof fixed base i*v i.succ=0 := by
  have h:=Rfun_expand fixed base v h0
  rw [Rfun_fixed_zero fixed base v hv] at h
  rw [Finset.sum_congr rfl (fun i _=>mul_comm _ _)]
  exact h.symm

theorem Rcof_base_relation {m:ℕ} (fixed base:List (Vec (m+1))) (j:Fin base.length)
    (hlen:fixed.length+base.length=m) (h0:base[j.val]! 0=0) :
    ∑ i:Fin m,Rcof fixed base i*base[j.val]! i.succ=(-1:ℚ)^j.val*lowerDet (fixed++base) := by
  have h:=Rfun_expand fixed base base[j.val]! h0
  rw [Rfun_base_value fixed base j hlen] at h
  rw [Finset.sum_congr rfl (fun i _=>mul_comm _ _)]
  exact h.symm

#print axioms Rcof_base_relation
#print axioms Rcof_fixed_relation
end
end FMPPolyExterior
