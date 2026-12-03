module
public import ClarisseConeOps
public import ClarisseBudgetSum

@[expose] public section
open Finset Matrix Complex PPTBoundary QubitCollar SchmidtTwo SchmidtK
open scoped BigOperators ComplexConjugate ComplexOrder
namespace ClarisseK2
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 1600000
variable {I:Type*}[Fintype I][DecidableEq I][Nonempty I]

def diagWeight (alpha:ℝ)(a:I→ℝ)(i:I):ℝ:=a i/(1+2*alpha*(a i)^2)
def edgeCross (alpha:ℝ)(a:I→ℝ)(i j:I):ℝ:=if i=j then 0 else alpha*a i*a j
def edgeCost (alpha:ℝ)(a:I→ℝ)(i j:I):ℝ:=
  edgeCross alpha a i j*diagWeight alpha a j/diagWeight alpha a i
def rowCost (alpha:ℝ)(a:I→ℝ)(i:I):ℝ:=∑j,edgeCost alpha a i j
def residualCost (alpha:ℝ)(a:I→ℝ)(i:I):ℝ:=1+alpha*(a i)^2-rowCost alpha a i

theorem diagWeight_pos {alpha:ℝ}{a:I→ℝ}(hα:0≤alpha)(ha:∀i,0<a i)(i:I):
    0<diagWeight alpha a i:=by
  have hp:=ha i
  unfold diagWeight;positivity
theorem edgeCross_symm (alpha:ℝ)(a:I→ℝ)(i j:I):edgeCross alpha a i j=edgeCross alpha a j i:=by
  by_cases h:i=j
  · simp [h]
  · simp [edgeCross,h,Ne.symm h,mul_comm,mul_left_comm,mul_assoc]
theorem edgeCross_nonneg {alpha:ℝ}{a:I→ℝ}(hα:0≤alpha)(ha:∀i,0<a i)(i j:I):
    0≤edgeCross alpha a i j:=by
  by_cases h:i=j
  · simp [edgeCross,h]
  · simp [edgeCross,h]
    exact mul_nonneg (mul_nonneg hα (ha i).le) (ha j).le
theorem edgeCost_nonneg {alpha:ℝ}{a:I→ℝ}(hα:0≤alpha)(ha:∀i,0<a i)(i j:I):
    0≤edgeCost alpha a i j:=by
  unfold edgeCost
  exact div_nonneg (mul_nonneg (edgeCross_nonneg hα ha i j) (diagWeight_pos hα ha j).le) (diagWeight_pos hα ha i).le

theorem residualCost_nonneg {alpha:ℝ}{a:I→ℝ}(hα:0≤alpha)(ha:∀i,0<a i)
    (hF:alphaF alpha (fun i=>a i^2)≤1)(i:I):
    0≤residualCost alpha a i:=by
  let f (j:I):ℝ:=alpha*(a j)^2/(1+2*alpha*(a j)^2)
  let m:ℝ:=1+2*alpha*(a i)^2
  have mpos:0<m:=by positivity
  have e(j:I)(hne:j≠i):edgeCost alpha a i j=m*f j:=by
    unfold edgeCost edgeCross diagWeight
    simp only [ite_eq_right (Ne.symm hne)]
    have hp:0<1+2*alpha*(a j)^2:=by positivity
    dsimp [m,f]
    field_simp [(ha i).ne',ne_of_gt mpos,ne_of_gt hp]
  have eq:rowCost alpha a i=m*(alphaF alpha (fun i=>a i^2)-f i):=by
    unfold rowCost
    have h0:edgeCost alpha a i i=0:=by simp [edgeCost,edgeCross]
    rw [←sum_erase univ h0]
    have he:(∑j∈univ.erase i,edgeCost alpha a i j)=∑j∈univ.erase i,m*f j:=by
      apply sum_congr rfl;intro j hj
      exact e j (mem_erase.mp hj).1
    rw [he,←mul_sum]
    have hsum:(∑j∈univ.erase i,f j)+f i=alphaF alpha (fun i=>a i^2):=sum_erase_add _ _ (mem_univ i)
    rw [show (∑j∈univ.erase i,f j)=alphaF alpha (fun i=>a i^2)-f i by linarith]
  have h:=mul_le_mul_of_nonneg_left (sub_le_sub_right hF (f i)) mpos.le
  have hm:m*(1-f i)=1+alpha*(a i)^2:=by
    dsimp [m,f]
    field_simp [ne_of_gt mpos]
    ring
  rw [hm,←eq] at h
  exact sub_nonneg.mpr h

/-- Bilinear expansion of a genuine two-term physical vector, with real coefficients. -/
theorem dyad_two_real (x y:ℝ)(v w:I×I→ℂ):
    dyad ((x:ℂ) •v+(y:ℂ) •w) ((x:ℂ) •v+(y:ℂ) •w)=
      x^2 •dyad v v+y^2 •dyad w w+(x*y) •dyad v w+(x*y) •dyad w v:=by
  ext p q
  simp [dyad_apply,Complex.real_smul,Pi.smul_apply,map_add,map_mul,Complex.conj_ofReal]
  push_cast
  ring

def edgeMat (alpha:ℝ)(a:I→ℝ)(i j:I):Mat I I:=
  edgeCost alpha a i j •dyad (diagBasis i) (diagBasis i)+
  edgeCost alpha a j i •dyad (diagBasis j) (diagBasis j)+
  edgeCross alpha a i j •dyad (diagBasis i) (diagBasis j)+
  edgeCross alpha a i j •dyad (diagBasis j) (diagBasis i)

theorem edgeMat_SN2 {alpha:ℝ}{a:I→ℝ}(hα:0≤alpha)(ha:∀i,0<a i)(i j:I):
    schmidtK 2 (edgeMat alpha a i j):=by
  let x:=Real.sqrt (edgeCost alpha a i j)
  let y:=Real.sqrt (edgeCost alpha a j i)
  have x0:0≤x:=Real.sqrt_nonneg _
  have y0:0≤y:=Real.sqrt_nonneg _
  have xs:x^2=edgeCost alpha a i j:=Real.sq_sqrt (edgeCost_nonneg hα ha _ _)
  have ys:y^2=edgeCost alpha a j i:=Real.sq_sqrt (edgeCost_nonneg hα ha _ _)
  have xy:x*y=edgeCross alpha a i j:=by
    have eq:edgeCost alpha a i j*edgeCost alpha a j i=(edgeCross alpha a i j)^2:=by
      unfold edgeCost
      rw [←edgeCross_symm alpha a i j]
      field_simp [(diagWeight_pos hα ha i).ne',(diagWeight_pos hα ha j).ne']
    have e:=Real.sqrt_mul (edgeCost_nonneg hα ha i j) (edgeCost alpha a j i)
    change Real.sqrt (edgeCost alpha a i j*edgeCost alpha a j i)=x*y at e
    rw [eq,Real.sqrt_sq_eq_abs,abs_of_nonneg (edgeCross_nonneg hα ha i j)] at e
    exact e.symm
  let v:I×I→ℂ:=(x:ℂ) •diagBasis i+(y:ℂ) •diagBasis j
  have hv:rankK 2 v:=by
    apply rankTwo_rankK (by decide)
    refine ⟨(x:ℂ) •(Pi.single i 1),(y:ℂ) •(Pi.single j 1),Pi.single i 1,Pi.single j 1,?_⟩
    unfold v diagBasis
    rw [coordRay_prod,coordRay_prod]
    ext p
    simp [prodVec,mul_assoc]
  have em:dyad v v=edgeMat alpha a i j:=by
    unfold v
    rw [dyad_two_real,xs,ys,xy]
    rfl
  rw [←em]
  exact SN2_ray _ hv

theorem corBlock_entries (f:I→I→ℝ):
    (∑i,∑j,f i j •dyad (diagBasis i) (diagBasis j))=
      (fun p q:I×I=>if p.1=p.2∧q.1=q.2 then (f p.1 q.1:ℂ) else 0) :=by
  ext p q
  rcases p with ⟨p,r⟩;rcases q with ⟨q,s⟩
  simp only [Matrix.sum_apply,Matrix.smul_apply,Complex.real_smul,dyad_apply,diagBasis,coordRay,Pi.single_apply,
    Prod.mk.injEq]
  by_cases hp:p=r <;> by_cases hq:q=s
  · subst r;subst s
    simp only [and_self,And.intro,ite_true]
    rw [sum_eq_single p]
    · simp only [ite_true]
      rw [sum_eq_single q]
      · simp
      · intro j _ hj;simp [Ne.symm hj]
      · simp
    · intro i _ hi
      apply sum_eq_zero;intro j _;simp [Ne.symm hi]
    · simp
  · simp only [hp,hq,and_false,ite_false]
    apply sum_eq_zero;intro i _
    apply sum_eq_zero;intro j _
    have h:¬(q=j∧s=j):=fun h=>hq (h.1.trans h.2.symm)
    simp [h]
  · simp only [hp,hq,false_and,ite_false]
    apply sum_eq_zero;intro i _
    apply sum_eq_zero;intro j _
    have h:¬(p=i∧r=i):=fun h=>hp (h.1.trans h.2.symm)
    simp [h]
  · simp only [hp,hq,false_and,ite_false]
    apply sum_eq_zero;intro i _
    apply sum_eq_zero;intro j _
    have h:¬(p=i∧r=i):=fun h=>hp (h.1.trans h.2.symm)
    simp [h]

theorem sparse_block_SN2 (a:I→ℝ)(alpha:ℝ)(hα:0≤alpha)(ha:∀i,0<a i)
    (hF:alphaF alpha (fun i=>a i^2)≤1):
    schmidtK 2 (diagPanel+alpha •dyad (diagVec a) (diagVec a)):=by
  let D:Mat I I:=∑i,rowCost alpha a i •dyad (diagBasis i) (diagBasis i)
  let C:Mat I I:=∑i,∑j,edgeCross alpha a i j •dyad (diagBasis i) (diagBasis j)
  let R:Mat I I:=∑i,residualCost alpha a i •dyad (diagBasis i) (diagBasis i)
  have es:(∑i,∑j,edgeMat alpha a i j)=D+D+C+C:=by
    unfold edgeMat
    simp_rw [sum_add_distrib]
    have e1:(∑i,∑j,edgeCost alpha a i j •dyad (diagBasis i) (diagBasis i))=D:=by
      unfold D rowCost
      apply sum_congr rfl;intro i _;rw [sum_smul]
    have e2:(∑i,∑j,edgeCost alpha a j i •dyad (diagBasis j) (diagBasis j))=D:=by
      rw [sum_comm]
      exact e1
    have e3:(∑i,∑j,edgeCross alpha a i j •dyad (diagBasis j) (diagBasis i))=C:=by
      rw [sum_comm]
      unfold C
      simp_rw [edgeCross_symm alpha a]
    rw [e1,e2,e3]
  have half:(1/2:ℝ) •(∑i,∑j,edgeMat alpha a i j)=D+C:=by
    rw [es]
    ext p q
    simp [Complex.real_smul]
    ring
  have rSN:schmidtK 2 R:=by
    apply SN2_sum
    intro i
    exact SNk_smul (SN2_ray _ (coordRank (i,i))) _ (residualCost_nonneg hα ha hF i)
  have esn:schmidtK 2 (D+C):=by
    rw [←half]
    apply SNk_smul
    · apply SN2_sum
      intro i
      exact SN2_sum _ (edgeMat_SN2 hα ha i)
    · norm_num
  have dr:D+R=∑i,(1+alpha*(a i)^2) •dyad (diagBasis i) (diagBasis i):=by
    unfold D R
    rw [←sum_add_distrib]
    apply sum_congr rfl;intro i _
    rw [←add_smul,show rowCost alpha a i+residualCost alpha a i=1+alpha*(a i)^2 by unfold residualCost;ring]
  have ds:(∑i,(1+alpha*(a i)^2) •dyad (diagBasis i) (diagBasis i))=
      ∑i,∑j,(if i=j then 1+alpha*(a i)^2 else 0) •dyad (diagBasis i) (diagBasis j):=by
    apply sum_congr rfl
    intro i _
    symm;rw [sum_eq_single i]
    · simp
    · intro j _ hj;simp [Ne.symm hj]
    · simp
  have combined:D+C+R=diagPanel+alpha •dyad (diagVec a) (diagVec a):=by
    rw [add_right_comm D C R,dr,ds]
    unfold C
    rw [←sum_add_distrib]
    simp_rw [←sum_add_distrib,←add_smul]
    have ef(i j:I):(if i=j then 1+alpha*(a i)^2 else 0)+edgeCross alpha a i j=
        (if i=j then 1 else 0)+alpha*a i*a j:=by
      by_cases h:i=j <;> simp [edgeCross,h,pow_two]
      ring
    simp_rw [ef]
    rw [corBlock_entries]
    ext p q
    by_cases hp:p.1=p.2 <;> by_cases hq:q.1=q.2
    · have he:p=q↔p.1=q.1:=by
        constructor
        · exact fun h=>congrArg Prod.fst h
        · intro h
          apply Prod.ext h
          rw [←hp,←hq,h]
      by_cases h:p=q
      · subst q
        simp [diagPanel,diagVec,hp,dyad_apply,Complex.real_smul,Matrix.diagonal_apply]
        push_cast
        ring
      · have h1:p.1≠q.1:=fun e=>h (he.mpr e)
        have h2:p.2≠q.2:=fun e=>h1 (hp.trans (e.trans hq.symm))
        simp [diagPanel,diagVec,hp,hq,h,h1,h2,dyad_apply,Complex.real_smul,Matrix.diagonal_apply]
        push_cast
        ring
    · have he:p≠q:=fun h=>hq (h ▸ hp)
      simp [diagPanel,diagVec,hp,hq,he,dyad_apply]
    · have he:p≠q:=fun h=>hp (h.symm ▸ hq)
      simp [diagPanel,diagVec,hp,hq,he,dyad_apply]
    · by_cases h:p=q <;> simp [diagPanel,diagVec,hp,hq,dyad_apply,Matrix.diagonal_apply,h]
  rw [←combined]
  exact SN2_add esn rSN

#print axioms sparse_block_SN2
end
end ClarisseK2

