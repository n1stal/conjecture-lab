module
public import VolumeCoordinates
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Nat.Factorial.BigOperators
@[expose] public section
open Finset Filter
open scoped BigOperators Topology
namespace AbsoluteVolume
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.style.haveILetI false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option maxHeartbeats 3200000

theorem prod_head_reindex{m D:ℕ}(hmD:m*m≤ D)(f:ℕ→ℝ):
    (∏i∈headSet m D,f (gapIndex i))=∏k:Fin (negCount m-1),f (k.val+1):=by
  have hd:negCount m+posCount m≤ D:=(counts_sum m).trans_le hmD
  have head(i:Fin (D-1))(hi:i∈headSet m D):i.val<negCount m-1:=by
    have e:gapIndex i<negCount m:= (mem_filter.mp hi).2
    dsimp [gapIndex] at e;omega
  refine prod_bij (fun i hi=>(⟨i.val,head i hi⟩:Fin (negCount m-1))) ?_ ?_ ?_ ?_
  · simp
  · intro i hi j hj e
    exact Fin.ext (congrArg (fun k:Fin (negCount m-1)=>k.val) e)
  · intro k _
    have klt:=k.isLt
    let i:Fin (D-1):=⟨k.val,by omega⟩
    have hi:i∈headSet m D:=by
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      change k.val+1<negCount m
      omega
    exact ⟨i,hi,Fin.ext rfl⟩
  · intro i hi;rfl

theorem prod_tail_reindex{m D:ℕ}(hmD:m*m≤ D)(f:ℕ→ℝ):
    (∏i∈tailSet m D,f (D-gapIndex i))=∏k:Fin (posCount m-1),f (k.val+1):=by
  have hd:negCount m+posCount m≤ D:=(counts_sum m).trans_le hmD
  have tail(i:Fin (D-1))(hi:i∈tailSet m D):D-gapIndex i-1<posCount m-1:=by
    have h:D-posCount m<gapIndex i:=(mem_filter.mp hi).2
    have hiD:=gapIndex_lt i
    omega
  refine prod_bij (fun i hi=>(⟨D-gapIndex i-1,tail i hi⟩:Fin (posCount m-1))) ?_ ?_ ?_ ?_
  · simp
  · intro i hi j hj e
    have h:=congrArg Fin.val e
    have ilt:=gapIndex_lt i
    have jlt:=gapIndex_lt j
    have e':D-gapIndex i-1=D-gapIndex j-1:=h
    dsimp [gapIndex] at e' ilt jlt
    apply Fin.ext;omega
  · intro k _
    have klt:=k.isLt
    have pD:posCount m≤ D:=by omega
    let i:Fin (D-1):=⟨D-(k.val+1)-1,by omega⟩
    have iVal:gapIndex i=D-(k.val+1):=by dsimp [gapIndex,i];omega
    have hi:i∈tailSet m D:=by
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      change D-posCount m<gapIndex i
      rw [iVal];omega
    refine ⟨i,hi,?_⟩
    apply Fin.ext
    change D-gapIndex i-1=k.val
    rw [iVal];omega
  · intro i hi
    congr 1
    have h:=gapIndex_lt i
    change D-gapIndex i=(D-gapIndex i-1)+1
    omega

def headFactor(m n k:ℕ):ℝ:=((negCount m:ℝ)+(k:ℝ)/(n:ℝ))/((k:ℝ)*(1+1/(n:ℝ)))
def tailFactor(m n k:ℕ):ℝ:=((posCount m:ℝ)-(k:ℝ)/(n:ℝ))/((k:ℝ)*(1-1/(n:ℝ)))

theorem alpha_eq_count(m:ℕ):alpha m*(m:ℝ)=negCount m:=by rw [alpha,negCount_cast];ring
theorem alpha_add_eq_count(m:ℕ):(1+alpha m)*(m:ℝ)=posCount m:=by rw [posCount,Nat.cast_add,←alpha_eq_count];ring

theorem coeff_ratio_head{m n:ℕ}(hm:2≤ m)(hmn:m≤ n)(i:Fin (physDim m n-1))
    (hi:gapIndex i<negCount m):
    casCoeff m n i/outerCoeff m n i=headFactor m n (gapIndex i):=by
  let D:=physDim m n
  let j:=gapIndex i
  have jpos:0<(j:ℝ):=by exact_mod_cast gapIndex_pos i
  have nn:(2:ℝ)≤ n:=by exact_mod_cast hm.trans hmn
  have dR:(D:ℝ)=(m:ℝ)*(n:ℝ):=by exact_mod_cast dim_eq m n
  have e:casRate m n i=(j:ℝ)+(negCount m:ℝ)*(n:ℝ):=by
    unfold casRate
    change (j:ℝ)+(D:ℝ)*alpha m=_
    rw [dR,←alpha_eq_count];ring
  unfold casCoeff outerCoeff
  rw [e,rate_head hm i hi]
  change ((j:ℝ)+(negCount m:ℝ)*(n:ℝ))/(j:ℝ)/((j:ℝ)*(1+(n:ℝ))/(j:ℝ))=headFactor m n j
  unfold headFactor
  field_simp <;> ring

theorem coeff_ratio_tail{m n:ℕ}(hm:2≤ m)(hmn:m≤ n)(i:Fin (physDim m n-1))
    (hi:physDim m n-posCount m<gapIndex i):
    casCoeff m n i/outerCoeff m n i=tailFactor m n (physDim m n-gapIndex i):=by
  let D:=physDim m n
  let j:=gapIndex i
  let k:=D-j
  have jp:0<(j:ℝ):=by exact_mod_cast gapIndex_pos i
  have jlt:j<D:=gapIndex_lt i
  have kp:0<(k:ℝ):=by exact_mod_cast Nat.sub_pos_of_lt jlt
  have nn:(2:ℝ)≤ n:=by exact_mod_cast hm.trans hmn
  have dR:(D:ℝ)=(m:ℝ)*(n:ℝ):=by exact_mod_cast dim_eq m n
  have kR:(k:ℝ)=(D:ℝ)-(j:ℝ):=Nat.cast_sub jlt.le
  have e:casRate m n i=(posCount m:ℝ)*(n:ℝ)-(k:ℝ):=by
    unfold casRate
    change (j:ℝ)+(D:ℝ)*alpha m=_
    rw [kR,dR,←alpha_add_eq_count];ring
  unfold casCoeff outerCoeff
  rw [e,rate_tail hm hmn i hi]
  change ((posCount m:ℝ)*(n:ℝ)-(k:ℝ))/(j:ℝ)/(((n:ℝ)-1)*((D:ℝ)-(j:ℝ))/(j:ℝ))=tailFactor m n k
  rw [←kR]
  unfold tailFactor
  field_simp <;> ring

theorem coeff_ratio_center{m n:ℕ}(hm:2≤ m)(hmn:m≤ n)(i:Fin (physDim m n-1))
    (hi:central m (physDim m n) (gapIndex i)):
    casCoeff m n i/outerCoeff m n i=1:=by
  have e:casCoeff m n i=outerCoeff m n i:=by unfold casCoeff outerCoeff casRate;rw [rate_center hm i hi]
  rw [e,div_self (coeff_pos hm hmn i).ne']

theorem exact_outer_ratio{m n:ℕ}(hm:2≤ m)(hmn:m≤ n):
    outerVolume m n/volCAS m n=
      (∏k:Fin (negCount m-1),headFactor m n (k.val+1))*
      (∏k:Fin (posCount m-1),tailFactor m n (k.val+1)):=by
  let D:=physDim m n
  let f:=fun i:Fin (D-1)=>casCoeff m n i/outerCoeff m n i
  have hD:m*m≤ D:=by dsimp [D];rw [dim_eq];exact Nat.mul_le_mul_left m hmn
  have zpos:0<∏i,outerCoeff m n i:=prod_pos fun i _=>coeff_pos hm hmn i
  have cpos:0<∏i,casCoeff m n i:=prod_pos fun i _=>casCoeff_pos hm i
  have e:outerVolume m n/volCAS m n=∏i,f i:=by
    unfold outerVolume;rw [volCAS_eq hm hmn]
    unfold f
    rw [Finset.prod_div_distrib]
    simp only [div_eq_mul_inv,inv_inv];exact mul_comm _ _
  rw [e]
  have edges:(∏i,f i)=∏i∈edgeSet m D,f i:=by
    symm
    apply prod_subset (subset_univ _)
    intro i _ hi
    have h:central m D (gapIndex i):=by by_contra hn;exact hi (mem_filter.mpr ⟨mem_univ _,hn⟩)
    exact coeff_ratio_center hm hmn i h
  rw [edges,edge_union,Finset.prod_union (head_tail_disjoint hD)]
  have hprod:(∏i∈headSet m D,f i)=(∏k:Fin (negCount m-1),headFactor m n (k.val+1)):=by
    rw [←prod_head_reindex hD (headFactor m n)]
    apply prod_congr rfl;intro i hi
    exact coeff_ratio_head hm hmn i (mem_filter.mp hi).2
  have tprod:(∏i∈tailSet m D,f i)=(∏k:Fin (posCount m-1),tailFactor m n (k.val+1)):=by
    rw [←prod_tail_reindex hD (tailFactor m n)]
    apply prod_congr rfl;intro i hi
    exact coeff_ratio_tail hm hmn i (mem_filter.mp hi).2
  rw [hprod,tprod]

theorem headFactor_tendsto(m k:ℕ)(hk:0<k):
    Tendsto (fun n:ℕ=>headFactor m n k) atTop (𝓝 ((negCount m:ℝ)/(k:ℝ))):=by
  have h:=tendsto_const_div_atTop_nhds_zero_nat (k:ℝ)
  have h1:=tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)
  have kp:0<(k:ℝ):=by exact_mod_cast hk
  have u:Tendsto (fun n:ℕ=>(negCount m:ℝ)+(k:ℝ)/(n:ℝ)) atTop (𝓝 (negCount m:ℝ)):=by
    simpa using (tendsto_const_nhds.add h)
  have v:Tendsto (fun n:ℕ=>(k:ℝ)*(1+1/(n:ℝ))) atTop (𝓝 (k:ℝ)):=by
    simpa using ((tendsto_const_nhds (x:=(k:ℝ))).mul ((tendsto_const_nhds (x:=(1:ℝ))).add h1))
  exact u.div v kp.ne'

theorem tailFactor_tendsto(m k:ℕ)(hk:0<k):
    Tendsto (fun n:ℕ=>tailFactor m n k) atTop (𝓝 ((posCount m:ℝ)/(k:ℝ))):=by
  have h:=tendsto_const_div_atTop_nhds_zero_nat (k:ℝ)
  have h1:=tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)
  have kp:0<(k:ℝ):=by exact_mod_cast hk
  have u:Tendsto (fun n:ℕ=>(posCount m:ℝ)-(k:ℝ)/(n:ℝ)) atTop (𝓝 (posCount m:ℝ)):=by
    simpa using (tendsto_const_nhds.sub h)
  have v:Tendsto (fun n:ℕ=>(k:ℝ)*(1-1/(n:ℝ))) atTop (𝓝 (k:ℝ)):=by
    simpa using ((tendsto_const_nhds (x:=(k:ℝ))).mul ((tendsto_const_nhds (x:=(1:ℝ))).sub h1))
  exact u.div v kp.ne'

def limitConstant(m:ℕ):ℝ:=((negCount m:ℝ)^(negCount m)*(posCount m:ℝ)^(posCount m))/
  ((Nat.factorial (negCount m):ℝ)*(Nat.factorial (posCount m):ℝ))

theorem prod_factorial_const(k:ℕ)(hk:0<k):
    (∏i:Fin (k-1),(k:ℝ)/((i.val:ℝ)+1))=(k:ℝ)^k/(k.factorial:ℝ):=by
  rw [Finset.prod_div_distrib]
  simp only [Finset.prod_const,Fintype.card_fin,Finset.card_univ]
  have h:(∏i:Fin (k-1),((i.val:ℝ)+1))=((k-1).factorial:ℝ):=by
    rw [Fin.prod_univ_eq_prod_range (fun i:ℕ=>(i:ℝ)+1) (k-1)]
    exact_mod_cast Finset.prod_range_add_one_eq_factorial (k-1)
  rw [h]
  have e:k=k-1+1:=by omega
  have f:k.factorial=k*(k-1).factorial:=by
    conv_lhs=>rw [e,Nat.factorial_succ]
    congr 1
    omega
  rw [f,Nat.cast_mul]
  have p:(k:ℝ)^k=(k:ℝ)^(k-1)*(k:ℝ):=by rw [←pow_succ,show k-1+1=k by omega]
  rw [p]
  field_simp [show (k:ℝ)≠0 by exact_mod_cast hk.ne']

theorem outer_ratio_tendsto{m:ℕ}(hm:2≤ m):
    Tendsto (fun n:ℕ=>outerVolume m n/volCAS m n) atTop (𝓝 (limitConstant m)):=by
  have hq:0<negCount m:=negCount_pos hm
  have hp:0<posCount m:=by unfold posCount;omega
  have h:Tendsto (fun n:ℕ=>∏k:Fin (negCount m-1),headFactor m n (k.val+1)) atTop
      (𝓝 (∏k:Fin (negCount m-1),(negCount m:ℝ)/((k.val+1:ℕ):ℝ))):=
    tendsto_finsetProd univ fun i _=>headFactor_tendsto m _ (Nat.succ_pos _)
  have p:Tendsto (fun n:ℕ=>∏k:Fin (posCount m-1),tailFactor m n (k.val+1)) atTop
      (𝓝 (∏k:Fin (posCount m-1),(posCount m:ℝ)/((k.val+1:ℕ):ℝ))):=
    tendsto_finsetProd univ fun i _=>tailFactor_tendsto m _ (Nat.succ_pos _)
  have z:=h.mul p
  simp only [Nat.cast_add,Nat.cast_one,prod_factorial_const _ hq,prod_factorial_const _ hp] at z
  have l:(negCount m:ℝ)^(negCount m)/(negCount m).factorial*
      ((posCount m:ℝ)^(posCount m)/(posCount m).factorial)=limitConstant m:=by unfold limitConstant;ring
  rw [l] at z
  refine z.congr' ?_
  filter_upwards [eventually_ge_atTop m] with n hn
  exact (exact_outer_ratio hm hn).symm

#print axioms exact_outer_ratio
#print axioms outer_ratio_tendsto
end
end AbsoluteVolume
