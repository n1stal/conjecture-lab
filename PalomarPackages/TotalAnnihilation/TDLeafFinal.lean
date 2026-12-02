module
public import TDLeafBudget
public import TDMixedMain
@[expose] public section
namespace TotalAnnihilation
open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {V : Type*} [LinearOrder V]

theorem sum_indicator_const {S T:Finset V}(h:T⊆S)(c:ℕ):
    (∑v∈S,if v∈T then c else 0)=c*T.card:=by
  rw[←sum_filter]
  have he:S.filter (fun v=>v∈T)=T:=by
    ext v
    simp only[mem_filter, and_iff_right_iff_imp]
    exact fun hv=>h hv
  rw[he,sum_const]
  simp[mul_comm]

theorem sum_nonleafBudget {S:Finset V}{E:Finset (V×V)}(h:Good S E):
    ∑v∈S,nonleafBudget S E v=∑v∈S,degreeBudget S E v:=by
  unfold nonleafBudget
  rw[sum_add_distrib,←mul_sum,leafCount_sum h]
  have he:∀v∈S,degreeBudget S E v=
      (if v∈leaves S E then 0 else degreeBudget S E v)+(if v∈leaves S E then 5 else 0):=by
    intro v hv
    by_cases hl:v∈leaves S E
    · simp[hl,degreeBudget,(mem_filter.mp hl).2]
    · simp[hl]
  have hL:leaves S E⊆S:=filter_subset _ _
  conv_rhs => rw[sum_congr rfl he,sum_add_distrib,sum_indicator_const hL]

theorem LeafSelection.total_budget {S:Finset V}{E:Finset (V×V)}(Q:LeafSelection S E)
    (h:Good S E):
    6*Q.pre.card+2*Q.vars.card+weightSum Q.labels (liveNbr S E)
      ≤∑v∈S,degreeBudget S E v:=by
  classical
  have hs:=sum_le_sum (fun v hv=>Q.point_budget h hv)
  simp only[sum_add_distrib] at hs
  have hP:supports S E⊆S:=filter_subset _ _
  have hR:freeVerts S E⊆S:=sdiff_subset
  have hZ:leafStar S E⊆S:=(filter_subset _ _).trans hP
  have hB:leafBad S E⊆S:=(filter_subset _ _).trans hP
  have hU:Q.U⊆S:=Q.hU.trans hR
  have hA:Q.labels⊆S:=filter_subset _ _
  rw[sum_indicator_const hP,sum_indicator_const hR,sum_indicator_const hZ,
    sum_indicator_const hB,sum_indicator_const hU,sum_nonleafBudget h] at hs
  rw[←sum_filter] at hs
  have he:S.filter (fun v=>v∈Q.labels)=Q.labels:=by
    ext v
    simp only[mem_filter,and_iff_right_iff_imp]
    exact fun hv=>hA hv
  rw[he] at hs
  rw[one_mul] at hs
  change 6*(supports S E).card+2*(freeVerts S E).card+6*(leafStar S E).card+
      3*(leafBad S E).card+Q.U.card+weightSum Q.labels (liveNbr S E)≤_ at hs
  have hc:=Q.card_budget
  omega

theorem graph_weighted_total_domination (S:Finset V)(E:Finset (V×V))(h:Good S E):
    ∃D:Finset V,TD S E D ∧ 6*D.card≤∑v∈S,degreeBudget S E v:=by
  classical
  let Q:=leafSelection h
  obtain ⟨T,hTs,hT,hcard⟩:=mixed_cover Q.vars Q.labels (liveNbr S E)
      (fun _ hv=>Q.label_nb_subset h hv) (fun _ hv=>Q.label_nb_pos h hv)
  refine ⟨Q.pre∪T,⟨union_subset Q.pre_subset (hTs.trans Q.vars_subset),?_⟩,?_⟩
  · intro v hv
    by_cases hl:v∈Q.labels
    · obtain ⟨u,hu,ha⟩:=hT v hl
      exact ⟨u,mem_union_right _ hu,(nbr_mem h.1 _ _).1 (mem_filter.mp ha).1⟩
    · have hn:¬Disjoint (nbr S E v) Q.pre:=fun hd=>hl (mem_filter.mpr ⟨hv,hd⟩)
      obtain ⟨u,hu,hu'⟩:=not_disjoint_iff.mp hn
      exact ⟨u,mem_union_left _ hu',(nbr_mem h.1 _ _).1 hu⟩
  · have hu:=card_union_le Q.pre T
    have hB:=Q.total_budget h
    omega

theorem bounded_vizing (S:Finset V)(E:Finset (V×V))(d:ℕ)(h:Good S E)(hd:3≤d)
    (hmax:∀v∈S,deg S E v≤d):
    ∃D:Finset V,TD S E D∧E.card≤d*(S.card-D.card):=by
  obtain ⟨D,hD,hB⟩:=graph_weighted_total_domination S E h
  refine ⟨D,hD,?_⟩
  have hlocal:∀ v∈S,d*degreeBudget S E v+3*deg S E v≤6*d:=by
    intro v hv
    have hk:=hmax v hv
    unfold degreeBudget
    split_ifs with h1 h2
    · rw[h1]
      omega
    · rw[h2]
      omega
    · omega
  have hs:=sum_le_sum hlocal
  rw[sum_add_distrib,←mul_sum,←mul_sum,degree_sum h.1,sum_const] at hs
  simp only[nsmul_eq_mul] at hs
  have hc:=Nat.mul_le_mul_left d hB
  have hDle:=card_le_card hD.1
  have hdiff:S.card=D.card+(S.card-D.card):=by omega
  have hmul:d*S.card=d*D.card+d*(S.card-D.card):=by
    conv_lhs=>rw[hdiff,Nat.mul_add]
  nlinarith

#print axioms bounded_vizing
end TotalAnnihilation
