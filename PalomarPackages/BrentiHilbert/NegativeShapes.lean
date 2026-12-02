module
public import NearShapes

@[expose] public section
open Finset Polynomial
namespace BrentiHilbert

theorem Dcol_zero_mem (μ:YoungDiagram) (h:Dcol μ=0) (a:Cell μ) : a.val.2=0 := by
  by_contra hn
  have hm:a.val∈outsideCol μ:=mem_filter.mpr ⟨a.property,hn⟩
  have hp:0<Dcol μ:=card_pos.mpr ⟨a.val,hm⟩
  omega

theorem outside_col_unique (μ:YoungDiagram) (h:Dcol μ=1) (a b:Cell μ)
    (ha:a.val.2≠0) (hb:b.val.2≠0) : a=b := by
  have h' : (outsideCol μ).card=1:=h
  obtain ⟨c,hc⟩:=card_eq_one.mp h'
  apply Subtype.ext
  have hma:a.val∈outsideCol μ:=mem_filter.mpr ⟨a.property,ha⟩
  have hmb:b.val∈outsideCol μ:=mem_filter.mpr ⟨b.property,hb⟩
  rw [hc,mem_singleton] at hma hmb
  exact hma.trans hmb.symm

theorem col_desc_of_both_in (μ:YoungDiagram) (T:Standard μ) (k:Fin (μ.card-1))
    (ha:colAt μ T (prevIdx μ k)=0) (hb:colAt μ T (nextIdx μ k)=0) :
    Descends μ T k := by
  by_contra hn
  let a:=T.val.symm (prevIdx μ k)
  let b:=T.val.symm (nextIdx μ k)
  have hle:b≤a:=⟨le_of_not_gt hn,by exact hb.le.trans ha.ge⟩
  have h:=T.property hle
  simp [a,b,prevIdx,nextIdx] at h

theorem col_only_desc (μ:YoungDiagram) (h:Dcol μ=0) (T:Standard μ) :
    desc μ T=μ.card-1 := by
  unfold desc descentSet
  have he : (univ.filter (Descends μ T))=univ:=filter_eq_self.mpr (fun k _=>
      col_desc_of_both_in μ T k (Dcol_zero_mem μ h _) (Dcol_zero_mem μ h _))
  rw [he,card_univ,Fintype.card_fin]

theorem outside_col_mem (μ:YoungDiagram) (h:0<Dcol μ) : ∃a:Cell μ,a.val.2≠0 := by
  obtain ⟨a,ha⟩:=card_pos.mp h
  obtain ⟨h1,h2⟩:=mem_filter.mp ha
  exact ⟨⟨a,h1⟩,h2⟩

theorem near_col_desc (μ:YoungDiagram) (H:Dcol μ=1) (T:Standard μ) :
    desc μ T=μ.card-2 := by
  obtain ⟨c,hc⟩:=outside_col_mem μ (by omega)
  have hrow:c.val.1=0:=by
    let o:Cell μ:=⟨(0,c.val.2),μ.up_left_mem (Nat.zero_le _) (le_refl _) c.property⟩
    have he:=outside_col_unique μ H c o hc hc
    exact congrArg (fun z:Cell μ=>z.val.1) he
  let orig:Cell μ:=⟨(0,0),μ.up_left_mem (Nat.zero_le _) (Nat.zero_le _) c.property⟩
  have hlt:T.val orig<T.val c:=lt_of_le_of_ne (T.property ⟨Nat.zero_le _,Nat.zero_le _⟩)
      (fun he=>hc (congrArg (fun z:Cell μ=>z.val.2) (T.val.injective he)).symm)
  let k0:Fin (μ.card-1):=⟨(T.val c).val-1,by
    have: (T.val c).val<μ.card:=(T.val c).isLt
    change (T.val orig).val<(T.val c).val at hlt
    omega⟩
  have hk0:nextIdx μ k0=T.val c:=by
    apply Fin.ext
    change (T.val c).val-1+1=(T.val c).val
    have h:(T.val orig).val<(T.val c).val:=hlt
    omega
  have hiff:∀k:Fin (μ.card-1),¬Descends μ T k↔k=k0:=by
    intro k
    constructor
    · intro hn
      by_contra hk
      let a:=T.val.symm (prevIdx μ k)
      let b:=T.val.symm (nextIdx μ k)
      have hb:b.val.2=0:=by
        by_contra h
        have he:=outside_col_unique μ H b c h hc
        have hidx:nextIdx μ k=T.val c:=by rw [←he];simp [b]
        rw [←hk0] at hidx
        exact hk (Fin.ext (by have hh:=congrArg Fin.val hidx;change k.val+1=k0.val+1 at hh;omega))
      by_cases ha:a.val.2=0
      · exact hn (col_desc_of_both_in μ T k ha hb)
      · have he:a=c:=outside_col_unique μ H a c ha hc
        have hr:a.val.1=0:=by rw [he,hrow]
        have hrb: b.val.1=0:=by have hh: b.val.1≤a.val.1:=le_of_not_gt hn;omega
        have hcell:b=orig:=Subtype.ext (Prod.ext hrb hb)
        have hi:prevIdx μ k=T.val c:=by rw [←he];simp [a]
        have hj:nextIdx μ k=T.val orig:=by rw [←hcell];simp [b]
        have hh:prevIdx μ k<nextIdx μ k:=by simp [prevIdx,nextIdx]
        rw [hi,hj] at hh
        exact (not_lt_of_gt hlt hh)
    · rintro rfl hh
      have ht:rowAt μ T (nextIdx μ k0)=0:=by rw [rowAt,hk0,Equiv.symm_apply_apply,hrow]
      unfold Descends at hh
      rw [ht] at hh
      omega
  have hcomp:(univ.filter (fun k:Fin (μ.card-1)=>¬Descends μ T k))={k0}:=by
    ext k
    simp [hiff]
  have hsum:=Finset.card_filter_add_card_filter_not (s:=(univ:Finset (Fin (μ.card-1)))) (Descends μ T)
  rw [hcomp,card_singleton,card_univ,Fintype.card_fin] at hsum
  unfold desc descentSet
  omega

theorem not_hilbert_col (μ:YoungDiagram) (hd:7≤μ.card) (h:Dcol μ=0) :
    ¬MacaulayAt μ.card (schurSpecialization μ) := by
  rw [←hilbertAt_iff_macaulay,specialization_eq_descPoly]
  have hdesc:∀i,descFun μ i=μ.card-1:=fun i=>col_only_desc μ h _
  have hcount:=col_shape_one μ h
  have hsum: (∑ i:Fin (fcount μ),descFun μ i)=μ.card-1:=by simp [hdesc,hcount]
  have htri:=tri_card (fcount μ)
  have hineq:Fintype.card (Tri (fcount μ)) < ∑ i:Fin (fcount μ),descFun μ i:=by
    rw [hsum,hcount] at *
    omega
  have hh:μ.card=μ.card-1+1:=by omega
  exact hh ▸ large_descents_not_hilbert (μ.card-1) _ hineq

theorem not_hilbert_near_col (μ:YoungDiagram) (hd:7≤μ.card) (h:Dcol μ=1) :
    ¬MacaulayAt μ.card (schurSpecialization μ) := by
  rw [←hilbertAt_iff_macaulay,specialization_eq_descPoly]
  have hdesc:∀i,descFun μ i=μ.card-2:=fun i=>near_col_desc μ h _
  have hcount:=near_col_count μ h
  have hsum: (∑ i:Fin (fcount μ),descFun μ i)=(μ.card-1)*(μ.card-2):=by simp [hdesc,hcount]
  have htri:=tri_card (fcount μ)
  have hineq:Fintype.card (Tri (fcount μ)) < ∑ i:Fin (fcount μ),descFun μ i:=by
    rw [hcount,show μ.card-1-1=μ.card-2 by omega] at htri
    rw [hsum,hcount]
    have hpos:0<(μ.card-1)*(μ.card-2):=Nat.mul_pos (by omega) (by omega)
    nlinarith
  have hh:μ.card=μ.card-1+1:=by omega
  exact hh ▸ large_descents_not_hilbert (μ.card-1) _ hineq

#print axioms not_hilbert_near_col
end BrentiHilbert
