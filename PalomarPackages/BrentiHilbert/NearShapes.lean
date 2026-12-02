module
public import Geometry

@[expose] public section
open Finset Polynomial
namespace BrentiHilbert

theorem Drow_zero_mem (μ:YoungDiagram) (h:Drow μ=0) (a:Cell μ) : a.val.1=0 := by
  by_contra hn
  have hm:a.val∈outsideRow μ:=mem_filter.mpr ⟨a.property,hn⟩
  have hpos:0<Drow μ:=card_pos.mpr ⟨a.val,hm⟩
  omega

theorem row_shape_one (μ:YoungDiagram) (h:Drow μ=0) : fcount μ=1 := by
  have hh:∀ a b:Cell μ,a≤b∨b≤a:=by
    intro a b
    have ha:=Drow_zero_mem μ h a
    have hb:=Drow_zero_mem μ h b
    rcases le_total a.val.2 b.val.2 with h|h
    · left;exact ⟨by omega,h⟩
    · right;exact ⟨by omega,h⟩
  have : Subsingleton (Standard μ) := ⟨fun T S=>by
    let e:Fin μ.card≃Fin μ.card:=T.val.symm.trans S.val
    have hmono:StrictMono e:=by
      intro i j hij
      have hcs: T.val.symm i≤T.val.symm j:=by
        rcases hh (T.val.symm i) (T.val.symm j) with h|h
        · exact h
        · have h' := T.property h
          simp at h'
          exact (not_le_of_gt hij h').elim
      exact lt_of_le_of_ne (S.property hcs) (fun he=>hij.ne (T.val.symm.injective (S.val.injective he)))
    have hm':StrictMono e.symm:=by
      intro i j hij
      apply hmono.lt_iff_lt.mp
      simpa using hij
    have heq:∀i,e i=i:=by
      intro i
      have ha:=StrictMono.id_le hmono i
      have hb:=StrictMono.id_le hm' (e i)
      simp only [id_eq,Equiv.symm_apply_apply] at ha hb
      exact le_antisymm hb ha
    apply Subtype.ext
    ext a
    simpa [e] using (congrArg Fin.val (heq (T.val a))).symm⟩
  unfold fcount
  exact Fintype.card_eq_one_iff.mpr ⟨rowMajor μ,fun _=>Subsingleton.elim _ _⟩

theorem col_shape_one (μ:YoungDiagram) (h:Dcol μ=0) : fcount μ=1 := by
  rw [←fcount_transpose μ]
  exact row_shape_one μ.transpose (Drow_transpose μ ▸ h)

theorem outside_row_unique (μ:YoungDiagram) (h:Drow μ=1) (a b:Cell μ)
    (ha:a.val.1≠0) (hb:b.val.1≠0) : a=b := by
  have h' : (outsideRow μ).card=1:=h
  obtain ⟨c,hc⟩:=card_eq_one.mp h'
  apply Subtype.ext
  have hma:a.val∈outsideRow μ:=mem_filter.mpr ⟨a.property,ha⟩
  have hmb:b.val∈outsideRow μ:=mem_filter.mpr ⟨b.property,hb⟩
  rw [hc,mem_singleton] at hma hmb
  exact hma.trans hmb.symm

theorem near_row_count (μ:YoungDiagram) (h:Drow μ=1) : fcount μ=μ.card-1 := by
  induction hn:μ.card using Nat.strong_induction_on generalizing μ with
  | ind n ih =>
    have hsum:=top_rowLen_sum μ
    have hrowpos:=rowLen_pos μ (by omega)
    by_cases hsmall:n≤2
    · have hn2:n=2:=by omega
      have hdc:Dcol μ=0:=by
        apply card_eq_zero.mpr
        ext a
        simp only [outsideCol,mem_filter,notMem_empty,iff_false,not_and]
        intro ha hnon
        have hcell:(0,a.2)∈μ:=μ.up_left_mem (Nat.zero_le _) (le_refl _) ha
        have hh:=YoungDiagram.mem_iff_lt_rowLen.mp hcell
        omega
      rw [col_shape_one μ hdc]
      omega
    · obtain ⟨c,hc⟩:=top_corner μ hrowpos (by omega)
      obtain ⟨e,he⟩:=outside_corner μ (by omega)
      have hne:c≠e:=by intro hh;exact he (hh ▸ hc)
      have huniv : (univ:Finset (Corner μ))={c,e} := by
        classical
        ext k
        simp only [mem_univ,mem_insert,mem_singleton,true_iff]
        by_cases hk:k.val.val.1=0
        · exact Or.inl (all_row_corners_eq μ k c hk hc)
        · exact Or.inr (Subtype.ext (outside_row_unique μ h k.val e.val hk he))
      rw [fcount_branch μ (by omega),huniv,sum_pair hne]
      have h1 : Drow (drop μ c)=1:=by rw [drop_Drow_exact,ite_eq_left hc,h]
      have h2 : Drow (drop μ e)=0:=by rw [drop_Drow_exact,ite_eq_right he,h]
      have hcard:=drop_card μ c
      rw [ih (drop μ c).card (by omega) (drop μ c) h1 rfl,row_shape_one _ h2]
      omega

theorem near_col_count (μ:YoungDiagram) (h:Dcol μ=1) : fcount μ=μ.card-1 := by
  rw [←fcount_transpose μ,←transpose_card μ]
  exact near_row_count μ.transpose (by rw [Drow_transpose];exact h)

theorem near_row_desc (μ:YoungDiagram) (H:Drow μ=1) (T:Standard μ) : desc μ T=1 := by
  have hb:=desc_le_Drow μ T
  obtain ⟨c,hc⟩:=outside_corner μ (by omega)
  let a:Cell μ:=⟨(0,0),μ.up_left_mem (Nat.zero_le _) (Nat.zero_le _) c.val.property⟩
  have hlt : T.val a<T.val c.val:=lt_of_le_of_ne (T.property ⟨Nat.zero_le _,Nat.zero_le _⟩)
    (fun he=>hc (congrArg (fun z:Cell μ=>z.val.1) (T.val.injective he)).symm)
  let k:Fin (μ.card-1):=⟨(T.val c.val).val-1,by have:= (T.val c.val).isLt;change (T.val a).val<(T.val c.val).val at hlt;omega⟩
  have he : nextIdx μ k=T.val c.val := by
    apply Fin.ext
    change (T.val c.val).val-1+1=(T.val c.val).val
    have hh:0<(T.val c.val).val:=lt_of_le_of_lt (Nat.zero_le _) hlt
    omega
  have hneq : T.val.symm (prevIdx μ k)≠c.val:=by
    intro hh
    have h0:prevIdx μ k=T.val c.val:=by rw [←hh,Equiv.apply_symm_apply]
    have h1:prevIdx μ k<nextIdx μ k:=by simp [prevIdx,nextIdx]
    rw [he,h0] at h1
    exact (lt_irrefl _) h1
  have hrow0:(T.val.symm (prevIdx μ k)).val.1=0:=by
    by_contra hh
    exact hneq (outside_row_unique μ H _ c.val hh hc)
  have hd : Descends μ T k:=by
    unfold Descends rowAt
    rw [hrow0,he,Equiv.symm_apply_apply]
    omega
  have hpos:0<desc μ T:=card_pos.mpr ⟨k,mem_filter.mpr ⟨mem_univ _,hd⟩⟩
  omega

theorem desc_row_shape (μ:YoungDiagram) (H:Drow μ=0) (T:Standard μ) : desc μ T=0 := by
  have h:=desc_le_Drow μ T
  omega

theorem hilbert_row (μ:YoungDiagram) (h:Drow μ=0) : MacaulayAt μ.card (schurSpecialization μ) := by
  rw [←hilbertAt_iff_macaulay,specialization_eq_descPoly]
  have hdesc:∀i,descFun μ i=0:=fun i=>desc_row_shape μ h _
  unfold descentPoly
  rw [show (∑ i:Fin (fcount μ),B μ.card (-(descFun μ i:ℤ)))=B μ.card 0 by
    simp [hdesc,row_shape_one μ h]]
  exact hilbert_B _

theorem hilbert_near_row (μ:YoungDiagram) (hn:7≤μ.card) (h:Drow μ=1) :
    MacaulayAt μ.card (schurSpecialization μ) := by
  rw [←hilbertAt_iff_macaulay,specialization_eq_descPoly]
  have he:descFun μ=(fun _=>1):=funext (fun i=>near_row_desc μ h _)
  rw [he]
  have hcard:=near_row_count μ h
  have hd: μ.card=μ.card-2+2:=by omega
  conv_lhs => skip
  exact (hd ▸ one_descent_hilbert (μ.card-2) (fcount μ) (by omega)) -- replaced below if needed

#print axioms near_row_count
end BrentiHilbert
