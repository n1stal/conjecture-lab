module
public import RadoAux
@[expose] public section
namespace Rado
open Set Finset Submodule Module
noncomputable section
set_option linter.unusedSectionVars false
universe u v
variable {K E:Type*} [Field K]

def Hall {I:Type u}{V:Type v} [AddCommGroup V] [Module K V]
    (z:E→V)(A:I→Finset E):Prop:=
  ∀S:Finset I,S.card≤finrank K (optionSpan (K:=K) z A S)

theorem vector_rado_aux (n:ℕ) (I:Type u) [Fintype I] [DecidableEq I]
    (V:Type v) [AddCommGroup V] [Module K V] [Module.Finite K V]
    (z:E→V)(A:I→Finset E)(hn:Fintype.card I=n)(hHall:Hall (K:=K) z A):
    ∃f:I→E,(∀ i,f i∈A i)∧LinearIndependent K (z∘f):=by
  classical
  induction n using Nat.strongRecOn generalizing I V with
  | ind n ih =>
    by_cases h0:n=0
    · have hEmpty:IsEmpty I:=Fintype.card_eq_zero_iff.mp (hn.trans h0)
      let f:I→E:=fun i=>hEmpty.false i |>.elim
      refine ⟨f,fun i=>(hEmpty.false i).elim,?_⟩
      rw [Fintype.linearIndependent_iff]
      exact fun c _ i=>(hEmpty.false i).elim
    have hN:0<n:=Nat.pos_of_ne_zero h0
    have hI:Nonempty I:=Fintype.card_pos_iff.mp (hn.symm ▸ hN)
    obtain ⟨i0⟩:=hI
    by_cases hOne:n=1
    · have hi:∀i:I,i=i0:=by
        obtain ⟨a,ha⟩:=Fintype.card_eq_one_iff.mp (hn.trans hOne)
        exact fun i=>(ha i).trans (ha i0).symm
      have hA:1≤finrank K (span K (z '' (A i0:Set E))):=by
        have H:=hHall {i0}
        unfold optionSpan at H
        rw [Finset.sup_singleton,Finset.card_singleton] at H
        exact H
      obtain ⟨e,he,hne⟩:∃e∈A i0,z e≠0:=by
        by_contra! h
        have hz:span K (z '' (A i0:Set E))≤⊥:=by
          apply span_le.mpr
          rintro _ ⟨e,he,rfl⟩
          rw [h e he]
          exact zero_mem _
        have hh:span K (z '' (A i0:Set E))=⊥:=le_bot_iff.mp hz
        rw [hh,finrank_bot] at hA
        omega
      refine ⟨fun _=>e,fun i=>by rw [hi i];exact he,?_⟩
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have hu:(univ:Finset I)={i0}:=by ext j;simp [hi j]
      rw [hu,Finset.sum_singleton] at hc
      have hz:c i0=0:=(smul_eq_zero.mp hc).resolve_right hne
      rwa [hi i]
    have hn2:1<n:=by omega
    obtain ⟨P,hP,hPn,hCase⟩:∃ P:Finset I,0<P.card∧P.card<n∧
        (finrank K (optionSpan (K:=K) z A P)=P.card ∨
          P.card=1 ∧ ∀ S:Finset I,0<S.card→S.card<n→S.card<finrank K (optionSpan (K:=K) z A S)) :=by
      by_cases ht:∃ P:Finset I,0<P.card∧P.card<n∧finrank K (optionSpan (K:=K) z A P)=P.card
      · obtain ⟨P,hp,hpn,heq⟩:=ht
        exact ⟨P,hp,hpn,Or.inl heq⟩
      · refine ⟨{i0},by simp,by simpa using hn2,Or.inr ⟨by simp,?_⟩⟩
        intro S hS hSn
        have h:=hHall S
        by_contra hn
        exact ht ⟨S,hS,hSn,by omega⟩
    let J:Type u:={i:I//i∈P}
    let J':Type u:={i:I//i∉P}
    have hJ:Fintype.card J=P.card:=Fintype.card_coe P
    have hJ':Fintype.card J'=n-P.card:=by
      unfold J'; rw [Fintype.card_subtype_compl,hn]
      exact congrArg (n-·) hJ
    have hHallP:Hall (K:=K) z (fun j:J=>A j.val):=by
      intro S
      rw [summap_eq]
      simpa using hHall (S.map ⟨Subtype.val,Subtype.val_injective⟩)
    obtain ⟨fA,hfA,hiA⟩:=ih (Fintype.card J) (by omega) J V z (fun j:J=>A j.val) rfl hHallP
    let T:=span K (range (z∘fA))
    have hT:finrank K T=P.card:=(finrank_span_eq_card hiA).trans hJ
    have hTle:T≤optionSpan (K:=K) z A P:=by
      apply span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact optionSpan_mem z A P i.property (hfA i)
    have hHallQ:Hall (K:=K) (T.mkQ∘z) (fun j:J'=>A j.val):=by
      intro S
      rw [optionSpan_map,summap_eq]
      let R:=S.map ⟨Subtype.val,Subtype.val_injective⟩
      change S.card≤finrank K ((optionSpan (K:=K) z A R).map T.mkQ)
      have hR:R.card=S.card:=Finset.card_map _
      have hDis:Disjoint P R:=by
        apply Finset.disjoint_left.mpr
        intro i hi hir
        obtain ⟨j,hj,rfl⟩:=Finset.mem_map.mp hir
        exact j.property hi
      have hUnion:(P∪R).card=P.card+S.card:=by rw [Finset.card_union_of_disjoint hDis,hR]
      rcases hCase with hTight|⟨hone,hSlack⟩
      · have htEq:T=optionSpan (K:=K) z A P:=by
          apply Submodule.eq_of_le_of_finrank_le hTle
          rw [hT,hTight]
        have h:=hHall (P∪R)
        rw [hUnion,optionSpan_union,←htEq] at h
        have hLoss:=map_rank_loss T (T⊔optionSpan (K:=K) z A R)
        rw [map_sup_drop,hT] at hLoss
        omega
      · by_cases hs:S.card=0
        · omega
        have hsub:R.card<n:=by
          have hu:=Finset.card_le_univ (P∪R)
          rw [hUnion,hn] at hu
          omega
        have hSlackR:=hSlack R (by omega) hsub
        have hLoss:=map_rank_loss T (optionSpan (K:=K) z A R)
        rw [hT,hone] at hLoss
        omega
    obtain ⟨fB,hfB,hiB⟩:=ih (Fintype.card J') (by omega) J' (V⧸T)
      (T.mkQ∘z) (fun j:J'=>A j.val) rfl hHallQ
    let e:J⊕J'≃I:=Equiv.sumCompl (fun i:I=>i∈P)
    let f:I→E:=Sum.elim fA fB ∘ e.symm
    have hf:∀i:I,f i∈A i:=by
      intro i
      by_cases hi:i∈P
      · simpa [f,e,Equiv.sumCompl_symm_apply_of_pos hi] using hfA ⟨i,hi⟩
      · simpa [f,e,Equiv.sumCompl_symm_apply_of_neg hi] using hfB ⟨i,hi⟩
    have hJoin:=indep_join_quotient T (z∘fA) (z∘fB) hiA (fun j=>subset_span ⟨j,rfl⟩) hiB
    have hComp:(z∘f)∘e=Sum.elim (z∘fA) (z∘fB):=by
      funext j;cases j <;> simp [f]
    exact ⟨f,hf,(linearIndependent_equiv e).mp (hComp.symm ▸ hJoin)⟩

theorem vector_rado {I:Type u}{V:Type v} [Fintype I] [DecidableEq I]
    [AddCommGroup V] [Module K V] [Module.Finite K V]
    (z:E→V)(A:I→Finset E)(hHall:Hall (K:=K) z A):
    ∃f:I→E,(∀ i,f i∈A i)∧LinearIndependent K (z∘f):=
  vector_rado_aux (Fintype.card I) I V z A rfl hHall

#print axioms vector_rado
end
end Rado
