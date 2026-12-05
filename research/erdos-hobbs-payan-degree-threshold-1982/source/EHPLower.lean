module
public import EHPLowerCounts
public import EHPUpper

@[expose] public section
namespace ErdosHobbsPayan1982
open Finset
open scoped Classical
namespace Lower
variable {t:ℕ}

lemma core_endpoint_card (ht:0<t)(i:Label t) :
    (coreBank (coreSet i)).card≤2*t^8 := by
  have hp:t^5≤t^8 := pow_le_pow_right₀ (by omega) (by decide)
  exact (coreBank_card _).trans ((coreSet_card i).trans (Nat.mul_le_mul_left _ hp))

lemma core_mode_card (Q:Mode t) : (coreBank (modeSet Q)).card≤9*t^8 :=
  (coreBank_card _).trans (modeSet_card Q)

lemma private_degree (ht:0<t)(i:Label t)(k:Fin (t^8)) :
    (closedNbr (graph t) (pv i k)).card≤30*t^8 := by
  classical
  let P:=privateBank i
  let X:=coreBank (coreSet i)
  let Y:=yBank i
  have hsub : closedNbr (graph t) (pv i k)⊆(P∪X∪Y) := by
    intro v hv
    have hr := (closed_iff _ _).mp ((mem_closedNbr _).mp hv)
    rcases v with ⟨j,l⟩|(p|(⟨Q,j⟩|z))
    · change i=j at hr
      subst j
      exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_privateBank i l))))
    · exact mem_union.mpr (Or.inl (mem_union.mpr
        (Or.inr (mem_coreBank ((mem_coreSet i p).mpr hr)))))
    · change i=j at hr
      subst j
      exact mem_union.mpr (Or.inr (mem_yBank i Q))
    · exact False.elim hr
  have h1 : P.card≤t^8 := privateBank_card i
  have h2 : X.card≤2*t^8 := core_endpoint_card ht i
  have h3 : Y.card≤2*t^8 := yBank_card ht i
  have h4:=card_union_le P X
  have h5:=card_union_le (P∪X) Y
  exact (card_le_card hsub).trans (by omega)

lemma pair_degree (ht:0<t)(p:Pair t) :
    (closedNbr (graph t) (xv p)).card≤30*t^8 := by
  classical
  let P1:=privateBank p.1
  let P2:=privateBank p.2
  let X1:=coreBank (coreSet p.1)
  let X2:=coreBank (coreSet p.2)
  let Y:=auxBank t
  have hsub : closedNbr (graph t) (xv p)⊆((P1∪P2)∪(X1∪X2)∪Y) := by
    intro v hv
    have hr := (closed_iff _ _).mp ((mem_closedNbr _).mp hv)
    rcases v with ⟨i,k⟩|(q|(⟨Q,i⟩|⟨Q,R⟩))
    · change Endpoint i p at hr
      rcases hr with he|he
      · rw [he]
        exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl
          (mem_union.mpr (Or.inl (mem_privateBank p.1 k))))))
      · rw [he]
        exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl
          (mem_union.mpr (Or.inr (mem_privateBank p.2 k))))))
    · change Share p q at hr
      rcases hr with hp|hp
      · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inr
          (mem_union.mpr (Or.inl (mem_coreBank ((mem_coreSet _ _).mpr hp)))))))
      · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inr
          (mem_union.mpr (Or.inr (mem_coreBank ((mem_coreSet _ _).mpr hp)))))))
    · exact mem_union.mpr (Or.inr (mem_aux_y i Q))
    · exact mem_union.mpr (Or.inr (mem_aux_z Q R))
  have h1 : P1.card≤t^8 := privateBank_card p.1
  have h2 : P2.card≤t^8 := privateBank_card p.2
  have h3 : X1.card≤2*t^8 := core_endpoint_card ht p.1
  have h4 : X2.card≤2*t^8 := core_endpoint_card ht p.2
  have h5 : Y.card≤6*t^8 := auxBank_card ht
  have h6:=card_union_le P1 P2
  have h7:=card_union_le X1 X2
  have h8:=card_union_le (P1∪P2) (X1∪X2)
  have h9:=card_union_le ((P1∪P2)∪(X1∪X2)) Y
  exact (card_le_card hsub).trans (by omega)

lemma y_degree (ht:0<t)(Q:Mode t)(i:Label t) :
    (closedNbr (graph t) (yv Q i)).card≤30*t^8 := by
  classical
  let P:=privateBank i
  let X1:=coreBank (modeSet Q)
  let X2:=coreBank (coreSet i)
  let Y:=auxBank t
  have hsub : closedNbr (graph t) (yv Q i)⊆(P∪(X1∪X2)∪Y) := by
    intro v hv
    have hr := (closed_iff _ _).mp ((mem_closedNbr _).mp hv)
    rcases v with ⟨j,k⟩|(p|(⟨R,j⟩|⟨R,S⟩))
    · change j=i at hr
      subst j
      exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_privateBank i k))))
    · change InMode Q p∨Endpoint i p at hr
      rcases hr with hp|hp
      · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inr
          (mem_union.mpr (Or.inl (mem_coreBank ((mem_modeSet _ _).mpr hp)))))))
      · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inr
          (mem_union.mpr (Or.inr (mem_coreBank ((mem_coreSet _ _).mpr hp)))))))
    · exact mem_union.mpr (Or.inr (mem_aux_y j R))
    · exact mem_union.mpr (Or.inr (mem_aux_z R S))
  have h1 : P.card≤t^8 := privateBank_card i
  have h2 : X1.card≤9*t^8 := core_mode_card Q
  have h3 : X2.card≤2*t^8 := core_endpoint_card ht i
  have h4 : Y.card≤6*t^8 := auxBank_card ht
  have h5:=card_union_le X1 X2
  have h6:=card_union_le P (X1∪X2)
  have h7:=card_union_le (P∪(X1∪X2)) Y
  exact (card_le_card hsub).trans (by omega)

lemma z_degree (ht:0<t)(Q R:Mode t) :
    (closedNbr (graph t) (zv Q R)).card≤30*t^8 := by
  classical
  let X1:=coreBank (modeSet Q)
  let X2:=coreBank (modeSet R)
  let Y:=auxBank t
  have hsub : closedNbr (graph t) (zv Q R)⊆(X1∪X2∪Y) := by
    intro v hv
    have hr := (closed_iff _ _).mp ((mem_closedNbr _).mp hv)
    rcases v with p|(p|(⟨S,i⟩|⟨S,T⟩))
    · exact False.elim hr
    · change InMode Q p∨InMode R p at hr
      rcases hr with hp|hp
      · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl
          (mem_coreBank ((mem_modeSet _ _).mpr hp)))))
      · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inr
          (mem_coreBank ((mem_modeSet _ _).mpr hp)))))
    · exact mem_union.mpr (Or.inr (mem_aux_y i S))
    · exact mem_union.mpr (Or.inr (mem_aux_z S T))
  have h1 : X1.card≤9*t^8 := core_mode_card Q
  have h2 : X2.card≤9*t^8 := core_mode_card R
  have h3 : Y.card≤6*t^8 := auxBank_card ht
  have h4:=card_union_le X1 X2
  have h5:=card_union_le (X1∪X2) Y
  exact (card_le_card hsub).trans (by omega)

theorem graph_degree (ht:0<t)(v:Vtx t) :
    (closedNbr (graph t) v).card≤30*t^8 := by
  rcases v with ⟨i,k⟩|(p|(⟨Q,i⟩|⟨Q,R⟩))
  · exact private_degree ht i k
  · exact pair_degree ht p
  · exact y_degree ht Q i
  · exact z_degree ht Q R

theorem graph_order (t:ℕ) : t^13≤Fintype.card (Vtx t) := by
  have he : Fintype.card (Label t×Fin (t^8))=t^13 := by
    rw [Fintype.card_prod,card_label,Fintype.card_fin,←pow_add]
  change t^13≤Fintype.card ((Label t×Fin (t^8)) ⊕
      ((Pair t) ⊕ ((Mode t×Label t) ⊕ (Mode t×Mode t))))
  rw [Fintype.card_sum,he]
  omega

end Lower

/-- Actual finite graphs of order at least t^13 and max closed degree
at most 30t^8, with all inclusion-maximal cliques pairwise intersecting. -/
theorem degree_obstruction_family (t:ℕ)(ht:3≤t) :
    ∃ (α:Type)(ft:Fintype α)(de:DecidableEq α)(G:SimpleGraph α),
      @IntersectingMaxCliques α de G ∧
      t^13≤@Fintype.card α ft ∧
      ∀v,(@closedNbr α ft de G v).card≤30*t^8 := by
  refine ⟨Lower.Vtx t,inferInstance,inferInstance,Lower.graph t,
    Lower.graph_intersecting (by omega),Lower.graph_order t,?_⟩
  exact Lower.graph_degree (by omega)

theorem no_disjoint_max_independent_family (t:ℕ)(ht:3≤t) :
    ∃ (α:Type)(ft:Fintype α)(de:DecidableEq α)(G:SimpleGraph α),
      t^13≤@Fintype.card α ft ∧
      (∀v,(@closedNbr α ft de Gᶜ v).card≤30*t^8) ∧
      ¬ ∃A B:Finset α,MaxIndependent G A ∧ MaxIndependent G B ∧ Disjoint A B := by
  classical
  refine ⟨Lower.Vtx t,inferInstance,inferInstance,(Lower.graph t)ᶜ,
    Lower.graph_order t,?_,?_⟩
  · intro v
    simpa using Lower.graph_degree (by omega : 0<t) v
  · rintro ⟨A,B,hA,hB,hd⟩
    have hAc : MaxClique (Lower.graph t) A := by
      simpa using maxClique_compl_iff.mpr hA
    have hBc : MaxClique (Lower.graph t) B := by
      simpa using maxClique_compl_iff.mpr hB
    obtain ⟨v,hv⟩:=Lower.graph_intersecting (by omega : 0<t) A B hAc hBc
    exact (Finset.disjoint_left.mp hd) (mem_inter.mp hv).1 (mem_inter.mp hv).2

#print axioms degree_obstruction_family
#print axioms no_disjoint_max_independent_family
end ErdosHobbsPayan1982
