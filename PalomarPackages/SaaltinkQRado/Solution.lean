module
public import QHallMatching
@[expose] public section
namespace QMatroidConnectivity
open FulcherCoord Module Submodule Classical
noncomputable section
variable {F V I:Type*} [hF:Field F] [hV:AddCommGroup V] [hM:Module F V] [hD:FiniteDimensional F V] [hI:Fintype I]

/-- Saaltink's Conjecture 1 with the literal basis-intersection nullity and
every-basis avoiding transversal. -/
theorem saaltink_qrado {r:Submodule F V→ℕ}(hr:QRank r) (X:I→Submodule F V) :
    (∃ T,QTransversal X T ∧ QIndependent r T) ↔
      ∀ J:Finset I,barNullity r (avoidIntersection X J)+J.card≤barNullity r ⊤ := by
  classical
  have htop:barNullity r (⊤:Submodule F V)=r ⊤:=by
    rw [barNullity_formula hr];unfold dim;rw [finrank_top];omega
  constructor
  · rintro ⟨T,hT,hTr⟩ J
    obtain ⟨hd,hHall⟩:=(qtransversal_iff_hall X T).mp hT
    have hrk:=hr.monotone (show T≤⊤ from le_top)
    have hJ:=hHall J
    have hdim:=finrank_sup_add_finrank_inf_eq T (avoidIntersection X J)
    have hsup:=finrank_le (T⊔avoidIntersection X J)
    have hcard:=Finset.card_le_univ J
    rw [barNullity_formula hr,htop]
    unfold QIndependent dim at *
    omega
  · intro h
    have hall:∀ J:Finset I,r ⊤+dim (avoidIntersection X J)-finrank F V+J.card≤r ⊤:=by
      intro J
      specialize h J
      rw [barNullity_formula hr,htop] at h
      exact h
    have hrk:Fintype.card I≤r ⊤:=by
      have h:=hall Finset.univ
      rw [Finset.card_univ] at h
      omega
    have hglobal:∀ J:Finset I,dim (avoidIntersection X J)+J.card≤finrank F V:=by
      intro J
      have h:=hall J
      omega
    obtain ⟨T,hT,hTr,hTd⟩:=qhall_full hr X hrk hglobal
    exact ⟨T,(qtransversal_iff_hall X T).mpr ⟨hTd,hT⟩,hTr⟩
#print axioms saaltink_qrado
end
end QMatroidConnectivity
