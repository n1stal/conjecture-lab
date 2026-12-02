module
public import PolynomialCoeff
@[expose] public section
namespace GenusTutteStep
open Classical Finset Matroid
noncomputable section
set_option linter.unusedSectionVars false
variable {E E':Type*} [Fintype E] [DecidableEq E] [Fintype E'] [DecidableEq E']
variable {k:ℕ}

theorem all_profile_counts_of_genus_eq
    (M:Matroid E)(M':Matroid E')(r:ℕ)(hr:M.eRank.toNat=r)(hr':M'.eRank.toNat=r)
    (hv:∀A:Tuple E k,ValidProfile r (genusProfile M A))
    (hv':∀A:Tuple E' k,ValidProfile r (genusProfile M' A))
    (he:genusTutte M k=genusTutte M' k) :
    ∀p:Test k→ℕ×ℕ,profileCount M k p=profileCount M' k p := by
  intro p
  by_cases hp:ValidProfile r p
  · by_contra h
    exact (genus_ne_of_profile_count M M' r hr hr' hv hv' p hp h) he
  · rw [profileCount_filter,profileCount_filter]
    have h₁:(univ.filter (fun A:Tuple E k=>genusProfile M A=p))=∅:=by
      apply eq_empty_iff_forall_notMem.mpr
      intro A ha
      simp only [mem_filter,mem_univ,true_and] at ha
      exact hp (ha ▸ hv A)
    have h₂:(univ.filter (fun A:Tuple E' k=>genusProfile M' A=p))=∅:=by
      apply eq_empty_iff_forall_notMem.mpr
      intro A ha
      simp only [mem_filter,mem_univ,true_and] at ha
      exact hp (ha ▸ hv' A)
    simp [h₁,h₂]

theorem genus_event_eq (M:Matroid E)(M':Matroid E')(r:ℕ)(hr:M.eRank.toNat=r)(hr':M'.eRank.toNat=r)
    (hv:∀A:Tuple E k,ValidProfile r (genusProfile M A))
    (hv':∀A:Tuple E' k,ValidProfile r (genusProfile M' A))
    (he:genusTutte M k=genusTutte M' k)
    (P:(Test k→ℕ×ℕ)→Prop) :
    Nat.card {A:Tuple E k // P (genusProfile M A)} =
    Nat.card {A:Tuple E' k // P (genusProfile M' A)} := by
  have hc:=all_profile_counts_of_genus_eq M M' r hr hr' hv hv' he
  let f:Tuple E k→(Test k→ℕ×ℕ):=genusProfile M
  let g:Tuple E' k→(Test k→ℕ×ℕ):=genusProfile M'
  let Q:Finset (Test k→ℕ×ℕ):=(univ.image f∪univ.image g).filter P
  have hQf(A:Tuple E k):f A∈Q ↔ P (f A):=by
    simp [Q,mem_image_of_mem f (mem_univ A)]
  have hQg(A:Tuple E' k):g A∈Q ↔ P (g A):=by
    simp [Q,mem_image_of_mem g (mem_univ A)]
  have h₁:=Finset.sum_card_fiberwise_eq_card_filter (univ:Finset (Tuple E k)) Q f
  have h₂:=Finset.sum_card_fiberwise_eq_card_filter (univ:Finset (Tuple E' k)) Q g
  have hsum:(∑p∈Q,(univ.filter (fun A:Tuple E k=>f A=p)).card)=
      ∑p∈Q,(univ.filter (fun A:Tuple E' k=>g A=p)).card:=by
    apply sum_congr rfl
    intro p _
    exact (profileCount_filter M p).symm.trans ((hc p).trans (profileCount_filter M' p))
  simp_rw [hQf] at h₁
  simp_rw [hQg] at h₂
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Fintype.card_subtype,Fintype.card_subtype]
  exact h₁.symm.trans (hsum.trans h₂)

end
end GenusTutteStep
