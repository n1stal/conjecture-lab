module
public import DuffusSandsChain

@[expose] public section
noncomputable section
namespace DuffusSands
open scoped BigOperators Classical
universe u
variable {α:Type u}[Fintype α][DecidableEq α][PartialOrder α]
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedTactic false

/-- The normalized exponential sum, an integer Laurent polynomial in q=√c. -/
def exponent (a:α):ℤ := (2:ℤ)*(u a:ℤ)-((ideals α).card:ℤ)

def score (q:ℝ)(α:Type u)[Fintype α][DecidableEq α][PartialOrder α]:ℝ :=
  ∑ a:α,q^(exponent a)

lemma exponent_min {a:α}(ha:a∈minima α):exponent a=(delta a:ℤ):=by
  have h := minimal_balance ha
  unfold exponent
  exact_mod_cast (show (2*u a:ℤ) - ((ideals α).card:ℤ)=(delta a:ℤ) by
    have h' : (2:ℤ)*(u a:ℤ)=((ideals α).card:ℤ)+(delta a:ℤ) := by exact_mod_cast h
    omega)

lemma score_min_extra (q:ℝ)(hq:0<q)(T:Finset α)(hT:T⊆nonmins α):
    (∑ a∈minima α,q^(delta a))+(∑ b∈T,q^(exponent b))≤score q α:=by
  classical
  have hdis:Disjoint (minima α) T:=by
    apply Finset.disjoint_left.mpr
    intro a ha ht
    exact (mem_nonmins.mp (hT ht)) ha
  have he:(∑ a∈minima α,q^(delta a))=∑ a∈minima α,q^(exponent a):=by
    apply Finset.sum_congr rfl
    intro a ha
    rw [exponent_min ha,zpow_natCast]
  rw [he,←Finset.sum_union hdis]
  unfold score
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun a _ _=>zpow_nonneg hq.le _)

lemma score_min (q:ℝ)(hq:0<q):
    (∑ a∈minima α,q^(delta a))≤score q α:=by
  simpa using score_min_extra q hq (∅:Finset α) (Finset.empty_subset _)

lemma card_parts : Fintype.card α=(minima α).card+(nonmins α).card:=by
  unfold nonmins
  have h:=Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (minima α))
  simpa [Nat.add_comm] using h.symm

lemma score_transport (p q:ℝ)(_hp:1<p)(_hpq:p≤q)
    (h:(Fintype.card α:ℝ)≤score p α)
    (H:∀ (s:Finset α)(z:α→ℤ), (s.card:ℝ)≤∑a∈s,p^(z a) →
      (s.card:ℝ)≤∑a∈s,q^(z a)):
    (Fintype.card α:ℝ)≤score q α:=by
  simpa [score] using H Finset.univ exponent (by simpa [score] using h)

lemma chain_u_least (hc:ResidChain α){b:α}(hb:b∈nonmins α)
    (hmin:∀ c∈nonmins α,b≤c):
    u b=∑ c∈nonmins α,principalWeight c:=by
  rw [chain_u hc hb]
  apply Finset.sum_congr rfl
  intro c hc'
  rw [ite_eq_left (hmin c hc')]

lemma second_nonmin_exists (hc:ResidChain α)(hd:2≤(nonmins α).card):
    ∃ b∈nonmins α,∃ c∈nonmins α,b≠c ∧
      (∀ x∈nonmins α,b≤x) ∧ (∀ x∈nonmins α,x≠b→c≤x):=by
  classical
  have hne:(nonmins α).Nonempty:=Finset.card_pos.mp (by omega)
  obtain ⟨b,hb,hmin⟩:=finite_chain_least (nonmins α) hne hc
  have hcard:((nonmins α).erase b).card=(nonmins α).card-1 :=
    Finset.card_erase_of_mem hb
  have hne':((nonmins α).erase b).Nonempty:=Finset.card_pos.mp (by omega)
  have hchain:∀ x∈(nonmins α).erase b,∀ y∈(nonmins α).erase b,x≤y∨y≤x :=
    fun x hx y hy=>hc x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy)
  obtain ⟨c,hc',hcmin⟩:=finite_chain_least ((nonmins α).erase b) hne' hchain
  refine ⟨b,hb,c,Finset.mem_of_mem_erase hc',Ne.symm (Finset.mem_erase.mp hc').1,hmin,?_⟩
  intro x hx hxb
  exact hcmin x (Finset.mem_erase.mpr ⟨hxb,hx⟩)

lemma chain_u_second_one (hc:ResidChain α){b c:α}
    (hb:b∈nonmins α)(hc':c∈nonmins α)(hbc:b≠c)
    (hbmin:∀x∈nonmins α,b≤x)(hcmin:∀x∈nonmins α,x≠b→c≤x)
    (hw:∀x∈nonmins α,principalWeight x=1):
    u c=(nonmins α).card-1 := by
  classical
  rw [chain_u hc hc']
  have hf:(nonmins α).filter (fun x=>c≤x)=(nonmins α).erase b:=by
    ext x
    constructor
    · intro h
      obtain ⟨hx,hcx⟩:=Finset.mem_filter.mp h
      apply Finset.mem_erase.mpr
      refine ⟨?_,hx⟩
      intro he
      subst x
      exact hbc (le_antisymm (hbmin c hc') hcx)
    · intro hx
      obtain ⟨hne,hm⟩:=Finset.mem_erase.mp hx
      exact Finset.mem_filter.mpr ⟨hm,hcmin x hm hne⟩
  rw [←Finset.sum_filter,hf]
  calc
    _ = ∑ _x∈(nonmins α).erase b,1:=by
      apply Finset.sum_congr rfl
      intro x hx
      exact hw x (Finset.mem_of_mem_erase hx)
    _ = _:=by simp [Finset.card_erase_of_mem hb]

lemma predMin_eq_all {b:α}(h:(predMin b).card=(minima α).card):
    predMin b=minima α:=by
  apply Finset.eq_of_subset_of_card_le
  · exact Finset.filter_subset _ _
  · omega

lemma all_principal_one (hc:ResidChain α)
    (hAll:∀b∈nonmins α,(predMin b).card=(minima α).card):
    (ideals α).card=2^(minima α).card+(nonmins α).card ∧
      (∀a∈minima α,delta a=(nonmins α).card) ∧
      (∀b∈nonmins α,principalWeight b=1) := by
  classical
  have hw:∀b∈nonmins α,principalWeight b=1:=by
    intro b hb
    simp [principalWeight,hAll b hb]
  have hm : (ideals α).card=2^(minima α).card+(nonmins α).card:=by
    rw [chain_m hc]
    congr 1
    calc
      _ = ∑ _b∈nonmins α,1:=Finset.sum_congr rfl hw
      _ = _:=by simp
  refine ⟨hm,?_,hw⟩
  intro a ha
  rw [chain_delta hc ha]
  calc
    _ = ∑ _b∈nonmins α,1:=by
      apply Finset.sum_congr rfl
      intro b hb
      rw [predMin_eq_all (hAll b hb),ite_eq_left ha,hw b hb]
    _ = _:=by simp

/-- When all nonminimal elements require every minimum, the first
two nonminimal upper-filter counts are d and d−1. -/
lemma all_principal_first (hc:ResidChain α)(hd:1≤(nonmins α).card)
    (hAll:∀b∈nonmins α,(predMin b).card=(minima α).card):
    ∃b∈nonmins α,u b=(nonmins α).card:=by
  obtain ⟨b,hb,hmin⟩:=finite_chain_least (nonmins α) (Finset.card_pos.mp hd) hc
  have hw:=(all_principal_one hc hAll).2.2
  refine ⟨b,hb,?_⟩
  rw [chain_u_least hc hb hmin]
  calc
    _ = ∑ _c∈nonmins α,1:=Finset.sum_congr rfl hw
    _ = _:=by simp

lemma all_principal_first_two (hc:ResidChain α)(hd:2≤(nonmins α).card)
    (hAll:∀b∈nonmins α,(predMin b).card=(minima α).card):
    ∃b∈nonmins α,∃c∈nonmins α,b≠c∧u b=(nonmins α).card∧u c=(nonmins α).card-1:=by
  obtain ⟨b,hb,c,hc',hbc,hmin,hcmin⟩:=second_nonmin_exists hc hd
  have hw:=(all_principal_one hc hAll).2.2
  refine ⟨b,hb,c,hc',hbc,?_,chain_u_second_one hc hb hc' hbc hmin hcmin hw⟩
  rw [chain_u_least hc hb hmin]
  calc
    _ = ∑ _x∈nonmins α,1:=Finset.sum_congr rfl hw
    _ = _:=by simp

#print axioms score_min_extra
#print axioms all_principal_one
end DuffusSands
end
