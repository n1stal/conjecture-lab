module
public import DuffusSandsLift

@[expose] public section
noncomputable section
namespace DuffusSands
open scoped BigOperators Classical
universe u
variable {α : Type u} [Fintype α] [DecidableEq α] [PartialOrder α]
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedTactic false

def residPrincipal (b : α) : Finset α := lowerCone b \ minima α

@[simp] lemma mem_residPrincipal {x b : α} :
    x∈residPrincipal b ↔ x∈nonmins α ∧ x≤b := by
  simp [residPrincipal, and_comm]

lemma residPrincipal_lower (b : α) : LowerResid (residPrincipal b) := by
  constructor
  · intro x hx
    exact (mem_residPrincipal.mp hx).1
  · intro x y hx hy hxy
    exact mem_residPrincipal.mpr ⟨hx,hxy.trans (mem_residPrincipal.mp hy).2⟩

lemma residPrincipal_nonempty {b : α} (hb : b∈nonmins α) :
    (residPrincipal b).Nonempty := ⟨b,mem_residPrincipal.mpr ⟨hb,le_rfl⟩⟩

lemma residPrincipal_injOn : Set.InjOn (residPrincipal (α:=α)) (↑(nonmins α):Set α) := by
  intro a ha b hb he
  have hia : a∈residPrincipal a := mem_residPrincipal.mpr ⟨ha,le_rfl⟩
  have hib : b∈residPrincipal b := mem_residPrincipal.mpr ⟨hb,le_rfl⟩
  rw [he] at hia
  rw [←he] at hib
  exact le_antisymm (mem_residPrincipal.mp hia).2 (mem_residPrincipal.mp hib).2

lemma principal_image_sub :
    (nonmins α).image residPrincipal ⊆ nonemptyResiduals α := by
  classical
  intro K hK
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hK
  exact Finset.mem_filter.mpr
    ⟨mem_residualIdeals.mpr (residPrincipal_lower b),residPrincipal_nonempty hb⟩

lemma residual_count_ge : (nonmins α).card ≤ (nonemptyResiduals α).card := by
  classical
  rw [←Finset.card_image_of_injOn residPrincipal_injOn]
  exact Finset.card_le_card principal_image_sub

def ResidChain (α : Type u) [Fintype α] [DecidableEq α] [PartialOrder α] : Prop :=
  ∀ b∈nonmins α, ∀ c∈nonmins α, b≤c ∨ c≤b

lemma resid_union {I K : Finset α} (hI:LowerResid I)(hK:LowerResid K) : LowerResid (I∪K) := by
  constructor
  · exact Finset.union_subset hI.1 hK.1
  · intro x y hx hy hxy
    rcases Finset.mem_union.mp hy with h|h
    · exact Finset.mem_union_left _ (hI.2 hx h hxy)
    · exact Finset.mem_union_right _ (hK.2 hx h hxy)

/-- A non-chain has a genuinely nonprincipal residual ideal. -/
lemma residual_count_strict (hc : ¬ ResidChain α) :
    (nonmins α).card+1 ≤ (nonemptyResiduals α).card := by
  classical
  have hex : ∃ b∈nonmins α, ∃ c∈nonmins α, ¬b≤c ∧ ¬c≤b := by
    by_contra h
    apply hc
    intro b hb c hc'
    by_contra hnot
    exact h ⟨b,hb,c,hc',fun hle=>hnot (Or.inl hle),fun hle=>hnot (Or.inr hle)⟩
  obtain ⟨b,hb,c,hc',hbc,hcb⟩ := hex
  let K := residPrincipal b ∪ residPrincipal c
  have hK : K∈nonemptyResiduals α := by
    apply Finset.mem_filter.mpr
    exact ⟨mem_residualIdeals.mpr (resid_union (residPrincipal_lower b) (residPrincipal_lower c)),
      ⟨b,Finset.mem_union_left _ (mem_residPrincipal.mpr ⟨hb,le_rfl⟩)⟩⟩
  have hnot : K∉(nonmins α).image residPrincipal := by
    intro him
    obtain ⟨a,ha,he⟩ := Finset.mem_image.mp him
    have hia : a∈K := he ▸ mem_residPrincipal.mpr ⟨ha,le_rfl⟩
    have hib : b∈residPrincipal a := he.symm ▸
      Finset.mem_union_left _ (mem_residPrincipal.mpr ⟨hb,le_rfl⟩)
    have hic : c∈residPrincipal a := he.symm ▸
      Finset.mem_union_right _ (mem_residPrincipal.mpr ⟨hc',le_rfl⟩)
    rcases Finset.mem_union.mp hia with h | h
    · exact hcb ((mem_residPrincipal.mp hic).2.trans (mem_residPrincipal.mp h).2)
    · exact hbc ((mem_residPrincipal.mp hib).2.trans (mem_residPrincipal.mp h).2)
  have hlt : ((nonmins α).image residPrincipal).card < (nonemptyResiduals α).card := by
    apply Finset.card_lt_card
    refine lt_of_le_of_ne principal_image_sub ?_
    intro he
    exact hnot (he.symm ▸ hK)
  rw [Finset.card_image_of_injOn residPrincipal_injOn] at hlt
  omega

lemma sum_delta_principal :
    (minima α).card*(nonmins α).card ≤ ∑ a∈minima α,delta a :=
  (Nat.mul_le_mul_left _ residual_count_ge).trans sum_delta_lower

lemma sum_delta_nonchain (hc : ¬ ResidChain α) :
    (minima α).card*((nonmins α).card+1) ≤ ∑ a∈minima α,delta a :=
  (Nat.mul_le_mul_left _ (residual_count_strict hc)).trans sum_delta_lower

lemma finite_chain_greatest (s:Finset α) (hne:s.Nonempty)
    (hc:∀ b∈s,∀ c∈s,b≤c∨c≤b) :
    ∃ b∈s,∀ c∈s,c≤b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hne
  | @insert a s ha ih =>
    by_cases hes : s.Nonempty
    · have hcs : ∀ b∈s,∀ c∈s,b≤c∨c≤b :=
        fun b hb c hcc=>hc b (Finset.mem_insert_of_mem hb) c (Finset.mem_insert_of_mem hcc)
      obtain ⟨b,hb,hmax⟩ := ih hes hcs
      rcases hc a (Finset.mem_insert_self _ _) b (Finset.mem_insert_of_mem hb) with hab|hba
      · refine ⟨b,Finset.mem_insert_of_mem hb,?_⟩
        intro c hcc
        rcases Finset.mem_insert.mp hcc with rfl|h
        · exact hab
        · exact hmax c h
      · refine ⟨a,Finset.mem_insert_self _ _,?_⟩
        intro c hcc
        rcases Finset.mem_insert.mp hcc with rfl|h
        · exact le_rfl
        · exact (hmax c h).trans hba
    · have he : s=∅ := Finset.not_nonempty_iff_eq_empty.mp hes
      subst s
      simp

lemma finite_chain_least (s:Finset α) (hne:s.Nonempty)
    (hc:∀ b∈s,∀ c∈s,b≤c∨c≤b) :
    ∃ b∈s,∀ c∈s,b≤c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hne
  | @insert a s ha ih =>
    by_cases hes : s.Nonempty
    · have hcs : ∀ b∈s,∀ c∈s,b≤c∨c≤b :=
        fun b hb c hcc=>hc b (Finset.mem_insert_of_mem hb) c (Finset.mem_insert_of_mem hcc)
      obtain ⟨b,hb,hmin⟩ := ih hes hcs
      rcases hc a (Finset.mem_insert_self _ _) b (Finset.mem_insert_of_mem hb) with hab|hba
      · refine ⟨a,Finset.mem_insert_self _ _,?_⟩
        intro c hcc
        rcases Finset.mem_insert.mp hcc with rfl|h
        · exact le_rfl
        · exact hab.trans (hmin c h)
      · refine ⟨b,Finset.mem_insert_of_mem hb,?_⟩
        intro c hcc
        rcases Finset.mem_insert.mp hcc with rfl|h
        · exact hba
        · exact hmin c h
    · have he : s=∅ := Finset.not_nonempty_iff_eq_empty.mp hes
      subst s
      simp

lemma chain_residuals (hc:ResidChain α) :
    residualIdeals α = insert ∅ ((nonmins α).image residPrincipal) := by
  classical
  ext K
  constructor
  · intro hK
    have hK' := mem_residualIdeals.mp hK
    by_cases hne:K.Nonempty
    · have hcc : ∀ b∈K,∀ c∈K,b≤c∨c≤b :=
        fun b hb c hc' => hc b (hK'.1 hb) c (hK'.1 hc')
      obtain ⟨b,hb,hmax⟩ := finite_chain_greatest K hne hcc
      have he : residPrincipal b=K := by
        ext x
        constructor
        · intro hx
          exact hK'.2 (mem_residPrincipal.mp hx).1 hb (mem_residPrincipal.mp hx).2
        · intro hx
          exact mem_residPrincipal.mpr ⟨hK'.1 hx,hmax x hx⟩
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨b,hK'.1 hb,he⟩)
    · exact Finset.mem_insert.mpr (Or.inl (Finset.not_nonempty_iff_eq_empty.mp hne))
  · intro hK
    rcases Finset.mem_insert.mp hK with rfl|h
    · apply mem_residualIdeals.mpr
      simp [LowerResid]
    · obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp h
      exact mem_residualIdeals.mpr (residPrincipal_lower b)

lemma sum_chain_residuals {β:Type*}[AddCommMonoid β](f:Finset α→β)(hc:ResidChain α):
    (∑ K∈residualIdeals α,f K) = f ∅ + ∑ b∈nonmins α,f (residPrincipal b) := by
  classical
  have hnot : (∅:Finset α)∉(nonmins α).image residPrincipal := by
    intro h
    obtain ⟨b,hb,he⟩ := Finset.mem_image.mp h
    have hp := residPrincipal_nonempty hb
    rw [he] at hp
    exact Finset.not_nonempty_empty hp
  rw [chain_residuals hc,Finset.sum_insert hnot,Finset.sum_image residPrincipal_injOn]

lemma required_principal {b:α}(hb:b∈nonmins α):required (residPrincipal b)=predMin b := by
  ext a
  constructor
  · intro ha
    obtain ⟨ham,x,hx,hax⟩ := mem_required.mp ha
    have hab := hax.trans (mem_residPrincipal.mp hx).2
    have hne : a≠b := fun h=> (mem_nonmins.mp hb) (h ▸ ham)
    exact mem_predMin.mpr ⟨ham,lt_of_le_of_ne hab hne⟩
  · intro ha
    obtain ⟨ham,hab⟩ := mem_predMin.mp ha
    exact mem_required.mpr ⟨ham,b,mem_residPrincipal.mpr ⟨hb,le_rfl⟩,hab.le⟩

def principalWeight (b:α):ℕ:=2^((minima α).card-(predMin b).card)

lemma pw_eq {b:α}(hb:b∈nonmins α) :
    liftWeight (residPrincipal b)=principalWeight b := by
  unfold liftWeight principalWeight
  rw [required_principal hb]

lemma predMin_sub {b c:α}(hbc:b≤c): predMin b⊆predMin c := by
  intro a ha
  obtain ⟨ham,hab⟩:=mem_predMin.mp ha
  exact mem_predMin.mpr ⟨ham,hab.trans_le hbc⟩

lemma predMin_bounds {b:α}(hb:b∈nonmins α):
    1≤(predMin b).card ∧ (predMin b).card≤(minima α).card := by
  exact ⟨Finset.card_pos.mpr (predMin_nonempty (mem_nonmins.mp hb)),
    Finset.card_le_card (Finset.filter_subset _ _)⟩

lemma chain_m (hc:ResidChain α) :
    (ideals α).card=2^(minima α).card + ∑ b∈nonmins α,principalWeight b:=by
  rw [count_lifts,sum_chain_residuals liftWeight hc]
  have he : liftWeight (∅:Finset α)=2^(minima α).card := by simp [liftWeight]
  rw [he]
  congr 1
  apply Finset.sum_congr rfl
  intro b hb
  exact pw_eq hb

lemma chain_delta (hc:ResidChain α){a:α}(ha:a∈minima α):
    delta a=∑ b∈nonmins α, if a∈predMin b then principalWeight b else 0:=by
  classical
  rw [delta_lifts ha,sum_chain_residuals _ hc]
  simp only [required_empty,Finset.notMem_empty,ite_false,zero_add]
  apply Finset.sum_congr rfl
  intro b hb
  rw [required_principal hb,pw_eq hb]

lemma chain_u (hc:ResidChain α){b:α}(hb:b∈nonmins α):
    u b=∑ c∈nonmins α, if b≤c then principalWeight c else 0:=by
  classical
  rw [u_lifts hb,sum_chain_residuals _ hc]
  simp only [Finset.notMem_empty,ite_false,zero_add]
  apply Finset.sum_congr rfl
  intro c hcc
  simp only [mem_residPrincipal,hb,true_and,pw_eq hcc]

lemma chain_sum_delta (hc:ResidChain α):
    (∑ a∈minima α,delta a)=∑ b∈nonmins α,(predMin b).card*principalWeight b := by
  rw [sum_delta_lifts,sum_chain_residuals _ hc]
  simp only [required_empty,Finset.card_empty,zero_mul,zero_add]
  apply Finset.sum_congr rfl
  intro b hb
  rw [required_principal hb,pw_eq hb]

#print axioms sum_delta_nonchain
#print axioms chain_m
#print axioms chain_delta
#print axioms chain_u
end DuffusSands
end
