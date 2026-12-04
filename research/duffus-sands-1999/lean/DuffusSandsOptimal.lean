module
public import DuffusSandsSmallChains
public import DuffusSandsUniqueMin

@[expose] public section
noncomputable section
namespace DuffusSands
open scoped BigOperators
universe u
variable {α:Type u}[Fintype α][DecidableEq α][PartialOrder α]
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedTactic false

lemma nonchain_size (hc:¬ResidChain α):2≤(nonmins α).card:=by
  classical
  by_contra h
  apply hc
  intro b hb c hc'
  have he:b=c:=by
    by_contra hne
    have hs:({b,c}:Finset α)⊆nonmins α:=by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl|hx'
      · exact hb
      · have hx'':x=c:=Finset.mem_singleton.mp hx'
        simpa [hx''] using hc'
    have hcard:=Finset.card_le_card hs
    rw [Finset.card_insert_of_notMem (by simpa using hne),Finset.card_singleton] at hcard
    omega
  exact Or.inl (le_of_eq he)

lemma score_many_min (q:ℝ)(hq:(5:ℝ)/4≤q)(hr:4≤(minima α).card):
    (Fintype.card α:ℝ)≤score q α:=by
  have hq1:1≤q:=by linarith
  have hq0:0<q:=by linarith
  have ht:=pow_sum_tangent (minima α) delta 0 q hq1
  norm_num at ht
  have hs:((minima α).card:ℝ)*((nonmins α).card:ℝ)≤
      ∑ a∈minima α,(delta a:ℝ):=by exact_mod_cast (sum_delta_principal (α:=α))
  have hrR:4≤((minima α).card:ℝ):=by exact_mod_cast hr
  have hcoef:1≤(q-1)*((minima α).card:ℝ):=by
    nlinarith [mul_nonneg (show 0≤q-5/4 by linarith) (show 0≤((minima α).card:ℝ)-4 by linarith)]
  have hmul:=mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr hq1)
  have hmul':((nonmins α).card:ℝ)≤((nonmins α).card:ℝ)*((q-1)*((minima α).card:ℝ)):=by
    simpa using mul_le_mul_of_nonneg_left hcoef (show 0≤((nonmins α).card:ℝ) by positivity)
  have hmin:=score_min q hq0 (α:=α)
  rw [card_parts]
  push_cast
  nlinarith

lemma score_no_nonmin (q:ℝ)(hq:1≤q)(hd:(nonmins α).card=0):
    (Fintype.card α:ℝ)≤score q α:=by
  have ht:=pow_sum_mean (minima α) delta 0 q hq (by simp)
  have hmin:=score_min q (by linarith) (α:=α)
  rw [card_parts,hd]
  simp at ht ⊢
  exact ht.trans hmin

lemma score_two_min (q:ℝ)(hq:1<q)(hstar:4≤3*q+q^(-7:ℤ))
    (hr:(minima α).card=2)(hd:1≤(nonmins α).card):
    (Fintype.card α:ℝ)≤score q α:=by
  have hq127:=star_base_ge_127 q hq hstar
  have hq0:0<q:=by linarith
  let d:ℕ:=(nonmins α).card
  have hn:Fintype.card α=2+d:=by rw [card_parts,hr]
  by_cases hlarge:6≤d
  · have ht:=pow_sum_mean (minima α) delta d q hq.le (sum_delta_principal (α:=α))
    rw [hr] at ht
    have hg:=r2_large_gate q hq127 d hlarge
    rw [hn]
    push_cast
    norm_num at ht hg
    linarith [score_min q hq0 (α:=α)]
  · by_cases hc:ResidChain α
    · have hp:=two_min_chain_score hr hc hd (by omega)
      have hpq:(5/4:ℝ)≤q:=by linarith
      simpa [score] using zpow_sum_transport (Finset.univ:Finset α) exponent (5/4) q
        (by norm_num) hpq (by simpa [score] using hp)
    · have ht:=pow_sum_mean (minima α) delta (d+1) q hq.le (sum_delta_nonchain hc)
      rw [hr] at ht
      have hg:=r2_nonchain_gate q hq127 d (nonchain_size hc)
      rw [hn]
      push_cast
      norm_num at ht hg
      linarith [score_min q hq0 (α:=α)]

lemma score_three_min (q:ℝ)(hq:1<q)(hstar:4≤3*q+q^(-7:ℤ))
    (hr:(minima α).card=3)(hd:1≤(nonmins α).card):
    (Fintype.card α:ℝ)≤score q α:=by
  have hq127:=star_base_ge_127 q hq hstar
  have hq0:0<q:=by linarith
  let d:ℕ:=(nonmins α).card
  have hn:Fintype.card α=3+d:=by rw [card_parts,hr]
  by_cases hlarge:3≤d
  · have ht:=pow_sum_mean (minima α) delta d q hq.le (sum_delta_principal (α:=α))
    rw [hr] at ht
    have hg:=r3_large_gate q hq127 d hlarge
    rw [hn]
    push_cast
    norm_num at ht hg
    linarith [score_min q hq0 (α:=α)]
  · by_cases hc:ResidChain α
    · exact three_min_chain_score q hq hstar hr hc hd (by omega)
    · have hde:d=2:=by have hh:=nonchain_size hc;omega
      have ht:=pow_sum_mean (minima α) delta 3 q hq.le (by
        have h:=sum_delta_nonchain hc
        change (minima α).card*(d+1)≤_ at h
        rwa [hde] at h)
      rw [hr] at ht
      have hg:=r3_large_gate q hq127 3 (by decide)
      rw [hn,hde]
      norm_num
      norm_num at ht hg
      linarith [score_min q hq0 (α:=α)]

lemma score_star_shape (q:ℝ)(_hq:0<q)
    (hr:(minima α).card=3)(hd:(nonmins α).card=1)(hc:ResidChain α)
    (hAll:∀ b∈nonmins α,(predMin b).card=(minima α).card):
    score q α=3*q+q^(-7:ℤ):=by
  classical
  obtain ⟨hm,hdelta,hw⟩:=all_principal_one hc hAll
  have hmr:(ideals α).card=9:=by rw [hm,hr,hd];decide
  obtain ⟨b,hb,hbu⟩:=all_principal_first hc (by omega) hAll
  obtain ⟨x,hx⟩:=Finset.card_eq_one.mp hd
  have heq:b=x:=by simpa [hx] using hb
  have hn:nonmins α={b}:=by simpa [heq] using hx
  have he:exponent b=(-7:ℤ):=by unfold exponent;rw [hbu,hd,hmr];decide
  have hu:minima α∪nonmins α=(Finset.univ:Finset α):=by
    ext a
    simp [nonmins]
  have hdis:Disjoint (minima α) (nonmins α):=by
    apply Finset.disjoint_left.mpr
    intro a ha hb'
    exact (mem_nonmins.mp hb') ha
  unfold score
  rw [←hu,Finset.sum_union hdis,hn,Finset.sum_singleton,he]
  congr 1
  calc
    _ = ∑ a∈minima α,q:=by
      apply Finset.sum_congr rfl
      intro a ha
      rw [exponent_min ha,hdelta a ha,hd]
      simp
    _ = _:=by simp [nsmul_eq_mul,hr]

/-- Complete optimal-base theorem for arbitrary finite ground and
partial order, not a bounded-size enumeration. -/
theorem optimal_poset_q (q:ℝ)(hq:1<q)(hstar:4≤3*q+q^(-7:ℤ)):
    ∀ (α:Type u)[Fintype α][DecidableEq α][PartialOrder α],
      (Fintype.card α:ℝ)≤score q α:=by
  classical
  have hq0:0<q:=by linarith
  have hq127:=star_base_ge_127 q hq hstar
  suffices H:∀ n:ℕ,∀ (β:Type u)[Fintype β][DecidableEq β][PartialOrder β],
      Fintype.card β=n→(Fintype.card β:ℝ)≤score q β from
    fun β _ _ _=>H (Fintype.card β) β rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro β _ _ _ hn
    by_cases hdn:(nonmins β).card=0
    · exact score_no_nonmin q hq.le hdn
    have hd:1≤(nonmins β).card:=by omega
    have hr:1≤(minima β).card:=by
      obtain ⟨b,hb⟩:=Finset.card_pos.mp hd
      obtain ⟨a,ha,_⟩:=min_below b
      exact Finset.card_pos.mpr ⟨a,ha⟩
    rcases (show (minima β).card=1 ∨ (minima β).card=2 ∨ (minima β).card=3 ∨ 4≤(minima β).card by omega)
      with hr1|hr2|hr3|hr4
    · obtain ⟨a,ha⟩:=Finset.card_eq_one.mp hr1
      have hcard:=removeMin_card a
      have hlt:Fintype.card (RemoveMin a)<n:=by omega
      have hs:=ih _ hlt (RemoveMin a) rfl
      have hb:=unique_min_removed_bound ha
      have hp:q^(Fintype.card (RemoveMin a))≤q^((ideals β).card-2):=
        pow_le_pow_right₀ hq.le hb
      have hdiv:=div_le_div_of_nonneg_right hs hq0.le
      have hg:=r1_gate q hq.le (Fintype.card (RemoveMin a))
      rw [score_unique_min q hq0 ha]
      have hcR:(Fintype.card (RemoveMin a):ℝ)+1=(Fintype.card β:ℝ):=by exact_mod_cast hcard
      linarith
    · exact score_two_min q hq hstar hr2 hd
    · exact score_three_min q hq hstar hr3 hd
    · exact score_many_min q (by linarith) hr4

lemma score_scaled (q:ℝ)(hq:0<q):
    score q α*q^((ideals α).card)=∑ a:α,(q^2)^(u a):=by
  unfold score
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a ha
  rw [←zpow_natCast]
  rw [←zpow_add₀ hq.ne',exponent,sub_add_cancel]
  rw [←pow_mul]
  have he:(2:ℤ)*(u a:ℤ)=((2*u a:ℕ):ℤ):=by push_cast;ring
  rw [he,zpow_natCast]

lemma original_iff_score (c:ℝ)(hc:1<c):
    ((Fintype.card α:ℝ)*c^(((ideals α).card:ℝ)/2)≤∑ a:α,c^(u a))↔
      (Fintype.card α:ℝ)≤score (c^(1/2:ℝ)) α:=by
  let q:ℝ:=c^(1/2:ℝ)
  have hc0:0≤c:=by linarith
  have hq:1<q:=Real.one_lt_rpow hc (by norm_num)
  have hq0:0<q:=by linarith
  have hq2:q^2=c:=by
    unfold q
    rw [←Real.rpow_natCast,←Real.rpow_mul hc0]
    norm_num
  have he:q^((ideals α).card)=c^(((ideals α).card:ℝ)/2):=by
    unfold q
    rw [←Real.rpow_natCast,←Real.rpow_mul hc0]
    congr 1
    ring
  have hscale:=score_scaled q hq0 (α:=α)
  rw [hq2] at hscale
  rw [←he,←hscale]
  constructor
  · exact fun h => le_of_mul_le_mul_right h (pow_pos hq0 _)
  · exact fun h => mul_le_mul_of_nonneg_right h (pow_nonneg hq0.le _)

theorem optimal_poset (c:ℝ)(hc:1<c)
    (hstar:4≤3*(c^(1/2:ℝ))+(c^(1/2:ℝ))^(-7:ℤ)):
    ∀(α:Type u)[Fintype α][DecidableEq α][PartialOrder α],
      (Fintype.card α:ℝ)*c^(((ideals α).card:ℝ)/2)≤∑ a:α,c^(u a):=by
  intro α _ _ _
  apply (original_iff_score c hc).mpr
  exact optimal_poset_q (c^(1/2:ℝ)) (Real.one_lt_rpow hc (by norm_num)) hstar α

#print axioms score_star_shape
#print axioms optimal_poset_q
#print axioms optimal_poset
end DuffusSands
end
