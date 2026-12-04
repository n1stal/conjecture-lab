module
public import DuffusSandsScore
public import DuffusSandsSharpScalar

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

lemma two_min_pred_sizes (hr:(minima α).card=2){b:α}(hb:b∈nonmins α):
    (predMin b).card=1 ∨ (predMin b).card=2:=by
  have h:=predMin_bounds hb
  omega

def singlePreds (α:Type u)[Fintype α][DecidableEq α][PartialOrder α]:Finset α:=by
  classical
  exact (nonmins α).filter (fun b=>(predMin b).card=1)

lemma two_min_weight (hr:(minima α).card=2){b:α}(hb:b∈nonmins α):
    principalWeight b=1+(if b∈singlePreds α then 1 else 0):=by
  classical
  rcases two_min_pred_sizes hr hb with h|h <;>
    simp [principalWeight,singlePreds,hr,hb,h]

lemma two_min_weight_sum (hr:(minima α).card=2):
    (∑ b∈nonmins α,principalWeight b)=(nonmins α).card+(singlePreds α).card:=by
  classical
  calc
    _ = ∑ b∈nonmins α, (1+(if b∈singlePreds α then 1 else 0)) :=
      Finset.sum_congr rfl (fun b hb=>two_min_weight hr hb)
    _ = _:=by
      rw [Finset.sum_add_distrib,←Finset.sum_filter]
      have he:(nonmins α).filter (fun b=>b∈singlePreds α)=singlePreds α:=by
        ext b
        simp [singlePreds]
      rw [he]
      simp

lemma two_min_total_delta (hr:(minima α).card=2)(hc:ResidChain α):
    (∑ a∈minima α,delta a)=2*(nonmins α).card:=by
  rw [chain_sum_delta hc]
  calc
    _ = ∑ _b∈nonmins α,2:=by
      apply Finset.sum_congr rfl
      intro b hb
      rcases two_min_pred_sizes hr hb with h|h <;> simp [principalWeight,hr,h]
    _ = _:=by simp [nsmul_eq_mul,Nat.mul_comm]

lemma no_single_all (hr:(minima α).card=2)(h:(singlePreds α).card=0):
    ∀ b∈nonmins α,(predMin b).card=(minima α).card:=by
  intro b hb
  rcases two_min_pred_sizes hr hb with h1|h2
  · exfalso
    have ha:b∈singlePreds α:=Finset.mem_filter.mpr ⟨hb,h1⟩
    have hn:=Finset.card_pos.mpr ⟨b,ha⟩
    omega
  · exact h2.trans hr.symm

lemma single_pred_common (hc:ResidChain α)(hl:0<(singlePreds α).card):
    ∃ a∈minima α,∀ b∈nonmins α,a∈predMin b:=by
  classical
  obtain ⟨b,hb⟩:=Finset.card_pos.mp hl
  have hbb:b∈nonmins α:=(Finset.mem_filter.mp hb).1
  have hb1:(predMin b).card=1:=(Finset.mem_filter.mp hb).2
  obtain ⟨a,ha⟩:=Finset.card_eq_one.mp hb1
  have hamem:a∈predMin b:=by simp [ha]
  refine ⟨a,(mem_predMin.mp hamem).1,?_⟩
  intro c hc'
  rcases hc b hbb c hc' with hbc|hcb
  · exact predMin_sub hbc hamem
  · have hs:=predMin_sub hcb
    obtain ⟨x,hx⟩:=predMin_nonempty (mem_nonmins.mp hc')
    have hxa:x=a:=by
      have hh:=hs hx
      simpa [ha] using hh
    rwa [hxa] at hx

lemma two_min_split (hr:(minima α).card=2)(hc:ResidChain α)
    (hl:0<(singlePreds α).card):
    ∃ a b:α,a≠b ∧ minima α={a,b} ∧
      delta a=(nonmins α).card+(singlePreds α).card ∧
      delta b=(nonmins α).card-(singlePreds α).card:=by
  classical
  obtain ⟨a,ha,hcommon⟩:=single_pred_common hc hl
  have hcard:((minima α).erase a).card=1:=by
    rw [Finset.card_erase_of_mem ha,hr]
  obtain ⟨b,hb⟩:=Finset.card_eq_one.mp hcard
  have hba:b≠a:=by
    have hh:b∈(minima α).erase a:=by simp [hb]
    exact (Finset.mem_erase.mp hh).1
  have hmins:minima α={a,b}:=by rw [←Finset.insert_erase ha,hb]
  have hda:delta a=(nonmins α).card+(singlePreds α).card:=by
    rw [chain_delta hc ha]
    calc
      _ = ∑ c∈nonmins α,principalWeight c:=by
        apply Finset.sum_congr rfl
        intro c hc'
        rw [ite_eq_left (hcommon c hc')]
      _ = _:=two_min_weight_sum hr
  have hs:=two_min_total_delta hr hc
  rw [hmins,Finset.sum_insert (by simpa using hba.symm),Finset.sum_singleton,hda] at hs
  have hdl:(singlePreds α).card≤(nonmins α).card:=Finset.card_le_card (Finset.filter_subset _ _)
  exact ⟨a,b,hba.symm,hmins,hda,by omega⟩

lemma int_powers_bridge (p:ℝ)(_hp:0<p)(d:ℕ)(hd:1≤d):
    p^((d:ℤ)+1)=p^(d+1) ∧ p^((d:ℤ)-1)=p^(d-1):=by
  constructor
  · rw [show (d:ℤ)+1=((d+1:ℕ):ℤ) by omega,zpow_natCast]
  · rw [show (d:ℤ)-1=((d-1:ℕ):ℤ) by omega,zpow_natCast]

/-- All residual-chain cases with exactly two minima, including the
unequal predecessor case. The only finite scalar inputs are exact
rational inequalities for d=1,...,5. -/
lemma two_min_chain_score (hr:(minima α).card=2)(hc:ResidChain α)
    (hd:1≤(nonmins α).card)(hd5:(nonmins α).card≤5):
    (Fintype.card α:ℝ)≤score (5/4:ℝ) α:=by
  classical
  let p:ℝ:=5/4
  let d:ℕ:=(nonmins α).card
  let l:ℕ:=(singlePreds α).card
  have hp:0<p:=by norm_num [p]
  have hp1:1≤p:=by norm_num [p]
  have hdl:l≤d:=Finset.card_le_card (Finset.filter_subset _ _)
  have hN:Fintype.card α=d+2:=by rw [card_parts,hr];omega
  have hm:(ideals α).card=4+d+l:=by rw [chain_m hc,two_min_weight_sum hr,hr];omega
  by_cases hl:0<l
  · have hl1:1≤l:=hl
    obtain ⟨a,b,hab,hmins,hda,hdb⟩:=two_min_split hr hc hl
    have hsum:(∑ a∈minima α,p^(delta a))=p^(d+l)+p^(d-l):=by
      rw [hmins,Finset.sum_insert (by simpa using hab),Finset.sum_singleton,hda,hdb]
    obtain ⟨x,hx,hxmin⟩:=finite_chain_least (nonmins α) (Finset.card_pos.mp hd) hc
    have hux:u x=d+l:=(chain_u_least hc hx hxmin).trans (two_min_weight_sum hr)
    have he:exponent x=(d:ℤ)+(l:ℤ)-4:=by
      unfold exponent
      rw [hux,hm]
      push_cast
      ring
    have hdis:p^((d:ℤ)-3)≤p^(exponent x):=by
      rw [he]
      exact zpow_le_zpow_right₀ hp1 (by omega)
    have hmin:=r2_chain_min_bound p hp1 d l hl1 hdl
    have hgate:=r2_chain_single_gate d hd hd5
    have hbridge:=int_powers_bridge p hp d hd
    change (d:ℝ)+2≤p^((d:ℤ)+1)+p^((d:ℤ)-1)+p^((d:ℤ)-3) at hgate
    rw [hbridge.1,hbridge.2] at hgate
    have hscore:=score_min_extra p hp ({x}:Finset α) (by simpa using hx)
    rw [hsum,Finset.sum_singleton] at hscore
    change (Fintype.card α:ℝ)≤score p α
    rw [hN]
    push_cast
    linarith
  · have hl0:l=0:=by omega
    have hAll:=no_single_all hr hl0
    obtain ⟨hm',hdelta,hw⟩:=all_principal_one hc hAll
    have hmr:(ideals α).card=4+d:=by rw [hm',hr];omega
    have hsum:(∑ a∈minima α,p^(delta a))=2*p^d:=by
      calc
        _ = ∑ _a∈minima α,p^d:=by
          apply Finset.sum_congr rfl
          intro a ha
          rw [hdelta a ha]
        _ = _:=by simp [nsmul_eq_mul,hr]
    have hgate:=r2_chain_both_gate d hd hd5
    change (d:ℝ)+2 ≤ 2*p^d+p^((d:ℤ)-4)+(if 2≤d then p^((d:ℤ)-6) else 0) at hgate
    by_cases hd2:2≤d
    · obtain ⟨x,hx,y,hy,hxy,hux,huy⟩:=all_principal_first_two hc hd2 hAll
      have ex:exponent x=(d:ℤ)-4:=by unfold exponent;rw [hux,hmr];change _ = _;omega
      have ey:exponent y=(d:ℤ)-6:=by unfold exponent;rw [huy,hmr];change _ = _;omega
      have hsub:({x,y}:Finset α)⊆nonmins α:=by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl|h
        · exact hx
        · have hz':z=y:=Finset.mem_singleton.mp h
          simpa [hz'] using hy
      have hscore:=score_min_extra p hp ({x,y}:Finset α) hsub
      rw [hsum,Finset.sum_insert (by simpa using hxy),Finset.sum_singleton,ex,ey] at hscore
      rw [ite_eq_left hd2] at hgate
      change (Fintype.card α:ℝ)≤score p α
      rw [hN]
      push_cast
      linarith
    · obtain ⟨x,hx,hux⟩:=all_principal_first hc hd hAll
      have ex:exponent x=(d:ℤ)-4:=by unfold exponent;rw [hux,hmr];omega
      have hscore:=score_min_extra p hp ({x}:Finset α) (by simpa using hx)
      rw [hsum,Finset.sum_singleton,ex] at hscore
      rw [ite_eq_right hd2] at hgate
      change (Fintype.card α:ℝ)≤score p α
      rw [hN]
      push_cast
      linarith

lemma three_min_pred_charge {b:α}(hr:(minima α).card=3)(hb:b∈nonmins α):
    3≤(predMin b).card*principalWeight b:=by
  have h:=predMin_bounds hb
  unfold principalWeight
  rw [hr]
  have ht:(predMin b).card=1∨(predMin b).card=2∨(predMin b).card=3:=by omega
  rcases ht with h|h|h <;> simp [h]

lemma three_min_strict_pred_charge {b:α}(hr:(minima α).card=3)(hb:b∈nonmins α)
    (hs:(predMin b).card<3):
    4≤(predMin b).card*principalWeight b:=by
  have h:=predMin_bounds hb
  unfold principalWeight
  rw [hr]
  have ht:(predMin b).card=1∨(predMin b).card=2:=by omega
  rcases ht with h|h <;> simp [h]

lemma three_min_extra_delta (hr:(minima α).card=3)(hc:ResidChain α)
    {b:α}(hb:b∈nonmins α)(hs:(predMin b).card<3):
    3*(nonmins α).card+1≤∑ a∈minima α,delta a:=by
  rw [chain_sum_delta hc]
  have hcard:((nonmins α).erase b).card=(nonmins α).card-1:=Finset.card_erase_of_mem hb
  have hpos:0<(nonmins α).card:=Finset.card_pos.mpr ⟨b,hb⟩
  have hsum:(∑ _x∈(nonmins α).erase b,3)≤
      ∑ x∈(nonmins α).erase b,(predMin x).card*principalWeight x :=
    Finset.sum_le_sum (fun x hx=>three_min_pred_charge hr (Finset.mem_of_mem_erase hx))
  have he:(∑ x∈(nonmins α).erase b,(predMin x).card*principalWeight x)+
      (predMin b).card*principalWeight b = ∑ x∈nonmins α,(predMin x).card*principalWeight x :=
    Finset.sum_erase_add _ _ hb
  simp [nsmul_eq_mul,hcard] at hsum
  have hstrict:=three_min_strict_pred_charge hr hb hs
  omega

/-- Exactly three minima and one or two residual chain elements.
The only binding case is the source's three-atom Boolean cube plus
one top element. -/
lemma three_min_chain_score (q:ℝ)(hq:1<q)(hstar:4≤3*q+q^(-7:ℤ))
    (hr:(minima α).card=3)(hc:ResidChain α)
    (hd:1≤(nonmins α).card)(hd2:(nonmins α).card≤2):
    (Fintype.card α:ℝ)≤score q α:=by
  classical
  have hq127:=star_base_ge_127 q hq hstar
  have hpq:(5/4:ℝ)≤q:=by linarith
  have hn:Fintype.card α=3+(nonmins α).card:=by rw [card_parts,hr]
  by_cases hAll:∀ b∈nonmins α,(predMin b).card=(minima α).card
  · obtain ⟨hm,hdelta,hw⟩:=all_principal_one hc hAll
    by_cases hd1:(nonmins α).card=1
    · have hmr:(ideals α).card=9:=by rw [hm,hr,hd1];decide
      obtain ⟨x,hx,hux⟩:=all_principal_first hc hd hAll
      have he:exponent x=(-7:ℤ):=by unfold exponent;rw [hux,hd1,hmr];decide
      have hsum:(∑ a∈minima α,q^(delta a))=3*q:=by
        calc
          _ = ∑ _a∈minima α,q:=by
            apply Finset.sum_congr rfl
            intro a ha
            rw [hdelta a ha,hd1,pow_one]
          _ = _:=by simp [nsmul_eq_mul,hr]
      have hsc:=score_min_extra q (by linarith) ({x}:Finset α) (by simpa using hx)
      rw [hsum,Finset.sum_singleton,he] at hsc
      rw [hn,hd1]
      norm_num
      exact hstar.trans hsc
    · have hde:(nonmins α).card=2:=by omega
      let p:ℝ:=5/4
      have hmr:(ideals α).card=10:=by rw [hm,hr,hde];decide
      obtain ⟨x,hx,y,hy,hxy,hux,huy⟩:=all_principal_first_two hc (by omega) hAll
      have ex:exponent x=(-6:ℤ):=by unfold exponent;rw [hux,hde,hmr];decide
      have ey:exponent y=(-8:ℤ):=by unfold exponent;rw [huy,hde,hmr];decide
      have hsum:(∑ a∈minima α,p^(delta a))=3*p^2:=by
        calc
          _ = ∑ _a∈minima α,p^2:=by
            apply Finset.sum_congr rfl
            intro a ha
            rw [hdelta a ha,hde]
          _ = _:=by simp [nsmul_eq_mul,hr]
      have hsub:({x,y}:Finset α)⊆nonmins α:=by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl|h
        · exact hx
        · have hz':z=y:=Finset.mem_singleton.mp h
          simpa [hz'] using hy
      have hsc:=score_min_extra p (by norm_num [p]) ({x,y}:Finset α) hsub
      rw [hsum,Finset.sum_insert (by simpa using hxy),Finset.sum_singleton,ex,ey] at hsc
      have hg:=r3_chain2_gate
      change 5≤3*p^2+p^(-6:ℤ)+p^(-8:ℤ) at hg
      have hpScore:(Fintype.card α:ℝ)≤score p α:=by
        rw [hn,hde];norm_num
        exact hg.trans (by simpa only [add_assoc] using hsc)
      simpa [score] using zpow_sum_transport (Finset.univ:Finset α) exponent p q
        (by norm_num [p]) hpq (by simpa [score] using hpScore)
  · have hex:∃ b∈nonmins α,(predMin b).card<3:=by
      by_contra h
      apply hAll
      intro b hb
      have hp:=predMin_bounds hb
      have hn':¬(predMin b).card<3:=fun hh=>h ⟨b,hb,hh⟩
      omega
    obtain ⟨b,hb,hs⟩:=hex
    have hsum:=three_min_extra_delta hr hc hb hs
    have hmin:=score_min (α:=α) q (by linarith)
    by_cases hd1:(nonmins α).card=1
    · have ht:=pow_sum_tangent (minima α) delta 1 q hq.le
      rw [hr] at ht
      norm_num at ht
      have hR:(4:ℝ)≤∑ a∈minima α,(delta a:ℝ):=by
        exact_mod_cast (show 4≤∑ a∈minima α,delta a by omega)
      have hco:(q-1)*q≥0:=by positivity
      have hgg:=mul_le_mul_of_nonneg_right (show (1:ℝ)≤(∑a∈minima α,(delta a:ℝ))-3 by linarith)
        hco
      have hquad:4≤2*q+q^2:=by nlinarith [sq_nonneg (q-5/4)]
      rw [hn,hd1]
      norm_num
      nlinarith [hgg]
    · have hde:(nonmins α).card=2:=by omega
      have ht:=pow_sum_three_seven (minima α) delta q hq.le hr (by omega)
      have hg:5≤2*q^2+q^3:=by
        have ha:((5:ℝ)/4)^2≤q^2:=pow_le_pow_left₀ (by norm_num) hpq _
        have hb:((5:ℝ)/4)^3≤q^3:=pow_le_pow_left₀ (by norm_num) hpq _
        norm_num at ha hb
        linarith
      rw [hn,hde]
      norm_num
      exact hg.trans (ht.trans hmin)

#print axioms two_min_chain_score
#print axioms three_min_chain_score
end DuffusSands
end
