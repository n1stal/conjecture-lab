module
public import ESSUniversalStageLaw

@[expose] public section
namespace ESS1967
open Finset BenkoskiErdos1974
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 500000

def universalStageFamily {x:ℕ→ℝ}(h:UniversalHyp x)(n:ℕ):Finset ℕ :=
  (((universalSelected h n).P).powerset.filter (universalGoodEvent h n)).image chosenPrimeProduct

lemma universal_family_mem {x:ℕ→ℝ}(h:UniversalHyp x){n a:ℕ}
    (ha:a∈universalStageFamily h n) :
    ∃R:Finset ℕ,R⊆(universalSelected h n).P ∧ universalGoodEvent h n R ∧
      chosenPrimeProduct R=a := by
  obtain ⟨R,hR,he⟩:=Finset.mem_image.mp ha
  obtain ⟨hs,hh⟩:=Finset.mem_filter.mp hR
  exact ⟨R,Finset.mem_powerset.mp hs,hh,he⟩

lemma universal_family_support {x:ℕ→ℝ}(h:UniversalHyp x){n a:ℕ}
    (ha:a∈universalStageFamily h n) :
    a.primeFactors⊆(universalSelected h n).P ∧
    a.primeFactors.card=(universalSelected h n).k ∧
    Squarefree a ∧ a≤(universalSelected h n).D.y^20 ∧
    ¬universalPastBad h n a.primeFactors := by
  obtain ⟨R,hR,hG,rfl⟩:=universal_family_mem h ha
  have hp:∀p∈R,p.Prime:=fun p hp=>(universalStage_prime (universalSelected h n) p (hR hp)).1
  have he:(chosenPrimeProduct R).primeFactors=R:=Nat.primeFactors_prod hp
  rw [he]
  exact ⟨hR,hG.1,primeProd_squarefree R hp,hG.2.2,hG.2.1⟩

lemma universal_family_nontrivial {x:ℕ→ℝ}(h:UniversalHyp x){n a:ℕ}
    (ha:a∈universalStageFamily h n) : 1<a ∧ Squarefree a := by
  have hs:=universal_family_support h ha
  have hc:0<a.primeFactors.card:=by
    rw [hs.2.1]
    exact (universalStage_hyp (universalSelected h n)).1
  exact ⟨Nat.nonempty_primeFactors.mp (Finset.card_pos.mp hc),hs.2.2.1⟩

lemma universal_family_sum_eq {x:ℕ→ℝ}(h:UniversalHyp x)(n:ℕ):
    (∑a∈universalStageFamily h n,(a:ℝ)⁻¹)=
      primeEulerProduct (universalSelected h n).P *
        eventProb (universalSelected h n).P reciprocalBernoulli (universalGoodEvent h n) := by
  let P:=(universalSelected h n).P
  let E:=universalGoodEvent h n
  have hp:∀p∈P,p.Prime:=fun p hP=>(universalStage_prime (universalSelected h n) p hP).1
  have hinj:Set.InjOn chosenPrimeProduct ↑(P.powerset.filter E) := by
    intro S hS R hR he
    have hs:S⊆P:=Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
    have hr:R⊆P:=Finset.mem_powerset.mp (Finset.mem_filter.mp hR).1
    have h1:(chosenPrimeProduct S).primeFactors=S:=Nat.primeFactors_prod (fun p h=>hp p (hs h))
    have h2:(chosenPrimeProduct R).primeFactors=R:=Nat.primeFactors_prod (fun p h=>hp p (hr h))
    rw [he] at h1
    exact h1.symm.trans h2
  change (∑a∈(P.powerset.filter E).image chosenPrimeProduct,(a:ℝ)⁻¹)=_
  rw [Finset.sum_image hinj,ess_weighted_event hp]
  apply Finset.sum_congr rfl
  intro R _
  rw [chosenPrimeProduct,Nat.cast_prod,Finset.prod_inv_distrib]

lemma universal_family_nonempty {x:ℕ→ℝ}(h:UniversalHyp x)(n:ℕ):
    (universalStageFamily h n).Nonempty := by
  let S:=universalSelected h n
  have hq:0<S.q:=universalStage_q_pos S
  change 0<Real.sqrt S.h*pointMass S.P S.k at hq
  have hp:0<pointMass S.P S.k:=by
    by_contra! hn
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) hn)) hq
  have he:0<eventProb S.P reciprocalBernoulli (universalGoodEvent h n):=
    (div_pos hp (by norm_num)).trans_le (universalStage_good_le h n)
  have hZ:0<primeEulerProduct S.P:=by
    unfold primeEulerProduct
    exact Finset.prod_pos (fun _ _=>by positivity)
  have hsum:=universal_family_sum_eq h n
  have hsumpos:0<∑a∈universalStageFamily h n,(a:ℝ)⁻¹:=by
    rw [hsum]
    exact mul_pos hZ he
  by_contra hn
  rw [Finset.not_nonempty_iff_eq_empty.mp hn,Finset.sum_empty] at hsumpos
  exact (lt_irrefl _ hsumpos)

def universalGlobalA {x:ℕ→ℝ}(h:UniversalHyp x):Set ℕ :=
  {a|∃n,a∈universalStageFamily h n}

theorem universal_global_primitive {x:ℕ→ℝ}(h:UniversalHyp x):
    PrimitiveSquarefree (universalGlobalA h) := by
  constructor
  · intro a ha
    obtain ⟨n,hn⟩:=ha
    exact universal_family_nontrivial h hn
  · intro a ha b hb hd
    obtain ⟨i,hi⟩:=ha
    obtain ⟨j,hj⟩:=hb
    have hA:=universal_family_support h hi
    have hB:=universal_family_support h hj
    have hb1:1<b:=(universal_family_nontrivial h hj).1
    have hsub:a.primeFactors⊆b.primeFactors:=Nat.primeFactors_mono hd (by omega)
    have hc:=Finset.card_le_card hsub
    rw [hA.2.1,hB.2.1] at hc
    have hij:i≤j:=(universalSelected_k_strict h).le_iff_le.mp hc
    rcases lt_or_eq_of_le hij with hlt|he
    · have hsob:a.primeFactors⊆b.primeFactors∩(universalSelected h i).P:=
        Finset.subset_inter hsub hA.1
      have hh:=Finset.card_le_card hsob
      rw [hA.2.1] at hh
      exact False.elim (hB.2.2.2.2 ⟨i,hlt,hh⟩)
    · subst j
      have heq:a.primeFactors=b.primeFactors:=
        Finset.eq_of_subset_of_card_le hsub (by rw [hA.2.1,hB.2.1])
      rw [←Nat.prod_primeFactors_of_squarefree hA.2.2.1,heq,Nat.prod_primeFactors_of_squarefree hB.2.2.1]

theorem universal_global_infinite {x:ℕ→ℝ}(h:UniversalHyp x):
    (universalGlobalA h).Infinite := by
  let f:ℕ→ℕ:=fun n=>Classical.choose (universal_family_nonempty h n)
  have hf(n:ℕ):f n∈universalStageFamily h n:=Classical.choose_spec (universal_family_nonempty h n)
  have hinj:Function.Injective f:=by
    intro i j he
    have hi: (f i).primeFactors.card=(universalSelected h i).k:=(universal_family_support h (hf i)).2.1
    have hj: (f j).primeFactors.card=(universalSelected h j).k:=(universal_family_support h (hf j)).2.1
    rw [he] at hi
    exact (universalSelected_k_strict h).injective (hi.symm.trans hj)
  apply (Set.infinite_range_of_injective hinj).mono
  rintro a ⟨n,rfl⟩
  exact ⟨n,hf n⟩

def universalNormDen : ℝ := 84*Real.exp 16*(4+16*Real.log 100)

lemma universalNormDen_pos : 0<universalNormDen := by
  unfold universalNormDen
  have hlog:0≤Real.log 100:=Real.log_nonneg (by norm_num)
  positivity

lemma universal_normalized_lower {x:ℕ→ℝ}(h:UniversalHyp x)(n:ℕ):
    (universalSelected h n).q/universalNormDen≤
      normalizedBelowReal (universalGlobalA h) (x (universalSelected h n).idx) := by
  let S:=universalSelected h n
  let A:=universalGlobalA h
  let F:=universalStageFamily h n
  let P:ℝ:=pointMass S.P S.k/4
  have hp:0≤P:=div_nonneg (pointMass_nonneg _ _) (by norm_num)
  have hh:0≤S.h:=by have:=universalStage_large S;linarith
  have hF:∀a∈F,a∈A ∧ a≤S.D.y^20:=by
    intro a ha
    exact ⟨⟨n,ha⟩,(universal_family_support h ha).2.2.2.1⟩
  have hR:primeEulerProduct S.P*P≤∑a∈F,(a:ℝ)⁻¹:=by
    dsimp [F]
    rw [universal_family_sum_eq]
    exact mul_le_mul_of_nonneg_left (universalStage_good_le h n) (essEuler_nonneg _)
  have H:=prescribed_normalized_good_lower S.D (by norm_num : 100≤(100:ℕ))
    (by linarith only [h.hx S.idx]) hh (universalStage_h_le_L S) hp hF hR
  change S.q/universalNormDen≤_
  calc
    _=Real.sqrt S.h/(21*Real.exp 16*(4+16*Real.log 100))*P:=by
      unfold universalNormDen
      change (Real.sqrt S.h*pointMass S.P S.k) /
          (84*Real.exp 16*(4+16*Real.log 100)) =
        Real.sqrt S.h/(21*Real.exp 16*(4+16*Real.log 100))*(pointMass S.P S.k/4)
      have hE:Real.exp 16≠0:=Real.exp_ne_zero _
      have hG:4+16*Real.log 100≠0:=by
        have hl:0≤Real.log 100:=Real.log_nonneg (by norm_num)
        linarith
      field_simp [hE,hG] <;> ring
    _≤_:=H

end
end ESS1967
