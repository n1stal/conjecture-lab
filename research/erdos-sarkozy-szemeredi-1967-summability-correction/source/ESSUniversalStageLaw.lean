module
public import ESSUniversalState
public import ESSCountGeometry

@[expose] public section
namespace ESS1967
open Finset BenkoskiErdos1974
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 500000

def universalPastBad {x:ℕ→ℝ}(h:UniversalHyp x)(n:ℕ)(R:Finset ℕ):Prop :=
  ∃i<n,(universalSelected h i).k≤(R∩(universalSelected h i).P).card

def universalGoodEvent {x:ℕ→ℝ}(h:UniversalHyp x)(n:ℕ)(R:Finset ℕ):Prop :=
  R.card=(universalSelected h n).k ∧
  ¬universalPastBad h n R ∧ chosenPrimeProduct R≤(universalSelected h n).D.y^20

lemma universalSelected_prefix_mono {x:ℕ→ℝ}(h:UniversalHyp x){i j:ℕ}(hij:i≤j):
    (universalSelected h i).P⊆(universalSelected h j).P :=
  essWindow_subset ((universalSelected_y_strict h).monotone hij)

lemma universal_pastBad_restrict {x:ℕ→ℝ}(h:UniversalHyp x)(n:ℕ)(R:Finset ℕ):
    universalPastBad h (n+1) (R∩(universalSelected h n).P)↔
      universalPastBad h (n+1) R := by
  unfold universalPastBad
  constructor <;> rintro ⟨i,hi,hc⟩ <;> refine ⟨i,hi,?_⟩
  · have hs:=essCount_restrict (S:=R) (universalSelected_prefix_mono h (show i≤n by omega))
    unfold essCount at hs
    rwa [hs] at hc
  · have hs:=essCount_restrict (S:=R) (universalSelected_prefix_mono h (show i≤n by omega))
    unfold essCount at hs
    rwa [hs]

lemma universal_pastBad_marginal {x:ℕ→ℝ}(h:UniversalHyp x)(n:ℕ):
    eventProb (universalSelected h n).P reciprocalBernoulli (universalPastBad h (n+1))≤
      9/2048 := by
  let Q:=(universalSelected h n).P
  let E:=fun i R=>(universalSelected h i).k≤(R∩(universalSelected h i).P).card
  have ha:∀p∈Q,0≤reciprocalBernoulli p∧reciprocalBernoulli p≤1:=
    fun p _=>reciprocalBernoulli_bounds p
  have hm:eventProb Q reciprocalBernoulli (universalPastBad h (n+1))≤
      eventProb Q reciprocalBernoulli (fun R=>∃i∈range (n+1), E i R):=by
    apply eventProb_mono ha
    intro R _ hbad
    obtain ⟨i,hi,he⟩:=hbad
    exact ⟨i,Finset.mem_range.mpr hi,he⟩
  have hsum:=eventProb_union_le Q reciprocalBernoulli ha (range (n+1)) E
  have heq: (∑i∈range (n+1),eventProb Q reciprocalBernoulli (E i))=
      ∑i∈range (n+1),(universalSelected h i).tail:=by
    apply Finset.sum_congr rfl
    intro i hi
    have hsub:=universalSelected_prefix_mono h (show i≤n by have:=Finset.mem_range.mp hi;omega)
    exact eventProb_restrict hsub reciprocalBernoulli (fun R=>(universalSelected h i).k≤R.card)
  exact hm.trans (hsum.trans (heq.le.trans (universalTail_uniform h (n+1))))

/-- Conditional on an exact new quota, the probability of meeting ANY
earlier quota is at most 1/16, using the entire old prefix at once. -/
theorem universal_pastBad_joint_le {x:ℕ→ℝ}(h:UniversalHyp x)(n:ℕ):
    eventProb (universalSelected h n).P reciprocalBernoulli
      (fun R=>R.card=(universalSelected h n).k∧universalPastBad h n R)≤
        pointMass (universalSelected h n).P (universalSelected h n).k /16 := by
  cases n with
  | zero =>
    let S:=universalSelected h 0
    have hzero:eventProb S.P reciprocalBernoulli
      (fun R=>R.card=S.k∧universalPastBad h 0 R)=0:=by
      unfold eventProb universalPastBad
      calc
        _=sampleAvg S.P reciprocalBernoulli (fun _=>0):=by
          apply sampleAvg_congr
          intro R _
          apply eventIndicator_neg
          rintro ⟨_,i,hi,_⟩
          omega
        _=0:=sampleAvg_const _ _ _
    rw [hzero]
    exact div_nonneg (pointMass_nonneg _ _) (by norm_num)
  | succ n =>
    let S:=universalSelected h (n+1)
    let Q:=(universalSelected h n).P
    let E:=universalPastBad h (n+1)
    have hr:=universalSelected_prefix_ready h n
    change UniversalPrefixReady S.P Q S.k at hr
    have hdom:=ess_universal_prefix_domination (by norm_num : 100≤(100:ℕ))
      (universalStage_prime S) hr.1 hr.2.1 hr.2.2.1 hr.2.2.2 E
    have hmono:eventProb S.P reciprocalBernoulli (fun R=>R.card=S.k∧E R)≤
        eventProb S.P reciprocalBernoulli (fun R=>R.card=S.k∧E (R∩Q)):=by
      apply eventProb_mono (fun p _=>reciprocalBernoulli_bounds p)
      intro R _ hR
      exact ⟨hR.1,(universal_pastBad_restrict h n R).mpr hR.2⟩
    have hm:=universal_pastBad_marginal h n
    change eventProb Q reciprocalBernoulli E≤9/2048 at hm
    have hp:0≤pointMass S.P S.k:=pointMass_nonneg _ _
    change eventProb S.P reciprocalBernoulli (fun R=>R.card=S.k∧E (R∩Q))≤
      2*eventProb Q reciprocalBernoulli E*pointMass S.P S.k at hdom
    calc
      _≤_:=hmono
      _≤2*eventProb Q reciprocalBernoulli E*pointMass S.P S.k:=hdom
      _≤(2*(9/2048))*pointMass S.P S.k:=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by norm_num)) hp
      _≤pointMass S.P S.k/16:=by linarith only [hp]

theorem universalStage_good_le {x:ℕ→ℝ}(h:UniversalHyp x)(n:ℕ):
    pointMass (universalSelected h n).P (universalSelected h n).k /4≤
      eventProb (universalSelected h n).P reciprocalBernoulli (universalGoodEvent h n) := by
  let S:=universalSelected h n
  let E:=fun R:Finset ℕ=>R.card=S.k∧chosenPrimeProduct R≤S.D.y^20
  let F:=fun R:Finset ℕ=>R.card=S.k∧universalPastBad h n R
  have ha:∀p∈S.P,0≤reciprocalBernoulli p∧reciprocalBernoulli p≤1:=
    fun p _=>reciprocalBernoulli_bounds p
  have hy:1<S.D.y:=by have:=S.D.above;omega
  have hlog:pointMass S.P S.k/2≤eventProb S.P reciprocalBernoulli E:=by
    apply ess_log_good_lower hy
    · intro p hp
      have hP:=primeWindow_members hp
      exact ⟨hP.2.2,hP.2.1⟩
    · intro p hp
      exact ess_card_include_real (by norm_num : 100≤(100:ℕ)) (universalStage_large S)
        (universalStage_hyp S).2.1 (universalStage_prime S) hp
  have hbad:eventProb S.P reciprocalBernoulli F≤pointMass S.P S.k/16:=
    universal_pastBad_joint_le h n
  have hd:=eventProb_diff_lower ha E F
  have hm:eventProb S.P reciprocalBernoulli (fun R=>E R∧¬F R)≤
      eventProb S.P reciprocalBernoulli (universalGoodEvent h n):=by
    apply eventProb_mono ha
    intro R _ hR
    refine ⟨hR.1.1,?_,hR.1.2⟩
    intro hp
    exact hR.2 ⟨hR.1.1,hp⟩
  have hp:0≤pointMass S.P S.k:=pointMass_nonneg _ _
  change pointMass S.P S.k/4≤_
  linarith only [hlog,hbad,hd,hm,hp]

end
end ESS1967
