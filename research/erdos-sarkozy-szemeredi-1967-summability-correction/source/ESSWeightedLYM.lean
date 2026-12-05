module
public import ESSWeightedLayerMonotone

@[expose] public section
namespace ESS1967.WeightedLYM
open Finset BenkoskiErdos1974
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 450000
variable {α:Type*} [DecidableEq α]

/-- Layer probability of an actual event. -/
def layerHit (P:Finset α) (w:α→ℝ) (k:ℕ) (E:Finset α→Prop):ℝ:=
  layerAvg P w k (fun S=>eventIndicator (E S))

def weightedAntichain (F:Finset (Finset α)):Prop:=
  ∀ A∈F,∀ B∈F,A⊆B→A=B

def shadowAt (F:Finset (Finset α)) (k:ℕ) (S:Finset α):Prop:=
  ∃A∈F,A.card≤k ∧ A⊆S

def upperShadow (F:Finset (Finset α)) (S:Finset α):Prop:=
  ∃A∈F,A⊆S

lemma layerHit_nonneg {P:Finset α}{w:α→ℝ}
    (hw:∀p∈P,0<w p){k:ℕ}(hk:k≤P.card) (E:Finset α→Prop):
    0≤layerHit P w k E:=by
  rw [←layerAvg_const hw hk 0]
  apply layerAvg_mono_fun hw
  intro S _ _
  by_cases h:E S <;> simp [layerHit,h]

lemma layerHit_le_one {P:Finset α}{w:α→ℝ}
    (hw:∀p∈P,0<w p){k:ℕ}(hk:k≤P.card) (E:Finset α→Prop):
    layerHit P w k E≤1:=by
  rw [←layerAvg_const hw hk 1]
  apply layerAvg_mono_fun hw
  intro S _ _
  by_cases h:E S <;> simp [layerHit,h]

lemma layerHit_mono_event {P:Finset α}{w:α→ℝ}{k:ℕ}{E G:Finset α→Prop}
    (hw:∀p∈P,0<w p) (h:∀S⊆P,S.card=k→E S→G S):
    layerHit P w k E≤layerHit P w k G:=by
  apply layerAvg_mono_fun hw
  intro S hs hk
  by_cases he:E S
  · have hg:=h S hs hk he
    simp [he,hg]
  · by_cases hg:G S <;> simp [he,hg]

lemma shadowAt_upward (F:Finset (Finset α)) (k:ℕ):
    Monotone (fun S=>eventIndicator (shadowAt F k S)):=by
  intro S R hs
  by_cases h:shadowAt F k S
  · obtain ⟨A,hA,hk,ha⟩:=h
    have hS:shadowAt F k S:=⟨A,hA,hk,ha⟩
    have hR:shadowAt F k R:=⟨A,hA,hk,ha.trans hs⟩
    simp [hS,hR]
  · by_cases hr:shadowAt F k R <;> simp [h,hr]

lemma shadowAt_succ_indicator {F:Finset (Finset α)}(hF:weightedAntichain F)
    {k:ℕ}{S:Finset α}(hS:S.card=k+1):
    eventIndicator (shadowAt F (k+1) S)=
      eventIndicator (shadowAt F k S)+eventIndicator (S∈F):=by
  have hOld:shadowAt F k S→shadowAt F (k+1) S:=by
    rintro ⟨A,hA,hk,ha⟩
    exact ⟨A,hA,by omega,ha⟩
  have hNew:S∈F→shadowAt F (k+1) S:=fun hs=>⟨S,hs,hS.le,subset_rfl⟩
  have hdisj:shadowAt F k S→S∉F:=by
    rintro ⟨A,hA,hk,ha⟩ hs
    have he:=hF A hA S hs ha
    rw [he,hS] at hk
    omega
  have hcover:shadowAt F (k+1) S→shadowAt F k S∨S∈F:=by
    rintro ⟨A,hA,hk,ha⟩
    by_cases hle:A.card≤k
    · exact Or.inl ⟨A,hA,hle,ha⟩
    · have hEq:A.card=S.card:=by omega
      have he:A=S:=Finset.eq_of_subset_of_card_le ha hEq.ge
      exact Or.inr (he ▸ hA)
  by_cases hO:shadowAt F k S
  · simp [hO,hOld hO,hdisj hO]
  · by_cases hN:S∈F
    · simp [hO,hN,hNew hN]
    · have he:¬shadowAt F (k+1) S:=fun h=>(hcover h).elim hO hN
      simp [hO,hN,he]

lemma layerHit_shadowAt_succ {P:Finset α}{w:α→ℝ}
    (hw:∀p∈P,0<w p){F:Finset (Finset α)}(hF:weightedAntichain F) (k:ℕ):
    layerHit P w (k+1) (shadowAt F (k+1))=
      layerHit P w (k+1) (shadowAt F k)+layerHit P w (k+1) (fun S=>S∈F):=by
  unfold layerHit
  rw [←layerAvg_add]
  apply le_antisymm
  · exact layerAvg_mono_fun hw (fun S _ hk=>(shadowAt_succ_indicator hF hk).le)
  · exact layerAvg_mono_fun hw (fun S _ hk=>(shadowAt_succ_indicator hF hk).ge)

/-- Weighted LYM inequality with the stronger cumulative upper-shadow
conclusion. The weighted layer distribution is literal; no unverified
existence of a monotone chain is a hypothesis. -/
theorem weighted_lym_truncated (P:Finset α) (w:α→ℝ)
    (hw:∀p∈P,0<w p) (F:Finset (Finset α)) (hF:weightedAntichain F):
    ∀l≤P.card, (∑k∈range (l+1),layerHit P w k (fun S=>S∈F))≤
      layerHit P w l (shadowAt F l):=by
  intro l
  induction l with
  | zero =>
    intro _
    simp only [Nat.zero_add,Finset.range_one,Finset.sum_singleton,layerHit,layerAvg_zero]
    have he:shadowAt F 0 (∅:Finset α)↔(∅:Finset α)∈F:=by
      constructor
      · rintro ⟨A,hA,_,ha⟩
        have hEq:A=∅:=Finset.subset_empty.mp ha
        exact hEq ▸ hA
      · intro h
        exact ⟨∅,h,by simp,subset_rfl⟩
    rw [he]
  | succ l ih =>
    intro hl
    rw [Finset.sum_range_succ]
    have hi:=ih (Nat.le_of_succ_le hl)
    have hm:layerHit P w l (shadowAt F l)≤layerHit P w (l+1) (shadowAt F l):=
      layerAvg_mono_rank P w hw _ (shadowAt_upward F l) l hl
    have hs:=layerHit_shadowAt_succ hw hF l
    linarith only [hi,hm,hs]

theorem weighted_lym_shadow (P:Finset α) (w:α→ℝ)
    (hw:∀p∈P,0<w p) (F:Finset (Finset α)) (hF:weightedAntichain F)
    {l:ℕ}(hl:l≤P.card):
    (∑k∈range (l+1),layerHit P w k (fun S=>S∈F))≤
      layerHit P w l (upperShadow F):=by
  refine (weighted_lym_truncated P w hw F hF l hl).trans ?_
  apply layerHit_mono_event hw
  intro S _ _
  rintro ⟨A,hA,_,ha⟩
  exact ⟨A,hA,ha⟩

theorem weighted_lym (P:Finset α) (w:α→ℝ)
    (hw:∀p∈P,0<w p) (F:Finset (Finset α)) (hF:weightedAntichain F):
    (∑k∈range (P.card+1),layerHit P w k (fun S=>S∈F))≤1:=
  (weighted_lym_shadow P w hw F hF le_rfl).trans
    (layerHit_le_one hw le_rfl (upperShadow F))

/-- Summation form for the shadow-tail inequality with an arbitrary
nonnegative layer distribution, in particular the exact Bernoulli count law. -/
theorem weighted_shadow_tail (P:Finset α) (w:α→ℝ)
    (hw:∀p∈P,0<w p) (F:Finset (Finset α)) (hF:weightedAntichain F)
    (d:ℕ→ℝ) (hd:∀k,0≤d k):
    (∑ k∈range (P.card+1),layerHit P w k (fun S=>S∈F)*
      (∑l∈(range (P.card+1)).filter (fun l=>k≤l),d l))≤
      ∑ l∈range (P.card+1),d l*layerHit P w l (upperShadow F):=by
  classical
  simp_rw [Finset.sum_filter,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro l hl
  have hl' : l≤P.card:=by have:=Finset.mem_range.mp hl;omega
  have hf:(range (P.card+1)).filter (fun k=>k≤l)=range (l+1):=by
    ext k
    simp only [Finset.mem_filter,Finset.mem_range]
    omega
  calc
    _=∑k∈(range (P.card+1)).filter (fun k=>k≤l),
        layerHit P w k (fun S=>S∈F)*d l:=by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro k _
      split <;> simp_all
    _=d l*∑k∈range (l+1),layerHit P w k (fun S=>S∈F):=by
      rw [hf,Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _=>mul_comm _ _)
    _≤_:=mul_le_mul_of_nonneg_left (weighted_lym_shadow P w hw F hF hl') (hd l)

#print axioms weighted_lym
#print axioms weighted_lym_shadow
#print axioms weighted_shadow_tail
end
end ESS1967.WeightedLYM
