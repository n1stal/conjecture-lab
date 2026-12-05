module
public import ESSWeightedCount
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
namespace ESS1967.WeightedLYM
open Finset
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 350000
variable {α:Type*} [DecidableEq α]

/-- Actual product weight on a finite subset. -/
def subsetWeight (w:α→ℝ) (S:Finset α):ℝ:=∏p∈S,w p

/-- Unnormalized weighted sum over a single cardinality layer. -/
def layerMass (P:Finset α) (w:α→ℝ) (k:ℕ) (f:Finset α→ℝ):ℝ:=
  ∑S∈P.powersetCard k, subsetWeight w S*f S

def layerTotal (P:Finset α) (w:α→ℝ) (k:ℕ):ℝ:=
  ∑S∈P.powersetCard k, subsetWeight w S

def layerAvg (P:Finset α) (w:α→ℝ) (k:ℕ) (f:Finset α→ℝ):ℝ:=
  layerMass P w k f/layerTotal P w k

lemma subsetWeight_nonneg {P S:Finset α} {w:α→ℝ}
    (hw:∀p∈P,0<w p) (hS:S⊆P):0≤subsetWeight w S:=by
  unfold subsetWeight
  exact Finset.prod_nonneg (fun p hp=>(hw p (hS hp)).le)

lemma subsetWeight_pos {P S:Finset α} {w:α→ℝ}
    (hw:∀p∈P,0<w p) (hS:S⊆P):0<subsetWeight w S:=by
  unfold subsetWeight
  exact Finset.prod_pos (fun p hp=>hw p (hS hp))

lemma layerTotal_nonneg {P:Finset α}{w:α→ℝ}
    (hw:∀p∈P,0<w p) (k:ℕ):0≤layerTotal P w k:=by
  unfold layerTotal
  exact Finset.sum_nonneg (fun S hS=>subsetWeight_nonneg hw (Finset.mem_powersetCard.mp hS).1)

lemma layerTotal_pos {P:Finset α}{w:α→ℝ}
    (hw:∀p∈P,0<w p){k:ℕ}(hk:k≤P.card):0<layerTotal P w k:=by
  obtain ⟨S,hS⟩:=Finset.powersetCard_nonempty.mpr hk
  unfold layerTotal
  exact Finset.sum_pos' (fun R hR=>subsetWeight_nonneg hw (Finset.mem_powersetCard.mp hR).1)
    ⟨S,hS,subsetWeight_pos hw (Finset.mem_powersetCard.mp hS).1⟩

@[simp] lemma layerTotal_zero (P:Finset α) (w:α→ℝ):layerTotal P w 0=1:=by
  simp [layerTotal,subsetWeight]

@[simp] lemma layerAvg_zero (P:Finset α) (w:α→ℝ) (f:Finset α→ℝ):
    layerAvg P w 0 f=f ∅:=by
  simp [layerAvg,layerMass,subsetWeight]

lemma layerTotal_above {P:Finset α}{w:α→ℝ}{k:ℕ}(hk:P.card<k):
    layerTotal P w k=0:=by
  simp [layerTotal,Finset.powersetCard_eq_empty.mpr hk]

lemma layerMass_above {P:Finset α}{w:α→ℝ}{k:ℕ}(hk:P.card<k) (f:Finset α→ℝ):
    layerMass P w k f=0:=by
  simp [layerMass,Finset.powersetCard_eq_empty.mpr hk]

lemma layerMass_eq_total_mul_avg {P:Finset α}{w:α→ℝ}
    (hw:∀p∈P,0<w p) (k:ℕ) (f:Finset α→ℝ):
    layerMass P w k f=layerTotal P w k*layerAvg P w k f:=by
  by_cases hk:k≤P.card
  · unfold layerAvg
    field_simp [(layerTotal_pos hw hk).ne'] <;> ring
  · rw [layerMass_above (Nat.lt_of_not_ge hk),layerTotal_above (Nat.lt_of_not_ge hk),zero_mul]

lemma layerAvg_mono_fun {P:Finset α}{w:α→ℝ}{k:ℕ}{f g:Finset α→ℝ}
    (hw:∀p∈P,0<w p)
    (hfg:∀S⊆P,S.card=k→f S≤g S):
    layerAvg P w k f≤layerAvg P w k g:=by
  unfold layerAvg
  apply div_le_div_of_nonneg_right _ (layerTotal_nonneg hw k)
  unfold layerMass
  apply Finset.sum_le_sum
  intro S hS
  obtain ⟨hs,hk⟩:=Finset.mem_powersetCard.mp hS
  exact mul_le_mul_of_nonneg_left (hfg S hs hk) (subsetWeight_nonneg hw hs)

lemma layerAvg_const {P:Finset α}{w:α→ℝ}{k:ℕ}
    (hw:∀p∈P,0<w p) (hk:k≤P.card) (c:ℝ):
    layerAvg P w k (fun _=>c)=c:=by
  unfold layerAvg layerMass
  rw [←Finset.sum_mul]
  change (layerTotal P w k*c)/layerTotal P w k=c
  field_simp [(layerTotal_pos hw hk).ne']

lemma layerAvg_add (P:Finset α) (w:α→ℝ) (k:ℕ) (f g:Finset α→ℝ):
    layerAvg P w k (fun S=>f S+g S)=layerAvg P w k f+layerAvg P w k g:=by
  unfold layerAvg layerMass
  simp only [mul_add,Finset.sum_add_distrib,add_div]

/-- Exact splitting by the last coordinate, for any real observable. -/
lemma layerMass_insert {P:Finset α}{p:α}(hp:p∉P) (w:α→ℝ) (k:ℕ) (f:Finset α→ℝ):
    layerMass (insert p P) w (k+1) f =
      layerMass P w (k+1) f + w p*layerMass P w k (fun S=>f (insert p S)):=by
  classical
  have hinj : Set.InjOn (insert p) (↑(P.powersetCard k):Set (Finset α)) := by
    intro S hS R hR he
    have hsp:p∉S:=fun h=>hp ((Finset.mem_powersetCard.mp hS).1 h)
    have hrp:p∉R:=fun h=>hp ((Finset.mem_powersetCard.mp hR).1 h)
    have h:=congrArg (Finset.erase · p) he
    rwa [Finset.erase_insert hsp,Finset.erase_insert hrp] at h
  have hd:Disjoint (P.powersetCard (k+1)) ((P.powersetCard k).image (insert p)):=by
    apply Finset.disjoint_left.mpr
    intro S hS hS'
    obtain ⟨R,hR,hr⟩:=Finset.mem_image.mp hS'
    have hps:p∈S:=by rw [←hr];exact Finset.mem_insert_self _ _
    exact hp ((Finset.mem_powersetCard.mp hS).1 hps)
  unfold layerMass
  rw [show (k+1:ℕ)=k.succ by omega,Finset.powersetCard_succ_insert hp,
    Finset.sum_union hd,Finset.sum_image hinj,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro S hS
  have hps:p∉S:=fun h=>hp ((Finset.mem_powersetCard.mp hS).1 h)
  unfold subsetWeight
  rw [Finset.prod_insert hps]
  ring

lemma layerTotal_insert {P:Finset α}{p:α}(hp:p∉P) (w:α→ℝ) (k:ℕ):
    layerTotal (insert p P) w (k+1)=layerTotal P w (k+1)+w p*layerTotal P w k:=by
  simpa [layerMass,layerTotal] using layerMass_insert hp w k (fun _=>1)

lemma layerTotal_logconcave_cross {P:Finset α}{w:α→ℝ}
    (hw:∀p∈P,0<w p)
    (hl:∀k,layerTotal P w k*layerTotal P w (k+2)≤(layerTotal P w (k+1))^2)
    (k:ℕ):
    layerTotal P w k*layerTotal P w (k+3)≤layerTotal P w (k+1)*layerTotal P w (k+2):=by
  by_cases hk:k+2≤P.card
  · have h1:=layerTotal_pos hw (show k+1≤P.card by omega)
    have h2:=layerTotal_pos hw hk
    have ha:=hl k
    have hb:=hl (k+1)
    have hmul : (layerTotal P w k*layerTotal P w (k+2))*
        (layerTotal P w (k+1)*layerTotal P w (k+3))≤
          (layerTotal P w (k+1))^2*(layerTotal P w (k+2))^2:=by
      apply mul_le_mul ha hb
      · exact mul_nonneg h1.le (layerTotal_nonneg hw _)
      · exact sq_nonneg _
    apply le_of_mul_le_mul_left _ (mul_pos h1 h2)
    calc
      _=(layerTotal P w k*layerTotal P w (k+2))*
        (layerTotal P w (k+1)*layerTotal P w (k+3)):=by ring
      _≤_:=hmul
      _=_:=by ring
  · rw [layerTotal_above (show P.card<k+3 by omega),mul_zero]
    exact mul_nonneg (layerTotal_nonneg hw _) (layerTotal_nonneg hw _)

/-- The elementary symmetric coefficients of positive product weights
are log-concave (unnormalized Newton inequality). The proof uses only
convolution with (1,w) and positivity of the finite support. -/
theorem layerTotal_logconcave (P:Finset α) (w:α→ℝ) (hw:∀p∈P,0<w p):
    ∀k,layerTotal P w k*layerTotal P w (k+2)≤(layerTotal P w (k+1))^2:=by
  classical
  induction P using Finset.induction_on with
  | empty =>
    intro k
    rw [layerTotal_above (k:=k+2) (by simp),mul_zero]
    exact sq_nonneg _
  | insert p P hp ih =>
    have hwp:0<w p:=hw p (Finset.mem_insert_self _ _)
    have hwP:∀q∈P,0<w q:=fun q hq=>hw q (Finset.mem_insert_of_mem hq)
    specialize ih hwP
    intro k
    cases k with
    | zero =>
      simp only [layerTotal_zero,one_mul]
      rw [layerTotal_insert hp w 1,layerTotal_insert hp w 0,layerTotal_zero]
      have h:=ih 0
      simp only [layerTotal_zero,one_mul,Nat.zero_add] at h
      nlinarith only [h,mul_nonneg hwp.le (layerTotal_nonneg hwP 1),sq_nonneg (w p)]
    | succ k =>
      change layerTotal (insert p P) w (k+1)*layerTotal (insert p P) w ((k+2)+1)≤
        (layerTotal (insert p P) w ((k+1)+1))^2
      rw [layerTotal_insert hp w (k+2),layerTotal_insert hp w (k+1),
        layerTotal_insert hp w k]
      have h1:=ih k
      have h2:=ih (k+1)
      have h3:=layerTotal_logconcave_cross hwP ih k
      have hc:=mul_le_mul_of_nonneg_left h3 hwp.le
      have hd:=mul_le_mul_of_nonneg_left h1 (sq_nonneg (w p))
      nlinarith only [h2,hc,hd]

#print axioms layerTotal_logconcave
end
end ESS1967.WeightedLYM
