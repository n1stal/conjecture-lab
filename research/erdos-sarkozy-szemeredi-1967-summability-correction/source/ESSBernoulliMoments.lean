module
public import ESSBase

@[expose] public section
noncomputable section
namespace ESS1967
open BenkoskiErdos1974 Finset
open scoped BigOperators Classical

def bernoulliMean (P : Finset ℕ) (a : ℕ→ℝ) : ℝ := ∑ p∈P,a p

def bernoulliVariance (P : Finset ℕ) (a : ℕ→ℝ) : ℝ :=
  ∑ p∈P,a p*(1-a p)

def bernoulliCenter (P : Finset ℕ) (a : ℕ→ℝ) (S : Finset ℕ) : ℝ :=
  (S.card:ℝ)-bernoulliMean P a

theorem bernoulliMean_insert {p : ℕ} {P : Finset ℕ} (hp:p∉P) (a:ℕ→ℝ) :
    bernoulliMean (insert p P) a= a p+bernoulliMean P a := by
  simp [bernoulliMean, hp]

theorem bernoulliVariance_insert {p : ℕ} {P : Finset ℕ} (hp:p∉P) (a:ℕ→ℝ) :
    bernoulliVariance (insert p P) a= a p*(1-a p)+bernoulliVariance P a := by
  simp [bernoulliVariance,hp]

theorem bernoulliVariance_nonneg {P : Finset ℕ} {a : ℕ→ℝ}
    (ha:∀p∈P,0≤a p∧a p≤1) : 0≤bernoulliVariance P a := by
  apply sum_nonneg
  intro p hp
  exact mul_nonneg (ha p hp).1 (sub_nonneg.mpr (ha p hp).2)

theorem bernoulliCenter_insert_absent {p:ℕ}{P S:Finset ℕ}
    (hp:p∉P) (a:ℕ→ℝ) :
    bernoulliCenter (insert p P) a S=bernoulliCenter P a S-a p := by
  rw [bernoulliCenter,bernoulliMean_insert hp,bernoulliCenter]
  ring

theorem bernoulliCenter_insert_present {p:ℕ}{P S:Finset ℕ}
    (hp:p∉P) (hS:S⊆P) (a:ℕ→ℝ) :
    bernoulliCenter (insert p P) a (insert p S)=bernoulliCenter P a S+1-a p := by
  have hpS:p∉S:=fun h=>hp (hS h)
  rw [bernoulliCenter,bernoulliMean_insert hp,bernoulliCenter,card_insert_of_notMem hpS]
  push_cast
  ring

/-- Exact centered expectation for arbitrary finite Bernoulli parameters. -/
theorem bernoulli_center_mean (P:Finset ℕ) (a:ℕ→ℝ) :
    sampleAvg P a (bernoulliCenter P a)=0 := by
  induction P using Finset.induction_on with
  | empty => simp [sampleAvg,sampleWeight,bernoulliCenter,bernoulliMean]
  | insert p P hp ih =>
    rw [sampleAvg_insert hp]
    calc
      _=sampleAvg P a (bernoulliCenter P a) := by
        apply sampleAvg_congr
        intro S hS
        rw [bernoulliCenter_insert_absent hp a,bernoulliCenter_insert_present hp hS a]
        ring
      _=0:=ih

theorem bernoulli_center_sq (P:Finset ℕ) (a:ℕ→ℝ) :
    sampleAvg P a (fun S=>(bernoulliCenter P a S)^2)=bernoulliVariance P a := by
  induction P using Finset.induction_on with
  | empty => simp [sampleAvg,sampleWeight,bernoulliCenter,bernoulliMean,bernoulliVariance]
  | insert p P hp ih =>
    rw [sampleAvg_insert hp]
    calc
      _=sampleAvg P a (fun S=>bernoulliCenter P a S^2+a p*(1-a p)) := by
        apply sampleAvg_congr
        intro S hS
        rw [bernoulliCenter_insert_absent hp a,bernoulliCenter_insert_present hp hS a]
        ring
      _=bernoulliVariance (insert p P) a := by
        rw [sampleAvg_add,ih,sampleAvg_const,bernoulliVariance_insert hp]
        ring

/-- Fourth central moment bound; the mixed odd-power contributions cancel
exactly at each new independent Bernoulli coordinate. -/
theorem bernoulli_center_fourth_le (P:Finset ℕ) (a:ℕ→ℝ)
    (ha:∀p∈P,0≤a p∧a p≤1) :
    sampleAvg P a (fun S=>(bernoulliCenter P a S)^4)≤
      bernoulliVariance P a+3*(bernoulliVariance P a)^2 := by
  classical
  induction P using Finset.induction_on with
  | empty => simp [sampleAvg,sampleWeight,bernoulliCenter,bernoulliMean,bernoulliVariance]
  | insert p P hp ih =>
    have hpA:=ha p (mem_insert_self p P)
    have hPA:∀v∈P,0≤a v∧a v≤1:=fun v hv=>ha v (mem_insert_of_mem hv)
    let v:=a p*(1-a p)
    have hv:0≤v:=mul_nonneg hpA.1 (sub_nonneg.mpr hpA.2)
    rw [sampleAvg_insert hp]
    have hEq :
      sampleAvg P a (fun S=>
        (1-a p)*(bernoulliCenter (insert p P) a S)^4+
          a p*(bernoulliCenter (insert p P) a (insert p S))^4)=
      sampleAvg P a (fun S=>
        ((bernoulliCenter P a S)^4+(6*v)*(bernoulliCenter P a S)^2)+
        ((4*v*(1-2*a p))*bernoulliCenter P a S+v*(1-3*v))) := by
      apply sampleAvg_congr
      intro S hS
      rw [bernoulliCenter_insert_absent hp a,bernoulliCenter_insert_present hp hS a]
      unfold v
      ring
    rw [hEq,sampleAvg_add,sampleAvg_add,sampleAvg_smul,bernoulli_center_sq,
      sampleAvg_add,sampleAvg_smul,bernoulli_center_mean,mul_zero,zero_add,sampleAvg_const,
      bernoulliVariance_insert hp]
    have hh:=ih hPA
    change sampleAvg P a (fun S=>bernoulliCenter P a S^4)+6*v*bernoulliVariance P a+
      v*(1-3*v) ≤ v+bernoulliVariance P a+3*(v+bernoulliVariance P a)^2
    nlinarith [sq_nonneg v]

theorem bernoulli_center_fourth_le_four (P:Finset ℕ)(a:ℕ→ℝ)
    (ha:∀p∈P,0≤a p∧a p≤1)(hV:1≤bernoulliVariance P a) :
    sampleAvg P a (fun S=>(bernoulliCenter P a S)^4)≤4*(bernoulliVariance P a)^2 := by
  have hh:=bernoulli_center_fourth_le P a ha
  nlinarith [mul_nonneg (sub_nonneg.mpr hV) (show 0≤bernoulliVariance P a by linarith)]

end ESS1967
