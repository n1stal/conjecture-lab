module
public import BE1974OrdinaryMertensPools
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section
namespace ESS1967
open Finset BenkoskiErdos1974
open scoped Classical BigOperators
set_option maxHeartbeats 400000

def essDelta (q : ℕ) : ℕ := q^2
def essX (m q : ℕ) : ℕ := (m*q)^2
def essSteps (m : ℕ) : ℕ := 2^20*m^2
def essTime (m q j : ℕ) : ℕ := essX m q + j*essDelta q
def essTarget (m q j : ℕ) : ℕ := if j=0 then essX m q else essDelta q
def essPrefix (T : ℕ) (Y : ℕ→ℕ) (j : ℕ) : Finset ℕ := primeWindow T (Y j)
def essBand (T : ℕ) (Y : ℕ→ℕ) (j : ℕ) : Finset ℕ :=
  primeWindow (if j=0 then T else Y (j-1)) (Y j)

/-- Harmonic prime cutoffs are literal increasing natural numbers. -/
structure CutoffData (T m q : ℕ) where
  Y : ℕ→ℕ
  strict : StrictMono Y
  above : ∀j,T<Y j
  mass : ∀j, (essTime m q j:ℝ) ≤ harmMass (essPrefix T Y j) ∧
    harmMass (essPrefix T Y j) ≤ (essTime m q j:ℝ)+1/(T:ℝ)

lemma essTarget_succ (m q j:ℕ) : essTarget m q (j+1)=essDelta q := by
  simp [essTarget]

lemma essTime_succ (m q j:ℕ) : essTime m q (j+1)=essTime m q j+essDelta q := by
  simp [essTime,Nat.add_mul]
  omega

lemma essX_eq (m q:ℕ) : essX m q=m^2*essDelta q := by
  simp [essX,essDelta,mul_pow]

lemma essTime_end (m q:ℕ) : essTime m q (essSteps m)=essX m q+2^20*essX m q := by
  rw [essTime,essSteps,essX_eq]
  simp [Nat.mul_assoc]

lemma essPrefix_mem {T j p:ℕ} {Y:ℕ→ℕ} (h:p∈essPrefix T Y j) :
    T<p ∧ p≤Y j ∧ p.Prime := by
  rcases primeWindow_members h with ⟨h1,h2,h3⟩
  exact ⟨h1,h2,h3⟩

lemma essPrefix_mem_iff {T j p:ℕ} {Y:ℕ→ℕ} :
    p∈essPrefix T Y j ↔ T<p ∧ p≤Y j ∧ p.Prime := by
  unfold essPrefix primeWindow
  simp only [Finset.mem_filter,Finset.mem_Icc]
  constructor
  · rintro ⟨⟨h1,h2⟩,h3⟩
    exact ⟨by omega,h2,h3⟩
  · rintro ⟨h1,h2,h3⟩
    exact ⟨⟨by omega,h2⟩,h3⟩

lemma essPrefix_mono {T:ℕ} {Y:ℕ→ℕ} (hY:Monotone Y) {i j:ℕ} (hij:i≤j) :
    essPrefix T Y i ⊆ essPrefix T Y j := by
  intro p hp
  rcases essPrefix_mem_iff.mp hp with ⟨h1,h2,h3⟩
  exact essPrefix_mem_iff.mpr ⟨h1,h2.trans (hY hij),h3⟩

lemma essBand_zero (T:ℕ) (Y:ℕ→ℕ) : essBand T Y 0=essPrefix T Y 0 := by
  simp [essBand,essPrefix]

lemma essBand_succ (T:ℕ) (Y:ℕ→ℕ) (j:ℕ) :
    essBand T Y (j+1)=primeWindow (Y j) (Y (j+1)) := by
  simp [essBand]

lemma essBand_succ_disjoint {T:ℕ} {Y:ℕ→ℕ} (j:ℕ) :
    Disjoint (essPrefix T Y j) (essBand T Y (j+1)) := by
  rw [essBand_succ]
  apply Finset.disjoint_left.mpr
  intro p hp hq
  exact (not_lt_of_ge (essPrefix_mem hp).2.1) (primeWindow_members hq).1

lemma essPrefix_succ_union {T:ℕ} {Y:ℕ→ℕ} (hT:∀j,T<Y j)
    (hY:Monotone Y) (j:ℕ) :
    essPrefix T Y j ∪ essBand T Y (j+1)=essPrefix T Y (j+1) := by
  rw [essBand_succ]
  ext p
  simp only [Finset.mem_union,essPrefix_mem_iff,primeWindow,Finset.mem_filter,Finset.mem_Icc]
  constructor
  · rintro (h|h)
    · exact ⟨h.1,h.2.1.trans (hY (Nat.le_succ j)),h.2.2⟩
    · exact ⟨by have ht:=hT j;omega,h.1.2,h.2⟩
  · rintro ⟨h1,h2,h3⟩
    by_cases h:p≤Y j
    · exact Or.inl ⟨h1,h,h3⟩
    · exact Or.inr ⟨⟨by omega,h2⟩,h3⟩

lemma essBand_mem {T:ℕ} {Y:ℕ→ℕ} (hT:∀j,T<Y j) {j p:ℕ}
    (hp:p∈essBand T Y j) : T<p ∧ p≤Y j ∧ p.Prime := by
  cases j with
  | zero =>
    rw [essBand_zero] at hp
    exact essPrefix_mem hp
  | succ j =>
    rw [essBand_succ] at hp
    rcases primeWindow_members hp with ⟨h1,h2,h3⟩
    exact ⟨(hT j).trans h1,h2,h3⟩

/-- Count selected primes in a fixed prefix or band. -/
def essCount (P S : Finset ℕ) : ℕ := (S∩P).card
def essCumulative (T:ℕ) (Y:ℕ→ℕ) (j:ℕ) (S:Finset ℕ) : ℕ :=
  essCount (essPrefix T Y j) S
def essBandCount (T:ℕ) (Y:ℕ→ℕ) (j:ℕ) (S:Finset ℕ) : ℕ :=
  essCount (essBand T Y j) S

lemma essCumulative_zero (T:ℕ) (Y:ℕ→ℕ) (S:Finset ℕ) :
    essCumulative T Y 0 S=essBandCount T Y 0 S := by
  simp [essCumulative,essBandCount,essBand_zero]

lemma essCumulative_succ {T:ℕ} {Y:ℕ→ℕ} (hT:∀j,T<Y j) (hY:Monotone Y)
    (j:ℕ) (S:Finset ℕ) :
    essCumulative T Y (j+1) S=essCumulative T Y j S+essBandCount T Y (j+1) S := by
  unfold essCumulative essBandCount essCount
  rw [←essPrefix_succ_union hT hY j,Finset.inter_union_distrib_left]
  exact Finset.card_union_of_disjoint
    ((essBand_succ_disjoint j).mono Finset.inter_subset_right Finset.inter_subset_right)

/-- All earlier quotas are unmet and all selected band counts are capped. -/
def essPast (T m q:ℕ) (Y:ℕ→ℕ) (j:ℕ) (S:Finset ℕ) : Prop :=
  (∀i<j, essCumulative T Y i S < essTime m q i) ∧
  (∀i<j, essBandCount T Y i S ≤ 2*essTarget m q i)

def essCross (T m q:ℕ) (Y:ℕ→ℕ) (j:ℕ) (S:Finset ℕ) : Prop :=
  essPast T m q Y j S ∧ essTime m q j ≤ essCumulative T Y j S ∧
    essBandCount T Y j S ≤ 2*essTarget m q j

def essHit (T m q:ℕ) (Y:ℕ→ℕ) (j:ℕ) (S:Finset ℕ) : Prop :=
  essPast T m q Y j S ∧ essTime m q j = essCumulative T Y j S ∧
    essBandCount T Y j S ≤ 2*essTarget m q j

def essProductGood (Y:ℕ→ℕ) (j:ℕ) (S:Finset ℕ) : Prop :=
  chosenPrimeProduct S ≤ (Y j)^20

noncomputable def essFamily (T m q:ℕ) (Y:ℕ→ℕ) (j:ℕ) : Finset ℕ :=
  ((essPrefix T Y j).powerset.filter
      (fun S=>essHit T m q Y j S ∧ essProductGood Y j S)).image chosenPrimeProduct

def essCutoff (Y:ℕ→ℕ) (j:ℕ) : ℕ := (Y j)^21
noncomputable def essL (Y:ℕ→ℕ) (j:ℕ) : ℝ := Real.log (Real.log (essCutoff Y j:ℝ))

/-- Literal primitive squarefree sets, matching the original arithmetic object. -/
def PrimitiveSquarefree (A : Set ℕ) : Prop :=
  (∀a∈A, 1<a ∧ Squarefree a) ∧
  (∀a∈A,∀b∈A,a∣b → a=b)

noncomputable def reciprocalBelow (A:Set ℕ) (x:ℕ) : ℝ :=
  ∑a∈((Finset.range x).filter fun a=>a∈A), (a:ℝ)⁻¹

noncomputable def normalizedBelow (A:Set ℕ) (x:ℕ) : ℝ :=
  Real.sqrt (Real.log (Real.log (x:ℝ))) / Real.log (x:ℝ) * reciprocalBelow A x

end ESS1967
