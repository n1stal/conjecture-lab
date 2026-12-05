module
public import ESWeakP2Base
public import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace ErdosSos1986.P2
open Finset
open scoped BigOperators Pointwise Classical

def slice {n : ℕ} (f : Bits (n+1)→ℚ) (b : ZMod 2) : Bits n→ℚ :=
  fun z=>f (Fin.cons b z)

def oscillation {n : ℕ} (f : Bits (n+1)→ℚ) : ℚ :=
  |mean (slice f 1)-mean (slice f 0)|/2

def favored {n : ℕ} (f : Bits (n+1)→ℚ) : ZMod 2 :=
  if mean (slice f 0)≤mean (slice f 1) then 1 else 0

def flipProb {n : ℕ} (C : ℚ) (f : Bits (n+1)→ℚ) (b : ZMod 2) : ℚ :=
  if b=favored f then 0 else C*oscillation f

def mixSlice {n : ℕ} (C : ℚ) (f : Bits (n+1)→ℚ) (b : ZMod 2) : Bits n→ℚ :=
  fun z => (1-flipProb C f b)*slice f b z + flipProb C f b*slice f (b+1) z

theorem oscillation_bounds {n : ℕ} {f : Bits (n+1)→ℚ}
    (hf:∀x,0≤f x ∧ f x≤1) : 0≤oscillation f ∧ oscillation f≤1/2 := by
  have h0 : 0≤mean (slice f 0) ∧ mean (slice f 0)≤1 :=
    ⟨mean_nonneg (fun _=>(hf _).1),mean_le_one (fun _=>(hf _).2)⟩
  have h1 : 0≤mean (slice f 1) ∧ mean (slice f 1)≤1 :=
    ⟨mean_nonneg (fun _=>(hf _).1),mean_le_one (fun _=>(hf _).2)⟩
  unfold oscillation
  constructor
  · positivity
  · rw [div_le_div_iff_of_pos_right (by norm_num : (0:ℚ)<2)]
    exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem flipProb_bounds {n : ℕ} {C:ℚ} {f:Bits (n+1)→ℚ}
    (hC:0≤C ∧ C≤1) (hf:∀x,0≤f x ∧ f x≤1) (b:ZMod 2) :
    0≤flipProb C f b ∧ flipProb C f b≤1 := by
  obtain ⟨hO,hO'⟩:=oscillation_bounds hf
  unfold flipProb
  split
  · norm_num
  · constructor
    · exact mul_nonneg hC.1 hO
    · nlinarith [mul_nonneg (sub_nonneg.mpr hC.2) hO]

theorem mixSlice_bounds {n:ℕ} {C:ℚ} {f:Bits (n+1)→ℚ}
    (hC:0≤C ∧ C≤1) (hf:∀x,0≤f x∧f x≤1) (b:ZMod 2) :
    ∀z,0≤mixSlice C f b z ∧ mixSlice C f b z≤1 := by
  intro z
  obtain ⟨hq,hq'⟩:=flipProb_bounds hC hf b
  have hq0:0≤1-flipProb C f b:=sub_nonneg.mpr hq'
  have h0:=hf (Fin.cons b z)
  have h1:=hf (Fin.cons (b+1) z)
  change 0≤(1-flipProb C f b)*f (Fin.cons b z)+flipProb C f b*f (Fin.cons (b+1) z) ∧
    (1-flipProb C f b)*f (Fin.cons b z)+flipProb C f b*f (Fin.cons (b+1) z)≤1
  constructor
  · exact add_nonneg (mul_nonneg hq0 h0.1) (mul_nonneg hq h1.1)
  · nlinarith [mul_le_mul_of_nonneg_left h0.2 hq0,mul_le_mul_of_nonneg_left h1.2 hq]

theorem mean_mixSlice {n:ℕ} (C:ℚ) (f:Bits (n+1)→ℚ) (b:ZMod 2) :
    mean (mixSlice C f b) =
      (1-flipProb C f b)*mean (slice f b) + flipProb C f b*mean (slice f (b+1)) := by
  unfold mixSlice
  rw [mean_add,mean_mul,mean_mul]

/-- Exact two equiprobable branches of the adaptive exposure. -/
theorem branch_means {n:ℕ} (C:ℚ) (f:Bits (n+1)→ℚ) :
    ((mean (mixSlice C f 0)=mean f+oscillation f ∧
      mean (mixSlice C f 1)=mean f-oscillation f+2*C*oscillation f^2 ∧
      flipProb C f 0=0 ∧ flipProb C f 1=C*oscillation f) ∨
     (mean (mixSlice C f 1)=mean f+oscillation f ∧
      mean (mixSlice C f 0)=mean f-oscillation f+2*C*oscillation f^2 ∧
      flipProb C f 1=0 ∧ flipProb C f 0=C*oscillation f)) := by
  have hm:mean f=(mean (slice f 0)+mean (slice f 1))/2:=mean_split f
  by_cases h:mean (slice f 0)≤mean (slice f 1)
  · right
    have hO:oscillation f=(mean (slice f 1)-mean (slice f 0))/2:=by
      simp [oscillation,abs_of_nonneg (sub_nonneg.mpr h)]
    have hq0:flipProb C f 0=C*oscillation f:=by simp [flipProb,favored,h,show (0:ZMod 2)≠1 by decide]
    have hq1:flipProb C f 1=0:=by simp [flipProb,favored,h]
    refine ⟨?_,?_,hq1,hq0⟩
    · rw [mean_mixSlice,hq1,hm,hO]
      simp; ring
    · rw [mean_mixSlice,hq0,zero_add,hm,hO]
      ring
  · left
    have hO:oscillation f=(mean (slice f 0)-mean (slice f 1))/2:=by
      unfold oscillation
      rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge h))]
      ring
    have hq0:flipProb C f 0=0:=by simp [flipProb,favored,h]
    have hq1:flipProb C f 1=C*oscillation f:=by simp [flipProb,favored,h,show (1:ZMod 2)≠0 by decide]
    refine ⟨?_,?_,hq0,hq1⟩
    · rw [mean_mixSlice,hq0,hm,hO]
      simp; ring
    · rw [mean_mixSlice,hq1,bit_add_one_one,hm,hO]
      ring

theorem branch_mean_sum {n:ℕ} (C:ℚ) (f:Bits (n+1)→ℚ) :
    (mean (mixSlice C f 0)+mean (mixSlice C f 1))/2 =
      mean f+C*oscillation f^2 := by
  rcases branch_means C f with h|h
  · rw [h.1,h.2.1]; ring
  · rw [h.1,h.2.1]; ring

theorem branch_budget_sum {n:ℕ} (C:ℚ) (f:Bits (n+1)→ℚ) :
    (flipProb C f 0^2+flipProb C f 1^2)/2=C^2*oscillation f^2/2 := by
  rcases branch_means C f with h|h
  · rw [h.2.2.1,h.2.2.2]; ring
  · rw [h.2.2.1,h.2.2.2]; ring

theorem branch_shift_sq {n:ℕ} {C:ℚ} {f:Bits (n+1)→ℚ}
    (hC:0≤C∧C≤1) (hf:∀x,0≤f x∧f x≤1) (b:ZMod 2) :
    (mean (mixSlice C f b)-mean f-C*oscillation f^2)^2≤oscillation f^2 := by
  obtain ⟨hO,hO'⟩:=oscillation_bounds hf
  have hlow:0≤oscillation f-C*oscillation f^2 := by
    have h1:0≤1-C*oscillation f:=by
      nlinarith [mul_nonneg (sub_nonneg.mpr hC.2) hO]
    nlinarith [mul_nonneg hO h1]
  have hhigh:oscillation f-C*oscillation f^2≤oscillation f:=by
    nlinarith [mul_nonneg hC.1 (sq_nonneg (oscillation f))]
  have hsq:(oscillation f-C*oscillation f^2)^2≤oscillation f^2:=
    (sq_le_sq₀ hlow hO).mpr hhigh
  rcases bit_cases b with rfl|rfl
  · rcases branch_means C f with h|h
    · rw [h.1]
      calc
        _ = (oscillation f-C*oscillation f^2)^2 := by ring
        _ ≤ _ := hsq
    · rw [h.2.1]
      calc
        _ = (oscillation f-C*oscillation f^2)^2 := by ring
        _ ≤ _ := hsq
  · rcases branch_means C f with h|h
    · rw [h.2.1]
      calc
        _ = (oscillation f-C*oscillation f^2)^2 := by ring
        _ ≤ _ := hsq
    · rw [h.1]
      calc
        _ = (oscillation f-C*oscillation f^2)^2 := by ring
        _ ≤ _ := hsq

theorem cons_add {n:ℕ} (a b:ZMod 2) (x y:Bits n) :
    (Fin.cons a x : Bits (n+1)) + Fin.cons b y = Fin.cons (a+b) (x+y) := by
  funext i
  cases i using Fin.cases <;> simp

theorem noiseEval_cons {n:ℕ} (q:ℚ) (p:Fin n→ℚ) (f:Bits (n+1)→ℚ)
    (b:ZMod 2) (z:Bits n) :
    noiseEval (Fin.cons q p) f (Fin.cons b z) =
      noiseEval p (fun y=>(1-q)*slice f b y+q*slice f (b+1) y) z := by
  unfold noiseEval
  rw [sum_split]
  simp only [noiseMass_cons, ite_true, show (1:ZMod 2)≠0 by decide, ite_false,
    cons_add, add_zero, slice]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro y _
  ring

structure NoisePlan (n:ℕ) where
  p : Fin n→ℚ
  drift : ℚ

def makePlan (C:ℚ) : (n:ℕ) → (Bits n→ℚ) → Bits n → NoisePlan n
  | 0, _, _ => ⟨fun i=>Fin.elim0 i,0⟩
  | n+1, f, x =>
      let b:=x 0
      let sub:=makePlan C n (mixSlice C f b) (Fin.tail x)
      ⟨Fin.cons (flipProb C f b) sub.p,C*oscillation f^2+sub.drift⟩

def result {n:ℕ} (C:ℚ) (f:Bits n→ℚ) (x:Bits n) : ℚ :=
  noiseEval (makePlan C n f x).p f x

def drift {n:ℕ} (C:ℚ) (f:Bits n→ℚ) (x:Bits n) : ℚ :=
  (makePlan C n f x).drift

def budget {n:ℕ} (C:ℚ) (f:Bits n→ℚ) (x:Bits n) : ℚ :=
  ∑i, ((makePlan C n f x).p i)^2

theorem result_cons {n:ℕ} (C:ℚ) (f:Bits (n+1)→ℚ) (b:ZMod 2) (z:Bits n) :
    result C f (Fin.cons b z)=result C (mixSlice C f b) z := by
  simp only [result,makePlan,Fin.cons_zero,Fin.tail_cons,noiseEval_cons]
  rfl

theorem drift_cons {n:ℕ} (C:ℚ) (f:Bits (n+1)→ℚ) (b:ZMod 2) (z:Bits n) :
    drift C f (Fin.cons b z)=C*oscillation f^2+drift C (mixSlice C f b) z := by
  simp [drift,makePlan]

theorem budget_cons {n:ℕ} (C:ℚ) (f:Bits (n+1)→ℚ) (b:ZMod 2) (z:Bits n) :
    budget C f (Fin.cons b z)=flipProb C f b^2+budget C (mixSlice C f b) z := by
  simp [budget,makePlan,Fin.sum_univ_succ]

theorem mean_sq_shift {n:ℕ} (f:Bits n→ℚ) (c:ℚ) :
    mean (fun x=>(f x+c)^2)=mean (fun x=>(f x)^2)+2*c*mean f+c^2 := by
  have h:(fun x:Bits n=>(f x+c)^2)=(fun x=>((f x)^2+2*c*f x)+c^2):=by
    funext x
    ring
  rw [h,mean_add,mean_add,mean_mul,mean_const]

end ErdosSos1986.P2
