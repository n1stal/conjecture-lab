module
public import BaxterDissociation
public import BaxterHomogeneous
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

@[expose] public section
noncomputable section
namespace BaxterNLFT
open scoped BigOperators
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false

abbrev IntWord (m:ℕ) := Fin m→ℤ
def wordOrder {m:ℕ}(c:IntWord m):ℕ := ∑ i,(c i).natAbs
def wordFreq {m:ℕ}(a:Fin m→ℕ)(c:IntWord m):ℤ := ∑ i,c i*(a i:ℤ)
def WordRep {m:ℕ}(a:Fin m→ℕ)(r:ℕ)(j:ℤ):Prop :=
  ∃ c:IntWord m,wordOrder c≤r ∧ wordFreq a c=j

@[simp] lemma wordOrder_zero (m:ℕ):wordOrder (0:IntWord m)=0:=by simp [wordOrder]
@[simp] lemma wordFreq_zero {m:ℕ}(a:Fin m→ℕ):wordFreq a 0=0:=by simp [wordFreq]

lemma wordOrder_add {m:ℕ}(c d:IntWord m):wordOrder (c+d)≤wordOrder c+wordOrder d := by
  unfold wordOrder
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  exact Int.natAbs_add_le (c i) (d i)

@[simp] lemma wordOrder_neg {m:ℕ}(c:IntWord m):wordOrder (-c)=wordOrder c := by
  unfold wordOrder
  simp [Pi.neg_apply]

lemma wordOrder_sub {m:ℕ}(c d:IntWord m):wordOrder (c-d)≤wordOrder c+wordOrder d := by
  rw [sub_eq_add_neg]
  simpa using wordOrder_add c (-d)

@[simp] lemma wordFreq_add {m:ℕ}(a:Fin m→ℕ)(c d:IntWord m):
    wordFreq a (c+d)=wordFreq a c+wordFreq a d := by
  simp [wordFreq,Pi.add_apply,add_mul,Finset.sum_add_distrib]
@[simp] lemma wordFreq_neg {m:ℕ}(a:Fin m→ℕ)(c:IntWord m):
    wordFreq a (-c)= -wordFreq a c := by
  simp [wordFreq,Pi.neg_apply,neg_mul,Finset.sum_neg_distrib]
@[simp] lemma wordFreq_sub {m:ℕ}(a:Fin m→ℕ)(c d:IntWord m):
    wordFreq a (c-d)=wordFreq a c-wordFreq a d := by simp [sub_eq_add_neg]

def letter {m:ℕ}(i:Fin m):IntWord m := fun j=>if j=i then 1 else 0

@[simp] lemma wordOrder_letter {m:ℕ}(i:Fin m):wordOrder (letter i)=1 := by
  unfold wordOrder letter
  rw [Finset.sum_eq_single i]
  · simp
  · intro j hj h; simp [h]
  · simp

@[simp] lemma wordFreq_letter {m:ℕ}(a:Fin m→ℕ)(i:Fin m):
    wordFreq a (letter i)=(a i:ℤ) := by
  unfold wordFreq letter
  rw [Finset.sum_eq_single i]
  · simp
  · intro j hj h;simp [h]
  · simp

lemma wordRep_zero {m:ℕ}(a:Fin m→ℕ)(r:ℕ):WordRep a r 0 :=
  ⟨0,by simp,by simp⟩
lemma wordRep_letter {m:ℕ}(a:Fin m→ℕ)(i:Fin m):WordRep a 1 (a i:ℤ) :=
  ⟨letter i,by simp,by simp⟩
lemma wordRep_weaken {m:ℕ}{a:Fin m→ℕ}{r s:ℕ}{j:ℤ}
    (h:WordRep a r j)(hrs:r≤s):WordRep a s j := by
  obtain ⟨c,hc,he⟩:=h
  exact ⟨c,hc.trans hrs,he⟩
lemma wordRep_add {m:ℕ}{a:Fin m→ℕ}{r s:ℕ}{i j:ℤ}
    (hi:WordRep a r i)(hj:WordRep a s j):WordRep a (r+s) (i+j) := by
  obtain ⟨c,hc,he⟩:=hi
  obtain ⟨d,hd,hf⟩:=hj
  exact ⟨c+d,(wordOrder_add _ _).trans (Nat.add_le_add hc hd),by simp [he,hf]⟩
lemma wordRep_neg {m:ℕ}{a:Fin m→ℕ}{r:ℕ}{j:ℤ}
    (h:WordRep a r j):WordRep a r (-j) := by
  obtain ⟨c,hc,he⟩:=h
  exact ⟨-c,by simpa using hc,by simp [he]⟩

/-- Distinct words of combined order at most the dissociation order
cannot represent a common integer frequency. -/
lemma word_unique {m R:ℕ}{a:Fin m→ℕ}(hD:Dissociated R a)
    (c d:IntWord m)(hOrder:wordOrder c+wordOrder d≤R)
    (hFreq:wordFreq a c=wordFreq a d):c=d := by
  have hsub:wordOrder (c-d)≤R:=(wordOrder_sub c d).trans hOrder
  have hz:wordFreq a (c-d)=0:=by rw [wordFreq_sub,hFreq,sub_self]
  have h:=hD (c-d) hsub hz
  funext i
  exact sub_eq_zero.mp (h i)

/-- Exact sign character of a represented integer frequency. -/
def wordChar {m:ℕ}(ε:Fin m→ℝ)(c:IntWord m):ℂ :=
  ∏ i,(ε i:ℂ)^(c i)

lemma sign_complex_nonzero {m:ℕ}{ε:Fin m→ℝ}(hε:∀i,ε i=1∨ε i= -1)(i:Fin m):
    (ε i:ℂ)≠0 := by
  rcases hε i with h|h <;> simp [h]
lemma sign_complex_norm {m:ℕ}{ε:Fin m→ℝ}(hε:∀i,ε i=1∨ε i= -1)(i:Fin m):
    ‖(ε i:ℂ)‖=1 := by
  rcases hε i with h|h <;> simp [h]

@[simp] lemma wordChar_zero {m:ℕ}(ε:Fin m→ℝ):wordChar ε 0=1:=by simp [wordChar]
@[simp] lemma wordChar_letter {m:ℕ}(ε:Fin m→ℝ)(i:Fin m):
    wordChar ε (letter i)=(ε i:ℂ) := by
  unfold wordChar letter
  rw [Finset.prod_eq_single i]
  · simp
  · intro j hj h;simp [h]
  · simp

lemma wordChar_add {m:ℕ}{ε:Fin m→ℝ}(hε:∀i,ε i=1∨ε i= -1)
    (c d:IntWord m):wordChar ε (c+d)=wordChar ε c*wordChar ε d := by
  unfold wordChar
  rw [←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  exact zpow_add₀ (sign_complex_nonzero hε i) (c i) (d i)

lemma wordChar_norm {m:ℕ}{ε:Fin m→ℝ}(hε:∀i,ε i=1∨ε i= -1)(c:IntWord m):
    ‖wordChar ε c‖=1 := by
  unfold wordChar
  rw [norm_prod]
  simp_rw [norm_zpow,sign_complex_norm hε,one_zpow]
  simp

lemma wordChar_nonzero {m:ℕ}{ε:Fin m→ℝ}(hε:∀i,ε i=1∨ε i= -1)(c:IntWord m):
    wordChar ε c≠0:=norm_one_ne_zero (wordChar_norm hε c)

lemma wordChar_neg {m:ℕ}{ε:Fin m→ℝ}(hε:∀i,ε i=1∨ε i= -1)(c:IntWord m):
    wordChar ε (-c)=star (wordChar ε c) := by
  have h:=wordChar_add hε c (-c)
  rw [add_neg_cancel,wordChar_zero] at h
  have hi:wordChar ε (-c)=(wordChar ε c)⁻¹:=by
    have he:=mul_inv_cancel₀ (wordChar_nonzero hε c)
    exact mul_left_cancel₀ (wordChar_nonzero hε c) (h.symm.trans he.symm)
  exact hi.trans (Complex.inv_eq_conj (wordChar_norm hε c))

#print axioms word_unique
#print axioms wordChar_add
#print axioms wordChar_neg
end BaxterNLFT
end
