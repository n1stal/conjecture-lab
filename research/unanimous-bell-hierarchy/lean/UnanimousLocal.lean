module
public import UnanimousAttainment
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

@[expose] public section
noncomputable section
namespace UnanimousNS
open scoped BigOperators
set_option maxRecDepth 4096
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false

def paritySign {n:ℕ}(x:Input n):ℝ := if even x then 1 else -1
def bitSign (x:Bool):ℝ := if x then -1 else 1

lemma neg_one_pow_parity (n:ℕ):(-1:ℝ)^n=if n%2=0 then 1 else -1 := by
  have h:n=2*(n/2)+n%2 := by omega
  conv_lhs => rw [h,pow_add,pow_mul]
  norm_num
  have hr:n%2 < 2 := Nat.mod_lt _ (by decide)
  have h01:n%2=0∨n%2=1 := by omega
  rcases h01 with h0|h1
  · simp [h0]
  · simp [h1]

lemma parity_product {n:ℕ}(x:Input n):
    paritySign x=∏ i:Fin n,bitSign (x i) := by
  have h(S:Finset (Fin n)):
      (∏ i∈S,bitSign (x i))=(-1:ℝ)^(∑ i∈S,if x i then (1:ℕ) else 0) := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S hi ih => 
      rw [Finset.prod_insert hi,Finset.sum_insert hi,ih,pow_add]
      cases h:x i <;> simp [bitSign,h]
  rw [h,neg_one_pow_parity]
  rfl

/-- Exact multilinear factorization over all binary input tuples. -/
lemma signed_input_product {n:ℕ}(f:Fin n → Bool → ℝ):
    ∑ x:Input n,paritySign x*(∏ i:Fin n,f i (x i))=
      ∏ i:Fin n,(f i false-f i true) := by
  calc
    _ = ∑ x:Input n,∏ i:Fin n,bitSign (x i)*f i (x i) := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [parity_product,Finset.prod_mul_distrib]
    _ = ∏ i:Fin n,∑ b:Bool,bitSign b*f i b := (Fintype.prod_sum (fun i b => bitSign b*f i b)).symm
    _ = _  := by
      apply Finset.prod_congr rfl
      intro i hi
      simp [Fintype.sum_bool,bitSign]
      ring

def detProb {n k:ℕ}(f:Fin n → Bool → Fin k)(x:Input n)(z:Word n k):ℝ := 
  if z=(fun i => f i (x i)) then 1 else 0

lemma det_marginal {n k:ℕ}(f:Fin n → Bool → Fin k)(x:Input n)(z:Word n k)(i:Fin n):
    (∑ a:Fin k,detProb f x (Function.update z i a))=
      if ∀ j,j≠i → z j=f j (x j) then 1 else 0 := by
  classical
  by_cases h:∀ j,j≠i → z j=f j (x j)
  · rw [ite_eq_left h,Finset.sum_eq_single (f i (x i))]
    · unfold detProb
      have he:Function.update z i (f i (x i))=(fun j => f j (x j)) := by
        funext j
        by_cases hj:j=i
        · subst j;simp
        · simp [Function.update_of_ne hj,h j hj]
      simp [he]
    · intro a ha hne
      unfold detProb
      have he:Function.update z i a≠(fun j => f j (x j)) := by
        intro h'
        exact hne (by simpa using congrFun h' i)
      simp [he]
    · simp
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro a ha
    unfold detProb
    have he:Function.update z i a≠(fun j => f j (x j)) := by
      intro hh
      apply h
      intro j hj
      simpa [Function.update_of_ne hj] using congrFun hh j
    simp [he]

def detBehavior {n k:ℕ}(f:Fin n → Bool → Fin k):Behavior n k where
  prob := detProb f
  nonneg x z := by unfold detProb;split_ifs <;> norm_num
  norm x := by
    unfold detProb
    rw [Finset.sum_eq_single (fun i => f i (x i))]
    · simp
    · intro z hz hne;simp [hne]
    · simp
  ns i x z := by
    rw [det_marginal,det_marginal]
    have he:(∀ j,j≠i → z j=f j (x j))↔(∀ j,j≠i → z j=f j ((flip i x) j)) := by
      constructor <;> intro h j hj
      · simpa [flip,Function.update_of_ne hj] using h j hj
      · simpa [flip,Function.update_of_ne hj] using h j hj
    by_cases h:∀ j,j≠i → z j=f j (x j)
    · rw [ite_eq_left h,ite_eq_left (he.mp h)]
    · rw [ite_eq_right h,ite_eq_right (fun h' => h (he.mpr h'))]

def detFactor {n k:ℕ}(f:Fin n → Bool → Fin k)(i:Fin n)(a:Fin k):ℝ := 
  (if f i false=a then 1 else 0)-(if f i true=a then 1 else 0)

def detTerm {n k:ℕ}(f:Fin n → Bool → Fin k)(a:Fin k):ℝ := 
  ∏ i:Fin n,detFactor f i a

lemma det_score_formula {n k:ℕ}(f:Fin n → Bool → Fin k):
    score (detBehavior f)=∑ a:Fin k,detTerm f a := by
  have hp(x:Input n)(a:Fin k):detProb f x (constant a)=
      ∏ i:Fin n,if f i (x i)=a then (1:ℝ) else 0 := by
    unfold detProb
    by_cases he:∀ i,f i (x i)=a
    · have hh:constant a=(fun i => f i (x i)) := by funext i;simp [constant,he]
      simp [hh,he]
    · push Not at he
      obtain ⟨i,hi⟩ := he
      have hh:constant a≠(fun i => f i (x i)) := by intro h;exact hi (congrFun h i).symm
      rw [ite_eq_right hh]
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  unfold score diag detTerm
  change (∑ x:Input n,paritySign x*(∑ a:Fin k,detProb f x (constant a)))=_
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  simp_rw [hp]
  exact signed_input_product (fun i b => if f i b=a then (1:ℝ) else 0)

lemma detFactor_abs_le {n k:ℕ}(f:Fin n → Bool → Fin k)(i:Fin n)(a:Fin k):
    |detFactor f i a| ≤ 1 := by unfold detFactor;split_ifs <;> norm_num
lemma detTerm_abs_le {n k:ℕ}(f:Fin n → Bool → Fin k)(a:Fin k):
    |detTerm f a| ≤ 1 := by
  unfold detTerm
  rw [Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun i hi => abs_nonneg _) (fun i hi => detFactor_abs_le f i a)

lemma detTerm_zero_site {n k:ℕ}(f:Fin n → Bool → Fin k)(a:Fin k)(i:Fin n)
    (h:detFactor f i a=0):detTerm f a=0 := 
  Finset.prod_eq_zero (Finset.mem_univ i) h

lemma det_pair_neg {n k:ℕ}(f:Fin n → Bool → Fin k)(a b:Fin k)(hab:a≠b)
    (ha:detTerm f a≠0)(hb:detTerm f b≠0):
    detTerm f b=(-1:ℝ)^n*detTerm f a := by
  have h(i:Fin n):detFactor f i b= -detFactor f i a := by
    have h1:detFactor f i a≠0 := fun h => ha (detTerm_zero_site f a i h)
    have h2:detFactor f i b≠0 := fun h => hb (detTerm_zero_site f b i h)
    unfold detFactor at *
    by_cases ha0:f i false=a <;> by_cases ha1:f i true=a <;>
    by_cases hb0:f i false=b <;> by_cases hb1:f i true=b <;>
    simp_all
  unfold detTerm
  have h'(i:Fin n):detFactor f i b=(-1:ℝ)*detFactor f i a := by rw [h];ring
  simp_rw [h',Finset.prod_mul_distrib]
  simp

theorem local_odd_upper {m k:ℕ}(f:Fin (2*m+1) → Bool → Fin k):
    score (detBehavior f) ≤ 1 := by
  rw [det_score_formula]
  let i:Fin (2*m+1) := ⟨0,by omega⟩
  let a := f i false
  let b := f i true
  by_cases hab:a=b
  · have h(c:Fin k):detTerm f c=0 := by
      apply detTerm_zero_site f c i
      unfold detFactor
      change (if a=c then (1:ℝ) else 0)-(if b=c then 1 else 0)=0
      rw [hab,sub_self]
    simp [h]
  · have hzero(c:Fin k)(hca:c≠a)(hcb:c≠b):detTerm f c=0 := by
      apply detTerm_zero_site f c i
      unfold detFactor
      change (if a=c then (1:ℝ) else 0)-(if b=c then 1 else 0)=0
      simp [Ne.symm hca,Ne.symm hcb]
    have hsum:(∑ c:Fin k,detTerm f c)=detTerm f a+detTerm f b := by
      have he:((∑ c∈({a,b}:Finset (Fin k)),detTerm f c):ℝ)=∑ c:Fin k,detTerm f c := by
        apply Finset.sum_subset (Finset.subset_univ _)
        intro c hc hn
        exact hzero c (by intro h;subst c;simp at hn) (by intro h;subst c;simp at hn)
      rw [←he,Finset.sum_pair hab]
    rw [hsum]
    by_cases h1:detTerm f a=0
    · rw [h1,zero_add]
      exact (le_abs_self _).trans (detTerm_abs_le f b)
    · by_cases h2:detTerm f b=0
      · rw [h2,add_zero]
        exact (le_abs_self _).trans (detTerm_abs_le f a)
      · rw [det_pair_neg f a b hab h1 h2,neg_one_pow_parity]
        simp [show (2*m+1)%2≠0 by omega]

theorem even_local_attains {n k:ℕ}(hn:0 < n)(he:n%2=0)(hk:2 ≤ k):
    ∃ f:Fin n → Bool → Fin k,score (detBehavior f)=2 := by
  let a:Fin k := ⟨0,by omega⟩
  let b:Fin k := ⟨1,by omega⟩
  let f:Fin n → Bool → Fin k := fun _ x => if x then b else a
  have hab:a≠b := by intro h;have hh := congrArg Fin.val h;change (0:ℕ)=1 at hh;omega
  refine ⟨f,?_⟩
  rw [det_score_formula]
  have ha:detTerm f a=1 := by
    unfold detTerm detFactor f
    simp [hab,Ne.symm hab]
  have hb:detTerm f b=1 := by
    unfold detTerm detFactor f
    simp [hab,Ne.symm hab,neg_one_pow_parity,he]
  have hz(c:Fin k)(hca:c≠a)(hcb:c≠b):detTerm f c=0 := by
    apply detTerm_zero_site f c ⟨0,hn⟩
    simp [detFactor,f,Ne.symm hca,Ne.symm hcb]
  have hs:∑ c∈({a,b}:Finset (Fin k)),detTerm f c=∑ c:Fin k,detTerm f c := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro c hc hnot
    exact hz c (by intro he;subst c;simp at hnot) (by intro he;subst c;simp at hnot)
  rw [←hs,Finset.sum_pair hab,ha,hb]
  norm_num

theorem odd_local_attains {m k:ℕ}(hm:0 < m)(hk:3 ≤ k):
    ∃ f:Fin (2*m+1) → Bool → Fin k,score (detBehavior f)=1 := by
  let a:Fin k := ⟨0,by omega⟩
  let b:Fin k := ⟨1,by omega⟩
  let c:Fin k := ⟨2,by omega⟩
  let i0:Fin (2*m+1) := ⟨0,by omega⟩
  let i1:Fin (2*m+1) := ⟨1,by omega⟩
  let f:Fin (2*m+1) → Bool → Fin k := fun i x => if x then (if i=i0 then c else b) else a
  have hab:a≠b := by intro h;have hh := congrArg Fin.val h;change (0:ℕ)=1 at hh;omega
  have hac:a≠c := by intro h;have hh := congrArg Fin.val h;change (0:ℕ)=2 at hh;omega
  have hbc:b≠c := by intro h;have hh := congrArg Fin.val h;change (1:ℕ)=2 at hh;omega
  have hi:i1≠i0 := by intro h;have hh := congrArg Fin.val h;change (1:ℕ)=0 at hh;omega
  refine ⟨f,?_⟩
  rw [det_score_formula,Finset.sum_eq_single a]
  · unfold detTerm
    apply Finset.prod_eq_one
    intro i hi'
    by_cases h:i=i0 <;> simp [detFactor,f,h,Ne.symm hab,Ne.symm hac]
  · intro d hd hda
    by_cases h:d=c
    · subst d
      apply detTerm_zero_site f c i1
      simp [detFactor,f,hi,hac,hbc]
    · apply detTerm_zero_site f d i0
      simp [detFactor,f,Ne.symm hda,Ne.symm h]
  · simp

theorem even_ns_exact {n k:ℕ}(hn:0 < n)(he:n%2=0)(hk:2 ≤ k):
    (∃ P:Behavior n k,score P=2)∧∀ P:Behavior n k,score P ≤ 2 := by
  obtain ⟨f,hf⟩ := even_local_attains hn he hk
  exact ⟨⟨detBehavior f,hf⟩,fun P => universal_ns_upper_two hn (by omega) P⟩

#print axioms local_odd_upper
#print axioms odd_local_attains
#print axioms even_ns_exact
end UnanimousNS
