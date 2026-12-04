module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.GroupWithZero.Action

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
set_option linter.style.haveILetI false
set_option linter.unnecessarySimpa false

abbrev Input (n:ℕ) := Fin n → Bool
abbrev Word (n k:ℕ) := Fin n → Fin k

def pop {n:ℕ}(x:Input n):ℕ := ∑ i,if x i then 1 else 0
def even {n:ℕ}(x:Input n):Prop := pop x%2=0
instance {n:ℕ}(x:Input n):Decidable (even x) := by unfold even;infer_instance

def flip {n:ℕ}(i:Fin n)(x:Input n):Input n := Function.update x i (!x i)
def allFlip {n:ℕ}(x:Input n):Input n := fun i =>  !x i

lemma flip_involution {n:ℕ}(i:Fin n):Function.Involutive (flip i)  :=  by
  intro x
  funext j
  by_cases h:j=i
  · subst j;simp [flip]
  · simp [flip,Function.update_of_ne h]

def flipEquiv {n:ℕ}(i:Fin n):Input n≃Input n  := 
  ⟨flip i,flip i,flip_involution i,flip_involution i⟩

lemma pop_flip_sum {n:ℕ}(i:Fin n)(x:Input n):
    pop x+(if x i then 0 else 1)=pop (flip i x)+(if x i then 1 else 0)  :=  by
  unfold pop
  let S:Finset (Fin n) := Finset.univ.erase i
  have h (y:Input n):
      (∑ j:Fin n,if y j then (1:ℕ) else 0)=
        (∑ j∈S,if y j then (1:ℕ) else 0)+(if y i then 1 else 0)  := 
    (Finset.sum_erase_add _ _ (Finset.mem_univ i)).symm
  have hs:(∑ j∈S,if flip i x j then (1:ℕ) else 0)=
      ∑ j∈S,if x j then (1:ℕ) else 0 := by
    apply Finset.sum_congr rfl
    intro j hj
    have hji:j≠i := (Finset.mem_erase.mp hj).1
    simp [flip,Function.update_of_ne hji]
  rw [h x,h (flip i x),hs]
  cases hi:x i <;> simp [flip,hi] <;> omega

lemma even_flip {n:ℕ}(i:Fin n)(x:Input n):even (flip i x)↔ ¬even x  :=  by
  have h := pop_flip_sum i x
  unfold even
  cases hi:x i <;> simp [hi] at h <;> omega

lemma pop_allFlip {n:ℕ}(x:Input n):pop x+pop (allFlip x)=n := by
  unfold pop
  rw [←Finset.sum_add_distrib]
  have h:∀ i:Fin n,((if x i then 1 else 0):ℕ)+(if allFlip x i then 1 else 0)=1 := by
    intro i
    cases h:x i <;> simp [allFlip,h]
  simp_rw [h]
  simp

lemma even_same_site {n:ℕ}(hn:n%2=1)(x y:Input n)(hx:even x)(hy:even y):
    ∃ i,x i=y i  :=  by
  by_contra hn'
  push Not at hn'
  have he:y=allFlip x := by
    funext i
    have hi := hn' i
    cases h:x i <;> cases k:y i <;> simp_all [allFlip]
  subst y
  have h := pop_allFlip x
  unfold even at hx hy
  omega

def evenSet (n:ℕ):Finset (Input n) := Finset.univ.filter even
def oddSet (n:ℕ):Finset (Input n) := Finset.univ.filter (fun x => ¬even x)
def half (n:ℕ):ℕ := 2^(n-1)

lemma even_set_mem {n:ℕ}(x:Input n):x∈evenSet n↔even x := by simp [evenSet]
lemma odd_set_mem {n:ℕ}(x:Input n):x∈oddSet n↔¬even x := by simp [oddSet]

lemma parity_card_add (n:ℕ):(evenSet n).card+(oddSet n).card=2^n := by
  have hd:Disjoint (evenSet n) (oddSet n) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact (odd_set_mem x).mp hy ((even_set_mem x).mp hx)
  have hu:evenSet n∪oddSet n=Finset.univ := by ext x; simp [evenSet,oddSet,Classical.em]
  rw [←Finset.card_union_of_disjoint hd,hu]
  simp [Fintype.card_fun]

lemma parity_card_eq {n:ℕ}(hn:0 < n):(evenSet n).card=(oddSet n).card := by
  let i:Fin n := ⟨0,hn⟩
  have he: (∑ x:Input n,if even x then (1:ℕ) else 0)=
      ∑ x:Input n,if ¬even x then (1:ℕ) else 0 := by
    apply Fintype.sum_equiv (flipEquiv i) _ _
    intro x
    have h := even_flip i x
    change (if even x then (1:ℕ) else 0)=(if ¬even (flip i x) then 1 else 0)
    by_cases hx:even x
    · simp [hx,show ¬even (flip i x) from fun hh => (h.mp hh) hx]
    · simp [hx,h.mpr hx]
  simpa only [evenSet,oddSet,Finset.sum_filter,Finset.card_eq_sum_ones] using he

lemma parity_card {n:ℕ}(hn:0 < n):(evenSet n).card=half n∧(oddSet n).card=half n := by
  have h := parity_card_add n
  have he := parity_card_eq hn
  have hp:2^n=2*half n := by
    unfold half
    conv_lhs => rw [show n=(n-1)+1 by omega,pow_succ]
    omega
  omega

/-- The exact finite full-subset nonsignaling law. In a binary-input
scenario it suffices to assert that a joint (N-1)-party marginal is
unchanged upon flipping the omitted input. Summing out more parties
and flipping one at a time gives all smaller subset marginals. -/
structure Behavior (n k:ℕ) where
  prob:Input n → Word n k → ℝ
  nonneg:∀ x z,0 ≤ prob x z
  norm:∀ x,∑ z,prob x z=1
  ns:∀ (i:Fin n)(x:Input n)(z:Word n k),
    (∑ a:Fin k,prob x (Function.update z i a))=
      ∑ a:Fin k,prob (flip i x) (Function.update z i a)

def diag {n k:ℕ}(p:Word n k → ℝ):ℝ := ∑ a:Fin k,p (fun _ => a)
def score {n k:ℕ}(P:Behavior n k):ℝ := 
  ∑ x:Input n, (if even x then 1 else -1)*diag (P.prob x)
def avgPlus {n k:ℕ}(P:Behavior n k):Word n k → ℝ := 
  fun z => (∑ x∈evenSet n,P.prob x z)/(half n:ℝ)
def avgMinus {n k:ℕ}(P:Behavior n k):Word n k → ℝ := 
  fun z => (∑ x∈oddSet n,P.prob x z)/(half n:ℝ)
def delta {n k:ℕ}(P:Behavior n k):Word n k → ℝ := 
  fun z => avgPlus P z-avgMinus P z

def Vanish {n k:ℕ}(W:Word n k → ℝ):Prop := 
  ∀ i z,(∑ a:Fin k,W (Function.update z i a))=0

lemma avgPlus_nonneg {n k:ℕ}(P:Behavior n k)(z:Word n k):0 ≤ avgPlus P z := by
  unfold avgPlus
  exact div_nonneg (Finset.sum_nonneg (fun x _ => P.nonneg x z)) (Nat.cast_nonneg _)
lemma avgMinus_nonneg {n k:ℕ}(P:Behavior n k)(z:Word n k):0 ≤ avgMinus P z := by
  unfold avgMinus
  exact div_nonneg (Finset.sum_nonneg (fun x _ => P.nonneg x z)) (Nat.cast_nonneg _)

lemma avgPlus_norm {n k:ℕ}(hn:0 < n)(P:Behavior n k):∑ z,avgPlus P z=1 := by
  unfold avgPlus
  rw [←Finset.sum_div,Finset.sum_comm]
  simp_rw [P.norm]
  rw [Finset.sum_const, (parity_card hn).1, nsmul_eq_mul,mul_one]
  exact div_self (by exact_mod_cast (show half n≠0 by unfold half;positivity))

lemma avgMinus_norm {n k:ℕ}(hn:0 < n)(P:Behavior n k):∑ z,avgMinus P z=1 := by
  unfold avgMinus
  rw [←Finset.sum_div,Finset.sum_comm]
  simp_rw [P.norm]
  rw [Finset.sum_const, (parity_card hn).2, nsmul_eq_mul,mul_one]
  exact div_self (by exact_mod_cast (show half n≠0 by unfold half;positivity))

lemma delta_vanish {n k:ℕ}(P:Behavior n k):Vanish (delta P) := by
  intro i z
  unfold delta avgPlus avgMinus
  rw [Finset.sum_sub_distrib,←Finset.sum_div,←Finset.sum_div]
  rw [Finset.sum_comm (s:=Finset.univ) (t:=evenSet n),
    Finset.sum_comm (s:=Finset.univ) (t:=oddSet n)]
  suffices he:(∑ x∈evenSet n,∑ a:Fin k,P.prob x (Function.update z i a))=
      ∑ x∈oddSet n,∑ a:Fin k,P.prob x (Function.update z i a) by rw [he,sub_self]
  simp only [evenSet,oddSet,Finset.sum_filter]
  apply Fintype.sum_equiv (flipEquiv i) _ _
  intro x
  change (if even x then ∑ a:Fin k,P.prob x (Function.update z i a) else 0)=
    (if ¬even (flip i x) then ∑ a:Fin k,P.prob (flip i x) (Function.update z i a) else 0)
  by_cases hx:even x
  · simp only [ite_eq_left hx,ite_eq_left (show ¬even (flip i x) from fun he => (even_flip i x).mp he hx)]
    exact P.ns i x z
  · simp [hx,(even_flip i x).mpr hx]

lemma delta_l1 {n k:ℕ}(hn:0 < n)(P:Behavior n k):∑ z,|delta P z| ≤ 2 := by
  calc
    _  ≤  ∑ z, (avgPlus P z+avgMinus P z)  := by
      apply Finset.sum_le_sum
      intro z hz
      unfold delta
      rw [abs_le]
      constructor <;> linarith [avgPlus_nonneg P z,avgMinus_nonneg P z]
    _ = 2  := by rw [Finset.sum_add_distrib,avgPlus_norm hn,avgMinus_norm hn];norm_num

lemma score_delta {n k:ℕ}(P:Behavior n k):
    score P=(half n:ℝ)*diag (delta P)  :=  by
  unfold score diag delta avgPlus avgMinus
  have hM:(half n:ℝ)≠0 := by exact_mod_cast (show half n≠0 by unfold half;positivity)
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  have he:(∑ x:Input n,(if even x then (1:ℝ) else -1)*P.prob x (fun _ => a))=
      (∑ x∈evenSet n,P.prob x (fun _ => a))-(∑ x∈oddSet n,P.prob x (fun _ => a)) := by
    simp only [evenSet,oddSet,Finset.sum_filter,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    by_cases h:even x <;> simp [h]
  rw [he]
  field_simp

/-- Swapping the distinguished function coordinate with an additional
free label is an involutive bijection. It is used for finite sums
over partial output patterns, without quotienting any probability. -/
def swapCoord {I C:Type*}[DecidableEq I](i:I):((I → C)×C)≃((I → C)×C) where
  toFun p := (Function.update p.1 i p.2,p.1 i)
  invFun p := (Function.update p.1 i p.2,p.1 i)
  left_inv p := by
    apply Prod.ext
    · funext j
      by_cases h:j=i
      · subst j;simp
      · simp [Function.update_of_ne h]
    · simp
  right_inv p := by
    apply Prod.ext
    · funext j
      by_cases h:j=i
      · subst j;simp
      · simp [Function.update_of_ne h]
    · simp

lemma sum_update_swap {I C M:Type*}[Fintype I][Fintype C][DecidableEq I][AddCommMonoid M]
    (i:I)(f:(I → C) → M):
    (∑ z:I → C,∑ a:C,f (Function.update z i a))=Fintype.card C • ∑ z:I → C,f z := by
  calc
    _ = ∑ p:(I → C)×C,f ((swapCoord i p).1)  := by rw [Fintype.sum_prod_type];rfl
    _ = ∑ p:(I → C)×C,f p.1  := by apply Fintype.sum_equiv (swapCoord i) _ _;intro p;rfl
    _ = _  := by simp [Fintype.sum_prod_type,Finset.sum_const,Finset.smul_sum]

lemma insensitive_vanish {n k:ℕ}(hk:0 < k)(W:Word n k → ℝ)(hW:Vanish W)
    (i:Fin n)(p:Word n k → Prop)[DecidablePred p]
    (hp:∀ z a,p (Function.update z i a)↔p z):
    (∑ z,if p z then W z else 0)=0  :=  by
  let f:Word n k → ℝ := fun z => if p z then W z else 0
  have h := sum_update_swap i f
  have hz:∀ z:Word n k,(∑ a:Fin k,f (Function.update z i a))=0 := by
    intro z
    simp only [f,hp]
    by_cases he:p z
    · simp only [he,ite_true];exact hW i z
    · simp [he]
  simp_rw [hz] at h
  have he:(k:ℝ)*(∑ z,f z)=0 := by
    simpa [nsmul_eq_mul] using h.symm
  exact (mul_eq_zero.mp he).resolve_left (by exact_mod_cast hk.ne')

#print axioms delta_vanish
#print axioms score_delta
#print axioms insensitive_vanish
end UnanimousNS
