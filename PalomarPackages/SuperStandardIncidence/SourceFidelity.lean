module
public import GameArithmetic
public import Reflection
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.SetTheory.Cardinal.Finite
@[expose] public section
namespace SuperStandardIncidence
open Finset

def support {n : ℕ} (a : Word n) : Finset (Fin n) :=
  univ.filter fun i => a i=true

def wordOf {n : ℕ} (S : Finset (Fin n)) : Word n :=
  fun i => decide (i∈S)

theorem support_wordOf {n} (S : Finset (Fin n)) : support (wordOf S)=S := by
  ext i
  simp [support,wordOf]

theorem wordOf_support {n} (a : Word n) : wordOf (support a)=a := by
  funext i
  cases ha:a i <;> simp [support,wordOf,ha]

def wordFinsetEquiv (n : ℕ) : Word n ≃ Finset (Fin n) where
  toFun := support
  invFun := wordOf
  left_inv := wordOf_support
  right_inv := support_wordOf

theorem weight_support {n} (a : Word n) : weight a=(support a).card := by
  simp [weight,prefixCount,support,Fin.is_lt]

theorem prefix_support {n} (a : Word n) (i : Fin n) :
    prefixCount a (i.val+1)=((support a).filter (fun j => j ≤ i)).card := by
  unfold prefixCount
  congr 1
  ext j
  simp only [support,mem_filter,mem_univ,true_and]
  change (j.val < i.val+1 ∧ a j=true) ↔ (a j=true ∧ j.val ≤ i.val)
  constructor
  · rintro ⟨h,hb⟩
    exact ⟨hb,by omega⟩
  · rintro ⟨hb,h⟩
    exact ⟨by omega,hb⟩

theorem prefix_succ_at {n} (a : Word n) (t : ℕ) (ht : t<n) :
    prefixCount a (t+1)=prefixCount a t+bit (a ⟨t,ht⟩) := by
  by_cases h:a ⟨t,ht⟩=true
  · have he : (univ.filter fun i : Fin n => i.val<t+1 ∧ a i=true) =
      insert ⟨t,ht⟩ (univ.filter fun i : Fin n => i.val<t ∧ a i=true) := by
      ext i
      simp only [mem_filter,mem_insert,mem_univ,true_and]
      constructor
      · intro hi
        by_cases hit:i.val=t
        · exact Or.inl (Fin.ext hit)
        · exact Or.inr ⟨by omega,hi.2⟩
      · rintro (rfl|hi)
        · exact ⟨by simp,h⟩
        · exact ⟨by omega,hi.2⟩
    unfold prefixCount
    rw [he,card_insert_of_notMem (by simp),h,bit_true]
  · have he : (univ.filter fun i : Fin n => i.val<t+1 ∧ a i=true) =
      (univ.filter fun i : Fin n => i.val<t ∧ a i=true) := by
      ext i
      simp only [mem_filter,mem_univ,true_and]
      constructor
      · intro hi
        by_cases hit:i.val=t
        · exact False.elim (h ((Fin.ext hit : i = ⟨t,ht⟩) ▸ hi.2))
        · exact ⟨by omega,hi.2⟩
      · intro hi
        exact ⟨by omega,hi.2⟩
    have hf : a ⟨t,ht⟩=false := Bool.eq_false_of_not_eq_true h
    unfold prefixCount
    rw [he,hf,bit_false,Nat.add_zero]

/-- Literal sorted-position standard condition, with 0-based elements
renumbered by adding one. The prefix cardinality is the sorted position. -/
def SourceStandard {n} (B : Finset (Fin n)) : Prop :=
  ∀ i : Fin n, i ∈ B → 2 * (B.filter (fun j => j ≤ i)).card ≤ i.val + 1

def SourceSuperStandard {n} (B : Finset (Fin n)) : Prop :=
  SourceStandard B ∧
  ∀ i : Fin n, i ∈ B → i.val + 1 + 2 * B.card < n + 2 * (B.filter (fun j => j ≤ i)).card

theorem standard_iff_source {n} (a : Word n) :
    Standard a ↔ SourceStandard (support a) := by
  constructor
  · intro h i hi
    rw [←prefix_support]
    exact h (i.val+1) (by omega)
  · intro h t ht
    induction t with
    | zero => simp
    | succ t ih =>
      have htn:t<n:=by omega
      by_cases ha:a ⟨t,htn⟩=true
      · have hi : (⟨t,htn⟩:Fin n)∈support a := by simp [support,ha]
        have he:=h ⟨t,htn⟩ hi
        rw [←prefix_support] at he
        exact he
      · have hf : a ⟨t,htn⟩=false := Bool.eq_false_of_not_eq_true ha
        rw [prefix_succ_at a t htn,hf,bit_false,Nat.add_zero]
        have he:=ih (by omega)
        omega

theorem suffix_iff_source {n} (a : Word n) :
    (∀t≤n,2*(weight a-prefixCount a t)≤n-t) ↔
    ∀ i : Fin n, i ∈ support a → i.val + 1 + 2 * (support a).card < n + 2 * ((support a).filter (fun j => j ≤ i)).card := by
  constructor
  · intro h i hi
    have ha:a i=true := by simpa [support] using hi
    rw [←weight_support,←prefix_support]
    have hh:=h i.val i.is_lt.le
    have he:=prefix_succ_at a i.val i.is_lt
    have hx : a ⟨i.val,i.is_lt⟩=true:=ha
    rw [hx,bit_true] at he
    have hw := prefix_weight a (by omega : i.val+1≤n)
    omega
  · intro h t ht
    have aux : ∀j≤n,2*(weight a-prefixCount a (n-j))≤j := by
      intro j hj
      induction j with
      | zero => simp [weight]
      | succ j ih =>
        let t:=n-(j+1)
        have ht : t<n:=by dsimp [t]; omega
        have he : t+1=n-j:=by dsimp [t]; omega
        by_cases ha:a ⟨t,ht⟩=true
        · have hi:(⟨t,ht⟩:Fin n)∈support a:=by simp [support,ha]
          have hz := h ⟨t,ht⟩ hi
          rw [←weight_support,←prefix_support] at hz
          change t+1+2*weight a<n+2*prefixCount a (t+1) at hz
          rw [prefix_succ_at a t ht,ha,bit_true] at hz
          have hw := prefix_weight a ht.le
          dsimp [t] at hz hw ⊢
          omega
        · have hf : a ⟨t,ht⟩=false := Bool.eq_false_of_not_eq_true ha
          have hz := prefix_succ_at a t ht
          rw [hf,bit_false,Nat.add_zero,he] at hz
          have hh:=ih (by omega)
          change 2*(weight a-prefixCount a t)≤j+1
          omega
    have he:n-(n-t)=t:=by omega
    have hh:=aux (n-t) (by omega)
    simpa only [he] using hh

theorem superstandard_iff_source {n} (a : Word n) :
    SuperStandard a ↔ SourceSuperStandard (support a) := by
  exact and_congr (standard_iff_source a) (suffix_iff_source a)

theorem evalEntry_eq_subset {n} (a b : Word n) :
    evalEntry a b = if support a ⊆ support b then 1 else 0 := by
  have he:(∀i,a i=true→b i=true)↔support a⊆support b:=by simp [support,Finset.subset_iff]
  simp [evalEntry,he]

theorem ballot_word_iff {n} (a : Word n) :
    Standard a ↔ SuperStandardReflection.Ballot univ (support a) := by
  unfold SuperStandardReflection.Ballot
  have hcard (i : Fin n) : (univ.filter (fun j => j ≤ i)).card = i.val+1 := by
    have he : univ.filter (fun j => j ≤ i) = Iic i := by ext j; simp
    rw [he,Fin.card_Iic]
  constructor
  · intro h i _
    have hh:=h (i.val+1) (by omega)
    rw [prefix_support] at hh
    rwa [hcard]
  · intro h
    apply (standard_iff_source a).mpr
    intro i _
    have hh:=h i (mem_univ _)
    rwa [hcard] at hh

def mu (n k : ℕ) : ℕ := if k=0 then 1 else n.choose k - n.choose (k-1)

noncomputable def stdEquivBallot {n k : ℕ} :
    {a : Word n // StdFamily n k a} ≃ ↥((univ.powersetCard k).filter
      (SuperStandardReflection.Ballot (univ : Finset (Fin n)))) where
  toFun a := ⟨support a.val, mem_filter.mpr
    ⟨mem_powersetCard.mpr ⟨subset_univ _, (weight_support a.val).symm.trans a.property.1⟩,
      (ballot_word_iff a.val).mp a.property.2⟩⟩
  invFun B := ⟨wordOf B.val, by
    obtain ⟨hb,hball⟩:=mem_filter.mp B.property
    refine ⟨?_,?_⟩
    · rw [weight_support,support_wordOf]
      exact (mem_powersetCard.mp hb).2
    · apply (ballot_word_iff _).mpr
      rwa [support_wordOf]⟩
  left_inv a := Subtype.ext (wordOf_support a.val)
  right_inv B := Subtype.ext (support_wordOf B.val)

theorem standard_card_mu {n k : ℕ} (hk : 2*k≤n) :
    Nat.card {a : Word n // StdFamily n k a} = mu n k := by
  classical
  rw [Nat.card_congr (stdEquivBallot (n:=n) (k:=k)),Nat.card_eq_fintype_card,Fintype.card_coe]
  by_cases h:k=0
  · subst k
    have hb : SuperStandardReflection.Ballot (univ : Finset (Fin n)) ∅ := by intro t _; simp
    rw [powersetCard_zero,filter_singleton,ite_eq_left hb,card_singleton]
    simp [mu]
  · have hc:=SuperStandardReflection.ballot_card (univ : Finset (Fin n)) k
        (by omega) (by simpa using hk)
    simpa [mu,h] using hc

#print axioms superstandard_iff_source
#print axioms standard_card_mu
end SuperStandardIncidence
