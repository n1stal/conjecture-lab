module
public import ESWeakP7Geometry
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

@[expose] public section
noncomputable section
namespace ErdosSos1986.P7
open Finset
open scoped Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000

/-- A finite set of nonnegative bounded weights has a subcollection
crossing a threshold with overshoot at most one item. -/
lemma choose_weight_block {α:Type*} [DecidableEq α] (S:Finset α) (p:α→ℚ)
    (a b:ℚ) (ha:0<a) (hp:∀ x∈S,0≤p x∧p x≤b)
    (hS:a≤∑x∈S,p x) :
    ∃ T⊆S,a≤∑x∈T,p x ∧ ∑x∈T,p x≤a+b := by
  classical
  induction S using Finset.induction_on with
  | empty => simp at hS; linarith
  | insert x S hx ih =>
    have hrest:∀ y∈S,0≤p y∧p y≤b:=fun y hy=>hp y (mem_insert_of_mem hy)
    by_cases h: a≤∑y∈S,p y
    · obtain ⟨T,hT,hlo,hhi⟩:=ih hrest h
      exact ⟨T,hT.trans (subset_insert _ _),hlo,hhi⟩
    · refine ⟨insert x S,Subset.rfl,hS,?_⟩
      rw [sum_insert hx]
      have hh:=(hp x (mem_insert_self _ _)).2
      linarith

lemma prod_one_sub_ge {α:Type*} [DecidableEq α] (S:Finset α) (p:α→ℚ)
    (hp:∀ x∈S,0≤p x∧p x≤1) :
    1-(∑x∈S,p x)≤∏x∈S,(1-p x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert x S hx ih =>
    have hrest:∀ y∈S,0≤p y∧p y≤1:=fun y hy=>hp y (mem_insert_of_mem hy)
    have hq:=hp x (mem_insert_self _ _)
    have hs:0≤∑y∈S,p y:=sum_nonneg fun y hy=>(hrest y hy).1
    rw [sum_insert hx,prod_insert hx]
    calc
      _≤(1-p x)*(1-(∑y∈S,p y)):=by nlinarith [mul_nonneg hq.1 hs]
      _≤_:=mul_le_mul_of_nonneg_left (ih hrest) (sub_nonneg.mpr hq.2)

lemma prod_one_sub_mul_sum_le {α:Type*} [DecidableEq α] (S:Finset α) (p:α→ℚ)
    (hp:∀ x∈S,0≤p x∧p x≤1) :
    (∏x∈S,(1-p x))*(1+(∑x∈S,p x))≤1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert x S hx ih =>
    have hrest:∀ y∈S,0≤p y∧p y≤1:=fun y hy=>hp y (mem_insert_of_mem hy)
    have hq:=hp x (mem_insert_self _ _)
    have hs:0≤∑y∈S,p y:=sum_nonneg fun y hy=>(hrest y hy).1
    have hpr:0≤∏y∈S,(1-p y):=prod_nonneg fun y hy=>sub_nonneg.mpr (hrest y hy).2
    have hsmall:(1-p x)*(1+(p x+∑y∈S,p y))≤1+∑y∈S,p y:=by
      nlinarith [sq_nonneg (p x),mul_nonneg hq.1 hs]
    rw [sum_insert hx,prod_insert hx]
    calc
      _=(∏y∈S,(1-p y))*((1-p x)*(1+(p x+∑y∈S,p y))):=by ring
      _≤(∏y∈S,(1-p y))*(1+∑y∈S,p y):=mul_le_mul_of_nonneg_left hsmall hpr
      _≤1:=ih hrest

/-- Entirely rational replacement for exp(−sum p). Two total units of
Bernoulli mass pay one factor 1/2, with no analytic exponentials. -/
lemma prod_none_bound {α:Type*} [DecidableEq α] (K:ℕ) (S:Finset α) (p:α→ℚ)
    (hp:∀ x∈S,0≤p x∧p x≤1) (hs:(2:ℚ)*K≤∑x∈S,p x) :
    ∏x∈S,(1-p x)≤(1/2:ℚ)^K := by
  classical
  induction K generalizing S with
  | zero =>
    rw [pow_zero]
    exact prod_le_one₀ (fun x hx=>sub_nonneg.mpr (hp x hx).2)
      (fun x hx=>by linarith [(hp x hx).1])
  | succ K ih =>
    obtain ⟨T,hT,hlo,hhi⟩:=choose_weight_block S p 1 1 (by norm_num) hp (by
      push_cast at hs
      linarith)
    have hhp:∀x∈T,0≤p x∧p x≤1:=fun x hx=>hp x (hT hx)
    have h₁:=prod_one_sub_mul_sum_le T p hhp
    have hTnon:0≤∏x∈T,(1-p x):=prod_nonneg fun x hx=>sub_nonneg.mpr (hhp x hx).2
    have hTbound:∏x∈T,(1-p x)≤(1/2:ℚ):=by
      have hh:=mul_le_mul_of_nonneg_left (show (2:ℚ)≤1+∑x∈T,p x by linarith) hTnon
      linarith [hh.trans h₁]
    have hdiff: (2:ℚ)*K≤∑x∈S\T,p x := by
      have he:=sum_sdiff hT (f:=p)
      push_cast at hs
      linarith
    have hx:=ih (S\T) (fun x hx=>hp x (mem_sdiff.mp hx).1) hdiff
    have hnon:0≤∏x∈S\T,(1-p x):=prod_nonneg fun x hx=>sub_nonneg.mpr (hp x (mem_sdiff.mp hx).1).2
    rw [←prod_sdiff hT,pow_succ]
    exact mul_le_mul hx hTbound hTnon (by positivity)

/-- If total p≤1/2 the product of (1+p) is at most 2. -/
lemma prod_mgf_small {α:Type*} [DecidableEq α] (S:Finset α) (p:α→ℚ)
    (hp:∀ x∈S,0≤p x∧p x≤1) (hs:∑x∈S,p x≤1/2) :
    ∏x∈S,(1+p x)≤2 := by
  classical
  have h1:=prod_one_sub_ge S p hp
  have hhalf:(1/2:ℚ)≤∏x∈S,(1-p x):=by linarith
  have h2: (∏x∈S,(1+p x))*(∏x∈S,(1-p x))≤1 := by
    rw [←prod_mul_distrib]
    apply prod_le_one₀
    · intro x hx
      exact mul_nonneg (by linarith [(hp x hx).1]) (sub_nonneg.mpr (hp x hx).2)
    · intro x hx
      nlinarith [sq_nonneg (p x)]
  have hnon:0≤∏x∈S,(1+p x):=prod_nonneg fun x hx=>by linarith [(hp x hx).1]
  linarith [ (mul_le_mul_of_nonneg_left hhalf hnon).trans h2 ]

/-- Dyadic upper bound for a finite Bernoulli generating function.
Greedy blocks of mass between a quarter and a half pay one factor 2. -/
lemma prod_mgf_bound {α:Type*} [DecidableEq α] (K:ℕ) (S:Finset α) (p:α→ℚ)
    (hp:∀x∈S,0≤p x∧p x≤1/4) (hs:(4:ℚ)*(∑x∈S,p x)≤K) :
    ∏x∈S,(1+p x)≤(2:ℚ)^(K+1) := by
  classical
  induction K generalizing S with
  | zero =>
    norm_num at hs
    have h:=prod_mgf_small S p (fun x hx=>⟨(hp x hx).1,by linarith [(hp x hx).2]⟩) (by linarith)
    norm_num
    exact h
  | succ K ih =>
    by_cases hsmall:∑x∈S,p x≤1/2
    · have hh:=prod_mgf_small S p (fun x hx=>⟨(hp x hx).1,by linarith [(hp x hx).2]⟩) hsmall
      exact hh.trans (by
        calc
          (2:ℚ)=2^1:=by norm_num
          _≤_:=pow_le_pow_right₀ (by norm_num) (by omega))
    · obtain ⟨T,hT,hlo,hhi⟩:=choose_weight_block S p (1/4) (1/4) (by norm_num) hp (by linarith)
      have htb:=prod_mgf_small T p (fun x hx=>⟨(hp x (hT hx)).1,by linarith [(hp x (hT hx)).2]⟩) (by linarith)
      have hd:(4:ℚ)*(∑x∈S\T,p x)≤K := by
        have he:=sum_sdiff hT (f:=p)
        push_cast at hs
        linarith
      have hr:=ih (S\T) (fun x hx=>hp x (mem_sdiff.mp hx).1) hd
      rw [←prod_sdiff hT,show K+1+1=(K+1)+1 by rfl,pow_succ]
      exact mul_le_mul hr htb (prod_nonneg fun x hx=>by linarith [(hp x (hT hx)).1]) (by positivity)

end ErdosSos1986.P7
