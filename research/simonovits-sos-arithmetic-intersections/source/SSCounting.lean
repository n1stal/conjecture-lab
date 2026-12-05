module
public import SSException
public import SSArithmeticDivisors
public import Mathlib.Combinatorics.Enumerative.DoubleCounting

@[expose] public section
namespace SimonovitsSos
open Finset Erdos272Prior
open scoped Classical

def Restricted (F : Finset (Finset ℕ)) (a b t : ℕ) (S : Finset ℕ) : Prop :=
  let K := core (pencil F a b) a b S
  ¬ IsProg K ∨ t ≤ (S\K).card

theorem costly_pencil : ∃ C : ℕ, ∀ {n a b t : ℕ} {F : Finset (Finset ℕ)},
    Admissible n F → a ∈ Icc 1 n → b ∈ Icc 1 n → a≠b → 0<t →
    ((pencil F a b).filter (Restricted F a b t)).card
      ≤ C*(n.sqrt+1) + n/t := by
  obtain ⟨C,hC⟩:=divisor_sq_le_sqrt
  refine ⟨8*C,?_⟩
  intro n a b t F hF ha hb hab ht
  classical
  let G:=pencil F a b
  have hGF : G⊆F := filter_subset _ _
  have hs:=admissible_subfamily hF.1 hGF
  have hg : anchorDistance a b≤n := by
    obtain ⟨_,ha'⟩:=mem_Icc.mp ha
    obtain ⟨_,hb'⟩:=mem_Icc.mp hb
    unfold anchorDistance
    omega
  have hbad:=crooked_core_count hs hab (fun S hS=>(mem_filter.mp hS).2)
  have hexc: (G.filter (fun S=> ¬IsProg (core G a b S))).card ≤ (8*C)*(n.sqrt+1) := by
    calc
      _ ≤ 8*(anchorDistance a b).divisors.card^2 := hbad
      _ ≤ 8*(C*(n.sqrt+1)) := Nat.mul_le_mul_left 8 (hC (anchorDistance_pos hab) hg)
      _ = _ := Nat.mul_assoc .. |>.symm
  let W:=G.filter (fun S=>t≤(S\core G a b S).card)
  have hsum : W.card*t ≤ n := calc
    _ ≤ ∑ S ∈ W,(S\core G a b S).card := by
      calc
        _ = ∑ _S ∈ W,t := by simp
        _ ≤ _ := sum_le_sum (fun S hS=>(mem_filter.mp hS).2)
    _ ≤ ∑ S ∈ G,(S\core G a b S).card :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _=>Nat.zero_le _)
    _ ≤ n := tips_sum hs
  have hw : W.card ≤ n/t := (Nat.le_div_iff_mul_le ht).2 hsum
  have hcover : G.filter (Restricted F a b t) ⊆
      G.filter (fun S=> ¬IsProg (core G a b S)) ∪ W := by
    intro S hS
    obtain ⟨hSG,hR⟩:=mem_filter.mp hS
    rcases hR with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨hSG,h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hSG,h⟩)
  exact (card_le_card hcover).trans ((card_union_le _ _).trans (Nat.add_le_add hexc hw))

/-- The arithmetic grid or private-tip alternative under a genuine near violation. -/
theorem long_of_cheap {F : Finset (Finset ℕ)} {S : Finset ℕ} {a b t : ℕ}
    (hh : ¬Restricted F a b t S) (ht : 20*t≤S.card) :
    IsProg (core (pencil F a b) a b S) ∧
      19*S.card < 20*(core (pencil F a b) a b S).card := by
  classical
  let K:=core (pencil F a b) a b S
  have h : ¬(¬ IsProg K ∨ t ≤ (S\K).card) := hh
  have hK : IsProg K := by tauto
  have hsmall : (S\K).card<t := by omega
  have he:=card_sdiff_add_card_eq_card (core_sub (G:=pencil F a b) (a:=a) (b:=b) (S:=S))
  change (S\K).card+K.card=S.card at he
  exact ⟨hK,by change 19*S.card < 20*K.card; omega⟩

theorem exists_longest_of_prog {S K : Finset ℕ} (hK : IsProg K) (hKS : K⊆S) :
    ∃ P, Longest S P := by
  classical
  let A:=S.powerset.filter IsProg
  have hk : K∈A := mem_filter.mpr ⟨mem_powerset.mpr hKS,hK⟩
  obtain ⟨P,hP,hmax⟩:=exists_max_image A Finset.card ⟨K,hk⟩
  exact ⟨P,mem_powerset.mp (mem_filter.mp hP).1,(mem_filter.mp hP).2,
    fun Q hQS hAQ=>hmax Q (mem_filter.mpr ⟨mem_powerset.mpr hQS,hAQ⟩)⟩

/-- Uniform two-sided counting in any specified pool of anchor pairs. -/
theorem count_anchor_slots {n t k C : ℕ} {F X : Finset (Finset ℕ)} {U : Finset ℕ}
    (hX : X⊆F) (hU : U ⊆ Icc 1 n)
    (hcost : ∀ a∈Icc 1 n, ∀ b∈Icc 1 n,a≠b →
      ((pencil F a b).filter (Restricted F a b t)).card ≤ C)
    (hdeg : ∀ S∈X, k ≤ ((U∩S).offDiag).card)
    (hres : ∀ S∈X,∀ a∈U∩S,∀ b∈U∩S,a≠b → Restricted F a b t S) :
    X.card*k≤U.card*U.card*C := by
  classical
  let rel (S : Finset ℕ) (e : ℕ×ℕ) : Prop :=
    e.1∈S ∧ e.2∈S ∧ e.1≠e.2 ∧ Restricted F e.1 e.2 t S
  have hleft : ∀ S∈X, k ≤ ((U.product U).bipartiteAbove rel S).card := by
    intro S hS
    apply (hdeg S hS).trans
    apply card_le_card
    intro e he
    obtain ⟨ha,hb,hab⟩:=mem_offDiag.mp he
    obtain ⟨haU,haS⟩:=mem_inter.mp ha
    obtain ⟨hbU,hbS⟩:=mem_inter.mp hb
    exact (mem_bipartiteAbove rel).mpr ⟨mem_product.mpr ⟨haU,hbU⟩,haS,hbS,hab,hres S hS _ ha _ hb hab⟩
  have hright : ∀ e∈U.product U,(X.bipartiteBelow rel e).card ≤ C := by
    intro e he
    obtain ⟨he1,he2⟩:=mem_product.mp he
    by_cases hab : e.1=e.2
    · have h0 : X.bipartiteBelow rel e=∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro S hS
        exact ((mem_bipartiteBelow rel).mp hS).2.2.2.1 hab
      simp [h0]
    · refine (card_le_card ?_).trans (hcost _ (hU he1) _ (hU he2) hab)
      intro S hS
      obtain ⟨hSX,ha,hb,_,hres⟩:=(mem_bipartiteBelow rel).mp hS
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hX hSX,ha,hb⟩,hres⟩
  simpa [card_product] using card_mul_le_card_mul rel hleft hright

end SimonovitsSos
