import DenseFCTwoThirds
import DenseFCCorollary

/-! Source-only sharpness for the universal **uniform average weight**
density threshold. These genuine UC examples are not counterexamples to
the existence version of Frankl: they refute only a universal smaller
density threshold for the uniform projected average. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace UCSizeStability.DenseFC
open Finset FalgasRavry Hered
open EcclesDimensionFree (weight)
open EcclesDimensionFree.Elem (W W_pow W_top)
open scoped BigOperators
noncomputable section

def ceilThird (n:ℕ) : ℕ := (2^n+2)/3

theorem power_remainder (n:ℕ) : 2^n%3=1 ∨ 2^n%3=2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ,Nat.mul_mod]
    rcases ih with h|h
    · right
      simp [h]
    · left
      simp [h]

theorem third_bracket (n:ℕ) : 2^n<3*ceilThird n ∧ 3*ceilThird n≤2^n+2 := by
  have hh:=power_remainder n
  unfold ceilThird
  omega

theorem third_step (n:ℕ) : ceilThird (n+2)=2^n+ceilThird n := by
  unfold ceilThird
  rw [pow_add,show (2:ℕ)^2=4 by decide]
  omega

theorem third_le_half (n:ℕ)(hn:2≤n) : ceilThird n≤2^(n-1) := by
  have hP:2≤2^(n-1):=by
    change 2^1≤2^(n-1)
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hM:2^n=2*2^(n-1):=by
    calc
      2^n=2^(n-1+1):=congrArg (fun i:ℕ=>2^i) (by omega)
      _=_:=by rw [pow_succ,Nat.mul_comm]
  unfold ceilThird
  rw [hM]
  omega

theorem third_weight_excess (n:ℕ)(hn:2≤n) :
    n*ceilThird n<2*W (ceilThird n)+2*ceilThird n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hsmall:n<4
    · have h:n=2∨n=3:=by omega
      rcases h with rfl|rfl <;> decide
    let k:=n-2
    let P:=2^k
    let b:=ceilThird k
    have hk:2≤k:=by dsimp [k];omega
    have hn':n=k+2:=by dsimp [k];omega
    have hb:b≤P:=by
      dsimp [b,P]
      exact (third_le_half k hk).trans (Nat.pow_le_pow_right (by decide) (by omega))
    have hw:=W_top k b hb
    have hp:2*W P=k*P:=W_pow k
    have hs:ceilThird n=P+b:=by rw [hn',third_step]
    have hine:=ih k (by dsimp [k];omega) hk
    change k*b<2*W b+2*b at hine
    have hl:2*W (ceilThird n)+2*ceilThird n=(k+2)*P+2*W b+4*b:=by
      rw [hs]
      change W (P+b)=W P+W b+b at hw
      rw [hw]
      calc
        _=2*W P+2*W b+2*P+4*b:=by ring
        _=_:=by rw [hp];ring
    have hr:n*ceilThird n=(k+2)*P+k*b+2*b:=by rw [hs,hn'];ring
    omega

variable {α:Type*}[DecidableEq α][Fintype α]

/-- For each dimension at least three there is a genuine UC family with
density less than 2/3 by at most 2/(3*2^n), whose uniform average is
strictly below half the whole (actual used) ground. -/
theorem dense_uniform_sharp_witness (J:Finset α)(hJ:3≤J.card) :
    ∃F:Family α, UnionClosed F ∧ support F J ∧
      (∀i∈J,∃A∈F,i∈A) ∧
      3*F.card<2*2^J.card ∧ 2*2^J.card≤3*F.card+2 ∧
      2*weight F<J.card*F.card := by
  classical
  obtain ⟨x,hx⟩:=Finset.card_pos.mp (by omega : 0<J.card)
  let n:=J.card
  let M:=2^n
  let t:=ceilThird n
  let l:=(J.erase x).toList
  let F:=canonical J x l t
  have hl:l.toFinset=J.erase x:=Finset.toList_toFinset _
  have hn:l.Nodup:=Finset.nodup_toList _
  have ht:t≤2^(J.erase x).card:=by
    rw [Finset.card_erase_of_mem hx]
    exact third_le_half n (by omega)
  have hf:=canonical_unionClosed J x l t hl
  have hs:=canonical_support J x l t
  obtain ⟨hc,hw⟩:=canonical_card_weight J x l t hx hn hl ht
  change F.card+t=M at hc
  have hh:=third_bracket n
  change M<3*t ∧ 3*t≤M+2 at hh
  have ht_lt:t<2^(J.erase x).card:=by
    rw [Finset.card_erase_of_mem hx]
    have he:2≤n-1:=by omega
    have hP:4≤2^(n-1):=by
      change 2^2≤2^(n-1)
      exact Nat.pow_le_pow_right (by decide) he
    have hM:M=2*2^(n-1):=by
      change 2^n=2*2^(n-1)
      calc
        2^n=2^(n-1+1):=congrArg (fun k:ℕ=>2^k) (by omega)
        _=_:=by rw [pow_succ,Nat.mul_comm]
    change t<2^(n-1)
    omega
  have hCube:(J.erase x).powerset⊆F:=canonical_contains_cube J x l t
  have hUse:∀i∈J,∃A∈F,i∈A:=by
    intro i hi
    by_cases hix:i=x
    · subst i
      by_contra hn
      have hsub:F⊆(J.erase x).powerset:=by
        intro A hA
        refine Finset.mem_powerset.mpr ?_
        intro z hz
        exact Finset.mem_erase.mpr ⟨fun he=>hn ⟨A,hA,he ▸ hz⟩,hs A hA hz⟩
      have hcap:=Finset.card_le_card hsub
      rw [Finset.card_powerset] at hcap
      have hM:M=2*2^(J.erase x).card:=by
        dsimp [M,n];rw [←Finset.card_erase_add_one hx,pow_succ,Nat.mul_comm]
      omega
    · exact ⟨{i},hCube (Finset.mem_powerset.mpr
        (Finset.singleton_subset_iff.mpr (Finset.mem_erase.mpr ⟨hix,hi⟩))),Finset.mem_singleton_self _⟩
  let B:=rootCone x (orderedColex l t)
  have hlen:l.length=(J.erase x).card:=by rw [←List.toFinset_card_of_nodup hn,hl]
  have hcap:t≤2^l.length:=by rw [hlen];exact ht
  have hHc:(orderedColex l t).card=t:=ordered_card l t hn hcap
  have hHw:weight (orderedColex l t)=W t:=ordered_weight l t hn hcap
  have hBw:weight B=W t+t:=by
    change weight (rootCone x (orderedColex l t))=_
    rw [cone_weight (ordered_avoids_root hl),hHc,hHw]
  have hBC:B⊆J.powerset:=cone_in_cube hx hl
  have hledger:weight F+weight B=weight J.powerset:=Finset.sum_sdiff hBC
  rw [hBw,cube_weight_ordered] at hledger
  change weight F+(W t+t)=W M at hledger
  have hM:2*W M=n*M:=W_pow n
  have hmu:n*F.card+n*t=n*M:=by rw [←Nat.mul_add,hc]
  have hEx:=third_weight_excess n (by omega)
  change n*t<2*W t+2*t at hEx
  refine ⟨F,hf,hs,hUse,?_,?_,?_⟩
  · change 3*F.card<2*M
    omega
  · change 2*M≤3*F.card+2
    omega
  · change 2*weight F<n*F.card
    omega

#print axioms third_weight_excess
#print axioms dense_uniform_sharp_witness
end
end UCSizeStability.DenseFC
