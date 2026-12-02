module
public import FMPPosetCoproduct
public import Mathlib.Algebra.Polynomial.AlgebraMap
@[expose] public section
namespace FMPCoproduct
open Finset Polynomial FMPAlgebra
noncomputable section
variable {V:Type*} [DecidableEq V] (R:V→V→Prop)

def isPoly (U:Finset V) (P:ℚ[X]) : Prop :=
  ∀ t:ℕ, P.eval (t:ℚ) = (count R U t:ℚ)

omit [DecidableEq V] in theorem ideal_self (U:Finset V) : U∈ideals R U :=
  (mem_ideals R).mpr ⟨Subset.rfl,fun _ hx _ _ _=>hx⟩

omit [DecidableEq V] in theorem ideal_empty (U:Finset V) : ∅∈ideals R U :=
  (mem_ideals R).mpr ⟨empty_subset _,by simp⟩

theorem count_step (U:Finset V) (t:ℕ) :
    count R U (t+1) = count R U t + ∑ I∈(ideals R U).erase U,count R I t := by
  rw [count_add]
  simp only [count_one,mul_one]
  rw [←Finset.sum_erase_add _ _ (ideal_self R U),add_comm]

theorem polynomial_exists (U:Finset V) : ∃ P:ℚ[X],isPoly R U P := by
  classical
  induction hn:U.card using Nat.strong_induction_on generalizing U with
  | ind n ih =>
    by_cases he:U=∅
    · subst U
      exact ⟨1,by intro t; simp [count_empty]⟩
    let recPoly (I:Finset V) : ℚ[X] :=
      if h:I.card<n then Classical.choose (ih I.card h I rfl) else 0
    have hrs (I:Finset V) (hI:I∈(ideals R U).erase U) : isPoly R I (recPoly I) := by
      have hi: I.card<n := by
        rw [←hn]
        apply card_lt_card
        exact Finset.ssubset_iff_subset_ne.mpr ⟨((mem_ideals R).mp (mem_erase.mp hI).2).1,(mem_erase.mp hI).1⟩
      unfold recPoly
      rw [dite_eq_left hi]
      exact Classical.choose_spec (ih I.card hi I rfl)
    let Q := ∑ I∈(ideals R U).erase U,recPoly I
    refine ⟨sumPoly Q,?_⟩
    intro t
    induction t with
    | zero => rw [sumPoly_eval]; simp [count_zero R (nonempty_iff_ne_empty.mpr he)]
    | succ t iht =>
      rw [sumPoly_eval,Finset.sum_range_succ,←sumPoly_eval,iht,count_step]
      push_cast
      rw [add_left_cancel_iff]
      unfold Q
      change (evalRingHom (t:ℚ)) _ = _
      rw [map_sum]
      exact Finset.sum_congr rfl (fun I hI=>hrs I hI t)

def omegaPoly (U:Finset V):ℚ[X] := Classical.choose (polynomial_exists R U)
theorem omegaPoly_eval (U:Finset V) : isPoly R U (omegaPoly R U) :=
  Classical.choose_spec (polynomial_exists R U)

theorem omegaPoly_empty : omegaPoly R ∅ = 1 := by
  apply eval_nat_ext
  intro t
  rw [omegaPoly_eval,count_empty,eval_one,Nat.cast_one]

theorem omegaPoly_const {U:Finset V} (hU:U.Nonempty) : (omegaPoly R U).coeff 0 = 0 := by
  rw [coeff_zero_eq_eval_zero,←Nat.cast_zero,omegaPoly_eval,count_zero R hU,Nat.cast_zero]

theorem polynomial_coproduct (U:Finset V) :
    (omegaPoly R U).comp (C 2 * X) =
      ∑ I∈ideals R U, omegaPoly R I * omegaPoly R (U\I) := by
  apply eval_nat_ext
  intro t
  rw [eval_comp,eval_mul,eval_C,eval_X]
  change _ = (evalRingHom (t:ℚ)) _
  rw [map_sum]
  rw [show (2:ℚ)*(t:ℚ)=((t+t:ℕ):ℚ) by push_cast; ring]
  rw [omegaPoly_eval,count_add]
  push_cast
  exact Finset.sum_congr rfl (fun I _=>by change _ = (_ * _ : ℚ[X]).eval (t:ℚ); rw [eval_mul,omegaPoly_eval,omegaPoly_eval])

theorem coeff_comp_scale (P:ℚ[X]) (a:ℚ) (j:ℕ):
    (P.comp (C a * X)).coeff j = a^j*P.coeff j := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [add_comp,hp,hq,mul_add]
  | monomial i r =>
    rw [monomial_comp, mul_pow, ←C_pow, ←mul_assoc, ←C_mul, coeff_C_mul]
    by_cases h:j=i
    · subst j; simp [mul_comm]
    · simp [coeff_X_pow,coeff_monomial,h]

/-- Hereditary family closed under lower ideals and their complementary filters. -/
def Closed (F:Finset V→Prop) : Prop :=
  ∀ U I, F U → IsIdeal R U I → F I ∧ F (U\I)

/-- Exact finite-poset version of FMP Theorem 3.4. -/
theorem nonnegative_of_linear {F:Finset V→Prop} (hF:Closed R F)
    (hlin:∀ U, F U → 0≤(omegaPoly R U).coeff 1) :
    ∀ U, F U → ∀ j,0≤(omegaPoly R U).coeff j := by
  classical
  intro U
  induction hn:U.card using Nat.strong_induction_on generalizing U with
  | ind n ih =>
    intro hU j
    by_cases he:U=∅
    · subst U; rw [omegaPoly_empty]; by_cases hh:j=0 <;> simp [coeff_one,hh]
    by_cases h0:j=0
    · subst j; rw [omegaPoly_const R (nonempty_iff_ne_empty.mpr he)]
    by_cases h1:j=1
    · subst j; exact hlin _ hU
    have hj:2≤j:=by omega
    let K := ((ideals R U).erase U).erase ∅
    have hE: (∅:Finset V) ∈ (ideals R U).erase U := mem_erase.mpr ⟨Ne.symm he,ideal_empty R U⟩
    have hcop := congrArg (fun P:ℚ[X]=>P.coeff j) (polynomial_coproduct R U)
    rw [coeff_comp_scale,←Finset.sum_erase_add _ _ (ideal_self R U),←Finset.sum_erase_add _ _ hE] at hcop
    simp only [sdiff_self,sdiff_empty,Finset.bot_eq_empty,omegaPoly_empty,mul_one,one_mul,coeff_add] at hcop
    have hc : (∑ I∈K,omegaPoly R I * omegaPoly R (U\I)).coeff j =
       ∑ I∈K,(omegaPoly R I * omegaPoly R (U\I)).coeff j := by
      change (lcoeff ℚ j) _ = _
      exact map_sum (lcoeff ℚ j) _ _
    change (2:ℚ)^j*(omegaPoly R U).coeff j =
      (∑ I∈K,omegaPoly R I * omegaPoly R (U\I)).coeff j + (omegaPoly R U).coeff j + (omegaPoly R U).coeff j at hcop
    rw [hc] at hcop
    have hnon : 0≤∑ I∈K,(omegaPoly R I * omegaPoly R (U\I)).coeff j := by
      apply Finset.sum_nonneg
      intro I hI
      have hh:=mem_erase.mp hI
      have hi:=mem_erase.mp hh.2
      have hId: IsIdeal R U I := (mem_ideals R).mp hi.2
      have hleft:I.card<n := by
        rw [←hn]
        exact card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hId.1,hi.1⟩)
      have hright:(U\I).card<n := by
        rw [←hn]
        apply card_lt_card
        apply Finset.ssubset_iff_subset_ne.mpr
        refine ⟨sdiff_subset,?_⟩
        intro eq
        obtain ⟨x,hx⟩:I.Nonempty:=nonempty_iff_ne_empty.mpr hh.1
        exact (mem_sdiff.mp (eq ▸ hId.1 hx)).2 hx
      have hl:=ih I.card hleft I rfl (hF U I hU hId).1
      have hr:=ih (U\I).card hright (U\I) rfl (hF U I hU hId).2
      rw [coeff_mul]
      exact Finset.sum_nonneg (fun p _=>mul_nonneg (hl p.1) (hr p.2))
    have hp:(2:ℚ)^j>2:=by
      calc
        (2:ℚ) = 2^1 := by norm_num
        _ < 2^j := pow_lt_pow_right₀ (by norm_num) (by omega)
    have hbound : 0≤((2:ℚ)^j-2)*(omegaPoly R U).coeff j := by
      dsimp [K] at hnon
      nlinarith [hcop]
    exact nonneg_of_mul_nonneg_right hbound (by linarith)

#print axioms polynomial_exists
#print axioms nonnegative_of_linear
end
end FMPCoproduct
