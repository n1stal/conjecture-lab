module
public import SSUnionCodePolynomial
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
@[expose] public section
namespace SSGraphIntersections.UnionCounterexample
open Finset
open scoped Classical
noncomputable def wtCard {ι : Type*} [Fintype ι] (P : (ι→Bool)→Prop) : ℕ :=
  (univ.filter P).card

theorem bit_fiber_uniform {X ι : Type*} [DecidableEq X] [Fintype X] [Fintype ι]
    (g : ι → X) (hg : Function.Injective g) (P : (ι→Bool)→Prop) :
    2^(Fintype.card ι) * (univ.filter (fun β : X → Bool => P (fun i=>β (g i)))).card =
      wtCard P * 2^(Fintype.card X) := by
  classical
  let T := {x : X // x ∉ Set.range g}
  let e : ι ⊕ T ≃ X := ((Equiv.ofInjective g hg).sumCongr (Equiv.refl T)).trans
    (Equiv.Set.sumCompl (Set.range g))
  let f : (X→Bool) ≃ ((ι→Bool) × (T→Bool)) :=
    (e.symm.arrowCongr (Equiv.refl Bool)).trans (Equiv.sumArrowEquivProdArrow _ _ _)
  let H : Finset (ι→Bool) := univ.filter P
  have hfst (β : X→Bool) : (f β).1 = fun i=>β (g i) := rfl
  have hcard : (univ.filter (fun β : X→Bool => P (fun i=>β (g i)))).card =
      H.card * Fintype.card (T→Bool) := by
    rw [← Finset.card_univ (α:=T→Bool),← Finset.card_product]
    apply Finset.card_equiv f
    intro β
    simp [H,hfst]
  have hf := Fintype.card_congr f
  have htotal : 2^(Fintype.card X) = 2^(Fintype.card ι) * Fintype.card (T→Bool) := by
    simpa only [Fintype.card_fun,Fintype.card_bool,Fintype.card_prod] using hf
  rw [hcard,htotal]
  change _ = H.card * _
  ring

noncomputable def sampleEquiv (p : ℕ) [Fact (Nat.Prime p)] :
    Fin (CodeS p) ≃ ZMod p × (ZMod p→Bool) :=
  (Fintype.equivFinOfCardEq (by simp [CodeS,Fintype.card_prod,Fintype.card_fun,ZMod.card])).symm

noncomputable def sampleBit {p : ℕ} [Fact (Nat.Prime p)] (i : Fin (CodeN p))
    (u : Fin (CodeS p)) : Bool :=
  (sampleEquiv p u).2 (codeEval p i (sampleEquiv p u).1)

noncomputable def codeA {p : ℕ} [Fact (Nat.Prime p)] (i : Fin (CodeN p)) :
    Finset (Fin (CodeS p)) := univ.filter (fun u => sampleBit i u = true)

noncomputable def sampleEvent {p : ℕ} [Fact (Nat.Prime p)] {ι : Type*} (v : ι → Fin (CodeN p))
    (P : (ι→Bool)→Prop) : Finset (Fin (CodeS p)) :=
  univ.filter (fun u => P (fun i=>sampleBit (v i) u))

/-- Equirestriction at each good evaluation point. The two inequalities incur at
most 3 parts in 1000 from *all* collisions. There is no independence assumption. -/
theorem sample_event_bounds {p : ℕ} [Fact (Nat.Prime p)] {ι : Type*} [Fintype ι]
    (v : ι → Fin (CodeN p)) (hv : Function.Injective v) (hr : Fintype.card ι ≤ 16)
    (P : (ι→Bool)→Prop) :
    1000 * 2^(Fintype.card ι) * (sampleEvent v P).card ≤
      (1000 * wtCard P + 3 * 2^(Fintype.card ι)) * CodeS p ∧
    1000 * wtCard P * CodeS p ≤
      1000 * 2^(Fintype.card ι) * (sampleEvent v P).card +
        3 * 2^(Fintype.card ι) * CodeS p := by
  classical
  let r := 2^(Fintype.card ι)
  let Z := 2^p
  let H := wtCard P
  let bad := codeBad v
  let A (x : ZMod p) := (univ.filter (fun β : ZMod p→Bool =>
    P (fun i=>β (codeEval p (v i) x)))).card
  have heq : (sampleEvent v P).card = ∑ x,A x := by
    calc
      _ = (univ.filter (fun u:ZMod p × (ZMod p→Bool) =>
        P (fun i=>u.2 (codeEval p (v i) u.1)))).card := by
          apply Finset.card_equiv (sampleEquiv p)
          intro u
          constructor
          · intro h
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp h).2⟩
          · intro h
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp h).2⟩
      _ = _ := by simp only [A,Finset.card_filter,Fintype.sum_prod_type]
  have hH : H ≤ r := by
    simpa [H,wtCard,r,Fintype.card_fun] using
      (Finset.card_le_univ (univ.filter P))
  have hA (x : ZMod p) : A x ≤ Z := by
    simpa [A,Z,Fintype.card_fun,ZMod.card] using (Finset.card_le_univ
      (univ.filter (fun β : ZMod p→Bool => P (fun i=>β (codeEval p (v i) x)))))
  have hgood (x : ZMod p) (hx : x ∉ bad) : r * A x = H * Z := by
    have hg : Function.Injective (fun i=>codeEval p (v i) x) := by
      simpa [bad,codeBad] using hx
    simpa [r,A,H,Z,ZMod.card] using bit_fiber_uniform _ hg P
  have Hb : 1000 * bad.card ≤ 3*p := by
    have hcard := code_bad_card hv
    have h16 : Fintype.card ι ^ 2 ≤ 256 := by
      simpa using (Nat.pow_le_pow_left hr 2)
    have hb' : bad.card ≤ 256*(p/100000) := hcard.trans (Nat.mul_le_mul_right _ h16)
    omega
  let err (x : ZMod p) := if x∈bad then r*Z else 0
  have herr : ∑ x,err x = bad.card*(r*Z) := by simp [err]
  have hu := Finset.sum_le_sum (s:=univ) (f:=fun x => r*A x)
    (g:=fun x=> H*Z+err x) (fun x _ => by
      by_cases hx : x∈bad
      · have h := Nat.mul_le_mul_left r (hA x)
        simp [err,hx]; omega
      · simp [err,hx,hgood x hx])
  have hl := Finset.sum_le_sum (s:=univ) (f:=fun _ : ZMod p => H*Z)
    (g:=fun x=> r*A x+err x) (fun x _ => by
      by_cases hx : x∈bad
      · have h := Nat.mul_le_mul_right Z hH
        simp [err,hx]; omega
      · simp [err,hx,hgood x hx])
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,←heq,herr,
    Finset.sum_const,Finset.card_univ,ZMod.card,smul_eq_mul] at hu hl
  change 1000*r*(sampleEvent v P).card ≤ (1000*H+3*r)*(p*Z) ∧
    1000*H*(p*Z) ≤ 1000*r*(sampleEvent v P).card+3*r*(p*Z)
  constructor
  · nlinarith only [Nat.mul_le_mul_right 1000 hu,Nat.mul_le_mul_right (r*Z) Hb]
  · nlinarith only [Nat.mul_le_mul_right 1000 hl,Nat.mul_le_mul_right (r*Z) Hb]

end SSGraphIntersections.UnionCounterexample
