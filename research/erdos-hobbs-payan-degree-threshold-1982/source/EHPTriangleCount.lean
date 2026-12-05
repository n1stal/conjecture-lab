module
public import EHPBase
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Ring

@[expose] public section
namespace ErdosHobbsPayan1982
open Finset
open scoped BigOperators Classical

variable {ι : Type*} [Fintype ι]

noncomputable def relPairs (R:ι→ι→Prop) : Finset (ι×ι) :=
  univ.filter fun p=>R p.1 p.2

noncomputable def relTriples (R:ι→ι→Prop) : Finset (ι×(ι×ι)) :=
  univ.filter fun p=>R p.1 p.2.1 ∧ R p.2.1 p.2.2 ∧ R p.2.2 p.1

lemma mem_relPairs (R:ι→ι→Prop) (a b:ι) :
    (a,b)∈relPairs R ↔ R a b := by
  classical
  simp [relPairs]

lemma mem_relTriples (R:ι→ι→Prop) (a b c:ι) :
    (a,b,c)∈relTriples R ↔ R a b ∧ R b c ∧ R c a := by
  classical
  simp [relTriples]

/-- Triangle-count inequality for a symmetric relation, with arbitrary loops.
All sums range over ordered tuples, so no factor or repeated-index exception. -/
theorem triangle_card_sq_le (R:ι→ι→Prop) (hsym:∀a b,R a b↔R b a) :
    (relTriples R).card^2 ≤ (relPairs R).card^3 := by
  classical
  let f : ι→ι→ℕ := fun a b=>if R a b then 1 else 0
  have hf : ∀a b,f a b=f b a := by intro a b; simp [f,hsym a b]
  let g : ι→ℕ := fun a=>∑c:ι,(f a c)^2
  let h : ι×ι→ℕ := fun p=>∑c:ι,f p.1 c*f p.2 c
  let e : ℕ := ∑p:ι×ι,(f p.1 p.2)^2
  have he : e=(relPairs R).card := by
    dsimp [e,relPairs]
    have hcard : ((univ:Finset (ι×ι)).filter (fun p=>R p.1 p.2)).card=
        ∑p:ι×ι,if R p.1 p.2 then 1 else 0 := by
      simpa only [Nat.cast_id] using (Finset.natCast_card_filter (R:=ℕ)
        (fun p:ι×ι=>R p.1 p.2) univ)
    rw [hcard]
    apply sum_congr rfl
    intro p hp
    by_cases H:R p.1 p.2 <;> simp [f,H]
  have heg : (∑a:ι,g a)=e := by
    dsimp [g,e]
    rw [Fintype.sum_prod_type]
  have hh : ∀p:ι×ι,(h p)^2≤g p.1*g p.2 := by
    intro p
    dsimp [h,g]
    exact sum_mul_sq_le_sq_mul_sq univ (f p.1) (f p.2)
  have hhh : (∑p:ι×ι,(h p)^2)≤e^2 := calc
    _ ≤ ∑p:ι×ι,g p.1*g p.2 := sum_le_sum fun p _=>hh p
    _ = (∑a:ι,g a)^2 := by
      rw [Fintype.sum_prod_type,pow_two,sum_mul_sum]
    _ = e^2 := by rw [heg]
  have htri := sum_mul_sq_le_sq_mul_sq (univ : Finset (ι×ι))
    (fun p=>f p.1 p.2) h
  have hT : (∑p:ι×ι,f p.1 p.2*h p)=(relTriples R).card := by
    dsimp [h,relTriples]
    have hcard : ((univ:Finset (ι×(ι×ι))).filter
        (fun p=>R p.1 p.2.1∧R p.2.1 p.2.2∧R p.2.2 p.1)).card=
        ∑p:ι×(ι×ι),if R p.1 p.2.1∧R p.2.1 p.2.2∧R p.2.2 p.1 then 1 else 0 := by
      simpa only [Nat.cast_id] using (Finset.natCast_card_filter (R:=ℕ)
        (fun p:ι×(ι×ι)=>R p.1 p.2.1∧R p.2.1 p.2.2∧R p.2.2 p.1) univ)
    rw [hcard]
    simp only [Fintype.sum_prod_type,Finset.mul_sum]
    apply sum_congr rfl
    intro a ha
    apply sum_congr rfl
    intro b hb
    apply sum_congr rfl
    intro c hc
    by_cases h1:R a b <;> by_cases h2:R b c <;> by_cases h3:R c a <;>
      have h4 : R a c ↔ R c a := hsym a c <;>
      simp [f,h1,h2,h3,h4]
  rw [hT] at htri
  calc
    _ ≤ e*(∑p:ι×ι,(h p)^2) := htri
    _ ≤ e*e^2 := Nat.mul_le_mul_left _ hhh
    _ = (relPairs R).card^3 := by rw [he]; ring

end ErdosHobbsPayan1982
