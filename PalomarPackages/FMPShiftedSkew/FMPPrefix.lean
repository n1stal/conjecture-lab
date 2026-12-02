module
public import FMPBernoulli
public import Mathlib.Order.Interval.Finset.Nat
@[expose] public section
namespace FMP
noncomputable section
open Finset

theorem prefix_cylinder_sum (I:Finset (ℕ × Finset ℕ)) (L:ℕ→ℕ) (r j M:ℕ)
    (hj:1≤j) (x:ℝ) (hx:0≤x) (hx':x≤1)
    (hIdx:∀ p∈I,p.1≤r ∧ j≤L p.1 ∧ L p.1≤M)
    (hSet:∀ p∈I,p.2⊆Ioc j (L p.1) ∧ p.2.card=r-p.1)
    (hNest:∀p∈I,∀ i',p.1<i'→i'≤r→
      r-i'+1≤(p.2.filter (fun v=>v≤L i')).card) :
    ∑ p∈I, x^(L p.1-(r-p.1)-1)*(1-x)^(r-p.1) ≤ x^(j-1) := by
  let S:ℕ × Finset ℕ → Finset ℕ:=fun p=>Ioc j (L p.1)
  let P:ℕ × Finset ℕ → Finset ℕ:=Prod.snd
  let U:=Ioc j M
  have hS : ∀p∈I,S p⊆U:=by
    intro p hp a ha
    exact mem_Ioc.mpr ⟨(mem_Ioc.mp ha).1,(mem_Ioc.mp ha).2.trans ((hIdx p hp).2.2)⟩
  have hP : ∀p∈I,P p⊆S p:=fun p hp=>(hSet p hp).1
  have hlt (p:ℕ×Finset ℕ) (hp:p∈I) (q:ℕ×Finset ℕ) (hq:q∈I) (hpq:p.1<q.1)
      (B:Finset ℕ) (he:B∩S p=P p) (he':B∩S q=P q) : False := by
    have hsub : p.2.filter (fun v=>v≤L q.1)⊆q.2:=by
      intro v hv
      obtain ⟨hvp,hvL⟩:=mem_filter.mp hv
      have hvB:v∈B:=by
        have hh:v∈B∩S p:=he.symm ▸ hvp
        exact (mem_inter.mp hh).1
      have hvj:j<v:=(mem_Ioc.mp ((hSet p hp).1 hvp)).1
      have hh:v∈B∩S q:=mem_inter.mpr ⟨hvB,mem_Ioc.mpr ⟨hvj,hvL⟩⟩
      change v∈P q
      rw [←he']
      exact hh
    have hh:=card_le_card hsub
    have hn:=hNest p hp q.1 hpq (hIdx q hq).1
    have hqcard:=(hSet q hq).2
    omega
  have hd : ∀ p∈I,∀q∈I,p≠q→∀B:Finset ℕ,B⊆U→B∩S p=P p→B∩S q=P q→False := by
    intro p hp q hq hpq B _ he he'
    rcases lt_trichotomy p.1 q.1 with h|h|h
    · exact hlt p hp q hq h B he he'
    · have hSS:S p=S q:=by simp [S,h]
      have hPP:P p=P q:=by rw [←he,←he',hSS]
      exact hpq (Prod.ext h hPP)
    · exact hlt q hq p hp h B he' he
  have hh:=disjoint_cylinder_sum I x hx hx' U S P hS hP hd
  have hw : ∀p∈I,x^(L p.1-(r-p.1)-1)*(1-x)^(r-p.1) =
        x^(j-1)*bernWeight x (S p) (P p):=by
    intro p hp
    have hs:=hSet p hp
    have hcard:=card_le_card hs.1
    have hrange : (S p).card=L p.1-j:=by simp [S]
    have hc : (P p).card=r-p.1:=hs.2
    have hcard' : (P p).card≤(S p).card:=hcard
    rw [hrange,hc] at hcard'
    have hjL := (hIdx p hp).2.1
    rw [bernWeight,hrange,hc]
    rw [show L p.1-(r-p.1)-1=(j-1)+(L p.1-j-(r-p.1)) by omega,pow_add]
    ring
  rw [sum_congr rfl hw,←mul_sum]
  exact (mul_le_mul_of_nonneg_left hh (pow_nonneg hx _)).trans_eq (mul_one _)

#print axioms prefix_cylinder_sum
end
end FMP
