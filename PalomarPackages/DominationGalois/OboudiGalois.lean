module
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.ComputeDegree
public import OboudiGlobalFactor

@[expose] public section
namespace Oboudi
open Polynomial
open scoped ComplexConjugate
set_option maxHeartbeats 0
noncomputable section

/-- Rational polynomial with odd Galois group has only real roots. -/
theorem odd_gal_splits_real (p:ℚ[X]) (hodd:Odd (Nat.card p.Gal)) :
    (p.map (algebraMap ℚ ℝ)).Splits := by
  classical
  let : Fact ((p.map (algebraMap ℚ ℂ)).Splits) := Polynomial.Gal.splits_ℚ_ℂ
  let c:=Gal.restrict p ℂ (Complex.conjAe.restrictScalars ℚ)
  have hc2:c^2=1:=by
    unfold c
    rw [←map_pow,
      show Complex.conjAe.restrictScalars ℚ ^ 2 = 1 from AlgEquiv.ext Complex.conj_conj,
      map_one]
  have hd2:orderOf c∣2:=orderOf_dvd_of_pow_eq_one hc2
  have hdn := orderOf_dvd_natCard c
  have horder:orderOf c=1 := by
    rcases (Nat.dvd_prime Nat.prime_two).mp hd2 with h|h
    · exact h
    · rw [h] at hdn
      obtain ⟨k,hk⟩:=hodd
      obtain ⟨m,hm⟩:=hdn
      omega
  have hc : c=1 := orderOf_eq_one_iff.mp horder
  have hmap : (p.map (algebraMap ℚ ℝ)).map (algebraMap ℝ ℂ)=p.map (algebraMap ℚ ℂ) := by
    rw [Polynomial.map_map,←IsScalarTower.algebraMap_eq ℚ ℝ ℂ]
  apply Splits.of_splits_map (algebraMap ℝ ℂ)
  · rw [hmap]; exact IsAlgClosed.splits _
  · intro z hz
    rw [hmap] at hz
    have hzroot : z∈p.rootSet ℂ := by
      rw [rootSet_def,Finset.mem_coe,Multiset.mem_toFinset,aroots_def]
      exact hz
    let w : p.rootSet ℂ := ⟨z,hzroot⟩
    have hfixed : Gal.galActionHom p ℂ c w=w := by rw [hc,map_one]; rfl
    have hconj := congrArg Subtype.val hfixed
    change ((Gal.galActionHom p ℂ (Gal.restrict p ℂ (Complex.conjAe.restrictScalars ℚ)) w):ℂ)=z at hconj
    rw [Gal.galActionHom_restrict] at hconj
    change conj z=z at hconj
    have him:=Complex.conj_eq_iff_im.mp hconj
    refine ⟨z.re,?_⟩
    apply Complex.ext
    · rfl
    · simpa using him.symm

def sunQuad : ℚ[X] := X^2+3*X+1

theorem sunQuad_gal_le_two : Nat.card sunQuad.Gal≤2 := by
  classical
  let : Fact ((sunQuad.map (algebraMap ℚ ℂ)).Splits) := Polynomial.Gal.splits_ℚ_ℂ
  have hdeg : sunQuad.natDegree=2 := by unfold sunQuad; compute_degree <;> norm_num
  have hcard : Nat.card (sunQuad.rootSet ℂ)≤2 := by
    rw [Nat.card_coe_set_eq,←hdeg]
    exact ncard_rootSet_le _ _
  have h := Nat.card_le_card_of_injective (Gal.galActionHom sunQuad ℂ) (Gal.galActionHom_injective sunQuad ℂ)
  rw [Nat.card_perm] at h
  exact h.trans ((Nat.factorial_le hcard).trans (by decide))

theorem sun_product_gal_le_two (a u v:ℕ) :
    Nat.card ((X:ℚ[X])^a * (X+2)^u * sunQuad^v).Gal≤2 := by
  classical
  let p:ℚ[X]:=X^a*(X+2)^u*sunQuad^v
  let E:=sunQuad.SplittingField
  have hs: (p.map (algebraMap ℚ E)).Splits := by
    unfold p
    rw [Polynomial.map_mul,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_pow,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_add,Polynomial.map_X]
    apply Splits.mul
    · apply Splits.mul
      · exact Splits.X_pow _
      · apply Splits.pow
        have h:(Polynomial.map (algebraMap ℚ E) (2:ℚ[X]))=C (2:E):=by norm_num; exact (C_eq_natCast (R:=E) 2).symm
        rw [h]
        exact Splits.X_add_C _
    · exact (SplittingField.splits sunQuad).pow v
  let : Fact ((p.map (algebraMap ℚ E)).Splits) := ⟨hs⟩
  have h:=Nat.card_le_card_of_surjective (Gal.restrict p E) (Gal.restrict_surjective p E)
  exact h.trans sunQuad_gal_le_two

theorem sun_product_odd_gal_trivial (a u v:ℕ)
    (hodd:Odd (Nat.card ((X:ℚ[X])^a*(X+2)^u*sunQuad^v).Gal)) :
    Nat.card ((X:ℚ[X])^a*(X+2)^u*sunQuad^v).Gal=1 := by
  have h:=sun_product_gal_le_two a u v
  obtain ⟨k,hk⟩:=hodd
  omega

/-- Negative answer to Cosme–Álvarez–Zenteno Question 4: no nontrivial
odd-order finite group occurs as a domination polynomial's Galois group. -/
theorem domination_odd_gal_trivial {V:Type*} [Fintype V] [DecidableEq V]
    (G:SimpleGraph V) [DecidableRel G.Adj]
    (hodd:Odd (Nat.card ((D G).map (Int.castRingHom ℚ)).Gal)) :
    Nat.card ((D G).map (Int.castRingHom ℚ)).Gal=1 := by
  let p:ℚ[X]:=(D G).map (Int.castRingHom ℚ)
  have hs := odd_gal_splits_real p hodd
  have he:(p.map (algebraMap ℚ ℝ))=OboudiTrace.overR (D G) := by
    unfold p OboudiTrace.overR
    rw [Polynomial.map_map]
    congr 1
  rw [he] at hs
  obtain ⟨a,u,v,hfac⟩ := global_factor G hs
  have hf:p=(X:ℚ[X])^a*(X+2)^u*sunQuad^v := by
    unfold p sunQuad
    rw [hfac]
    simp [Polynomial.map_mul,Polynomial.map_add,Polynomial.map_pow]
  change Odd (Nat.card p.Gal) at hodd
  change Nat.card p.Gal=1
  rw [hf] at hodd ⊢
  exact sun_product_odd_gal_trivial a u v hodd

#print axioms odd_gal_splits_real
#print axioms sun_product_odd_gal_trivial
#print axioms domination_odd_gal_trivial
end
end Oboudi
