module
public import QCStableGap
public import QCFactors
@[expose] public section
open Finset Function Polynomial
namespace QC
set_option linter.unusedSectionVars false
variable {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]

theorem product_inverse_geom {I:Type*} [Fintype I] (q:ℝ) (hq:0<q) (hql:q<1)
    (w:I→ℕ) (hw:∀i,0<w i) :
    ∏ i:I,(1-(q⁻¹)^(w i))⁻¹ =
      q^(∑ i:I,w i) / ((q-1)^Fintype.card I * ∏ i:I,qInt q (w i)) := by
  classical
  have hqp : q≠0 := ne_of_gt hq
  have hq1 : q-1≠0 := sub_ne_zero.mpr (ne_of_lt hql)
  have he : ∀ i:I,(1-(q⁻¹)^(w i))⁻¹ = q^(w i)/((q-1)*qInt q (w i)) := by
    intro i
    have hqpow:q^(w i)≠0:=pow_ne_zero _ hqp
    have hn:1-(q⁻¹)^(w i)≠0:=one_sub_pow_ne_zero q⁻¹ (inv_pos.mpr hq)
      (by intro h; have hh:=inv_eq_one.mp h; exact ne_of_lt hql hh) (w i) (hw i)
    have hId := qInt_mul_one_sub q (w i)
    rw [inv_pow] at hn ⊢
    -- directly clear nonzero factors
    have hneg : (q-1)*qInt q (w i)=q^(w i)-1 := by linarith [hId]
    rw [hneg]
    have hh : q^(w i)-1≠0 := sub_ne_zero.mpr (ne_of_lt (pow_lt_one₀ hq.le hql (Nat.ne_of_gt (hw i))))
    field_simp [hn,hqpow,hh]
  simp_rw [he,prod_div_distrib,prod_mul_distrib,prod_const,card_univ,prod_pow_eq_pow_sum]

noncomputable def reciprocalSum (q:ℝ) (w:V→ℕ) (uv:E→Edge V) (A:Finset E) : ℝ :=
  ∑ R∈A.powerset, (-1:ℝ)^R.card *
    (q-1)^(Fintype.card V-(parts (edgeClass uv R)).card) /
      ∏ a:PartType (edgeClass uv R),qInt q (classWeight w (edgeClass uv R) a)

theorem reciprocal_from_IE (q:ℝ) (hq:0<q) (hql:q<1)
    (w:V→ℕ) (hw:∀v,0<w v) (uv:E→Edge V) (A:Finset E) :
    reciprocalSum q w uv A = ((q-1)^Fintype.card V / q^(totalWeight w)) *
      stableIE q⁻¹ w uv A := by
  classical
  unfold stableIE reciprocalSum
  rw [mul_sum]
  apply sum_congr rfl
  intro R _
  rw [product_inverse_geom q hq hql _ (classWeight_pos w hw _),sum_classWeight]
  have hcard : Fintype.card (PartType (edgeClass uv R)) = (parts (edgeClass uv R)).card := by
    simp [PartType]
  rw [hcard]
  have hle:(parts (edgeClass uv R)).card≤Fintype.card V := by
    exact card_le_univ _
  have hPow : (q-1)^Fintype.card V =
      (q-1)^((parts (edgeClass uv R)).card) *
        (q-1)^(Fintype.card V-(parts (edgeClass uv R)).card) := by
    rw [←pow_add,Nat.add_sub_of_le hle]
  rw [hPow,totalWeight]
  have hp := pow_ne_zero (Fintype.card V) (sub_ne_zero.mpr (ne_of_lt hql))
  have hp' := pow_ne_zero ((parts (edgeClass uv R)).card) (sub_ne_zero.mpr (ne_of_lt hql))
  have hqpow := pow_ne_zero (∑ v:V,w v) (ne_of_gt hq)
  have hprod : (∏ a:PartType (edgeClass uv R),qInt q (classWeight w (edgeClass uv R) a))≠0 :=
    prod_ne_zero_iff.mpr (fun a _=>ne_of_gt (qInt_pos q hq (classWeight_pos w hw _ a)))
  field_simp [hp',hqpow,hprod]

theorem reciprocal_from_gaps (q:ℝ) (hq:0<q) (hql:q<1)
    (w:V→ℕ) (hw:∀v,0<w v) (uv:E→Edge V) (A:Finset E)
    (hn:∀e∈A,(uv e).1≠(uv e).2) :
    reciprocalSum q w uv A =
      ∑ σ:Perm V, q^(reverseOffset w σ (representative uv A σ)) /
        ∏ i:Fin (Fintype.card V),qInt q (suffixWeight w σ i) := by
  rw [reciprocal_from_IE q hq hql w hw uv A,
    stable_gap_all q⁻¹ (inv_pos.mpr hq)
      (by intro h; exact ne_of_lt hql (inv_eq_one.mp h)) w hw uv A hn]
  unfold stableGap
  rw [mul_sum]
  apply sum_congr rfl
  intro σ _
  rw [product_inverse_geom q hq hql _ (suffix_pos w hw σ),sumSuffix_eq]
  simp only [Fintype.card_fin,inv_pow]
  simp only [pow_add]
  have hqpow : ∀n:ℕ,q^n≠0 := fun n=>pow_ne_zero _ (ne_of_gt hq)
  have h1:=pow_ne_zero (Fintype.card V) (sub_ne_zero.mpr (ne_of_lt hql))
  have hprod:(∏ i:Fin (Fintype.card V),qInt q (suffixWeight w σ i))≠0 :=
    prod_ne_zero_iff.mpr (fun i _=>ne_of_gt (qInt_pos q hq (suffix_pos w hw σ i)))
  field_simp [hqpow,h1,hprod]

noncomputable def positiveTerm (w:V→ℕ) (σ τ:Perm V) : ℕ[X] :=
  X^(reverseOffset w σ τ) *
    ∏ k∈Icc 1 (totalWeight w) \ (univ.image (suffixWeight w σ)),qIntPoly k

theorem positiveTerm_eval (q:ℝ) (hq:0<q) (w:V→ℕ) (hw:∀v,0<w v) (σ τ:Perm V) :
    (positiveTerm w σ τ).eval₂ (Nat.castRingHom ℝ) q =
      qFactorial q (totalWeight w) * q^(reverseOffset w σ τ) /
         ∏ i:Fin (Fintype.card V),qInt q (suffixWeight w σ i) := by
  classical
  unfold positiveTerm qFactorial
  change (eval₂RingHom (Nat.castRingHom ℝ) q) _ = _
  simp [map_mul,map_pow,map_prod,qIntPoly_eval]
  have hsub : (univ.image (suffixWeight w σ)) ⊆ Icc 1 (totalWeight w) := by
    intro k hk
    obtain ⟨i,_,rfl⟩:=mem_image.mp hk
    exact mem_Icc.mpr ⟨suffix_pos w hw σ i,suffix_le w σ i⟩
  have hp := prod_sdiff (f:=qInt q) hsub
  have hi : ∏ k∈univ.image (suffixWeight w σ),qInt q k =
      ∏ i:Fin (Fintype.card V),qInt q (suffixWeight w σ i) := by
    apply prod_image
    intro a _ b _ h
    exact (suffix_strictAnti w hw σ).injective h
  rw [hi] at hp
  rw [←hp]
  have hn : (∏ i:Fin (Fintype.card V),qInt q (suffixWeight w σ i))≠0 :=
    prod_ne_zero_iff.mpr (fun i _=>ne_of_gt (qInt_pos q hq (suffix_pos w hw σ i)))
  field_simp [hn]

noncomputable def reciprocalCert (w:V→ℕ) (uv:E→Edge V) (A:Finset E) : ℕ[X] :=
  ∑ σ:Perm V,positiveTerm w σ (representative uv A σ)

theorem reciprocalCert_eval (q:ℝ) (hq:0<q) (hql:q<1)
    (w:V→ℕ) (hw:∀v,0<w v) (uv:E→Edge V) (A:Finset E)
    (hn:∀e∈A,(uv e).1≠(uv e).2) :
    (reciprocalCert w uv A).eval₂ (Nat.castRingHom ℝ) q =
      qFactorial q (totalWeight w) * reciprocalSum q w uv A := by
  classical
  rw [reciprocal_from_gaps q hq hql w hw uv A hn,mul_sum]
  unfold reciprocalCert
  change (eval₂RingHom (Nat.castRingHom ℝ) q) _ = _
  rw [map_sum]
  apply sum_congr rfl
  intro σ _
  rw [show (eval₂RingHom (Nat.castRingHom ℝ) q) (positiveTerm w σ (representative uv A σ)) =
    (positiveTerm w σ (representative uv A σ)).eval₂ (Nat.castRingHom ℝ) q from rfl,
    positiveTerm_eval q hq w hw]
  ring
end QC
