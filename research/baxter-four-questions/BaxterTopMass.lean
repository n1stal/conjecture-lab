module
public import BaxterBankWords

@[expose] public section
noncomputable section
namespace BaxterNLFT
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false

/-- The order-k pure top band excludes all words of shorter
total signed multiplicity, rather than just a frequency interval. -/
def topWordSupport {m:ℕ}(a:Fin m→ℕ)(c:ℝ)(k:ℕ):Finset ℤ :=
  (supp (homogeneous (bankSymbol (unsignedBank a c)) k)).filter
    (fun j=>¬WordRep a (2*k-1) j)

lemma topSupport_card {m:ℕ}(a:Fin m→ℕ)(c:ℝ)(hc:0≤c)(k:ℕ):
    (topWordSupport a c k).card≤m^(2*k) := by
  classical
  let X:=bankSymbol (unsignedBank a c)
  have hm:=homogeneous_major (unsigned_symbol_pos a c hc) (symbol_reflect (unsignedBank a c)) k
  have hsub:supp (homogeneous X k)⊆supp (X^k) := by
    intro j hj
    by_contra hn
    have he:=coef_eq_zero_of_notMem hn
    have hb:=hm.bound j
    rw [coef_scalar_mul,he,mul_zero,Complex.zero_re] at hb
    exact (mem_supp_iff _ _).mp hj (norm_le_zero_iff.mp hb)
  calc
    _ ≤ (supp (homogeneous X k)).card := Finset.card_le_card (Finset.filter_subset _ _)
    _ ≤ (supp (X^k)).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ.image (pairFreq a : BiWord k m→ℤ)).card :=
      Finset.card_le_card (unsignedSymbol_pow_support a c k)
    _ ≤ (Finset.univ:Finset (BiWord k m)).card:=Finset.card_image_le
    _ = _:=by simp [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,pow_add,show 2*k=k+k by omega]

lemma topSupport_lower_zero {m k:ℕ}{a:Fin m→ℕ}(hD:Dissociated (4*k) a)
    (hk:0<k)(ε:Fin m→ℝ)(hε:∀i,ε i=1∨ε i= -1)(c:ℝ)
    (s:Mode)(n:ℕ)(hn:n<k)(j:ℤ)(hj:j∈topWordSupport a c k):
    coef (signedHom s (bankSymbol (signedBank a ε c)) n) j=0 := by
  have hd:Dissociated (2*(2*k)) a:=by convert hD using 1 <;> omega
  have he:=homogeneous_twist hd hε (bank_symbol_twist hd ε hε c (by omega)) n (by omega)
  have hno:¬WordRep a (2*k-1) j:=(Finset.mem_filter.mp hj).2
  have hz:coef (homogeneous (bankSymbol (signedBank a ε c)) n) j=0 := by
    apply coef_zero_of_support he.leftSupport
    intro H
    exact hno (wordRep_weaken H (by omega))
  apply norm_eq_zero.mp
  rw [signedHom_coef_norm,hz,norm_zero]

lemma badHomogeneous_mass {m k:ℕ}{a:Fin m→ℕ}(hD:Dissociated (4*k) a)
    (hk:0<k)(c:ℝ)(hc:0≤c):
    let X:=bankSymbol (unsignedBank a c)
    let Bad:=(supp (homogeneous X k)).filter (WordRep a (2*k-1))
    (∑ j∈Bad,‖coef (homogeneous X k) j‖)≤
      (homogeneousCount k:ℝ)*((k^2*m^(2*k-1):ℕ):ℝ)*c^(2*k) := by
  classical
  let X:=bankSymbol (unsignedBank a c)
  let Bad:=(supp (homogeneous X k)).filter (WordRep a (2*k-1))
  change (∑ j∈Bad,‖coef (homogeneous X k) j‖)≤_
  have hm:=homogeneous_major (unsigned_symbol_pos a c hc) (symbol_reflect (unsignedBank a c)) k
  have hpoint(j:ℤ):‖coef (homogeneous X k) j‖≤
      (homogeneousCount k:ℝ)*(coef (X^k) j).re := by
    have h:=hm.bound j
    rw [coef_scalar_mul,Complex.mul_re] at h
    simpa using h
  calc
    _ ≤ ∑ j∈Bad,(homogeneousCount k:ℝ)*(coef (X^k) j).re :=
      Finset.sum_le_sum (fun j hj=>hpoint j)
    _ = (homogeneousCount k:ℝ)*(∑j∈Bad,(coef (X^k) j).re) := by rw [Finset.mul_sum]
    _ ≤ (homogeneousCount k:ℝ)*(((k^2*m^(2*k-1):ℕ):ℝ)*c^(2*k)) :=
      mul_le_mul_of_nonneg_left
        (wordShort_mass hD hk c hc Bad (fun j hj=>(Finset.mem_filter.mp hj).2)) (by positivity)
    _ = _:=by ring

lemma topWord_mass_unscaled {m k:ℕ}{a:Fin m→ℕ}(hD:Dissociated (4*k) a)
    (hk:0<k)(ε:Fin m→ℝ)(hε:∀i,ε i=1∨ε i= -1)(c:ℝ)(hc:0≤c)(s:Mode):
    universalMass ((m:ℝ)*c) k-
        (homogeneousCount k:ℝ)*((k^2*m^(2*k-1):ℕ):ℝ)*c^(2*k)≤
      ∑ j∈topWordSupport a c k,
        ‖coef (signedHom s (bankSymbol (signedBank a ε c)) k) j‖ := by
  classical
  let Y:=bankSymbol (unsignedBank a c)
  let X:=bankSymbol (signedBank a ε c)
  let Bad:=(supp (homogeneous Y k)).filter (WordRep a (2*k-1))
  let Good:=topWordSupport a c k
  have hd:Dissociated (2*(2*k)) a:=by convert hD using 1 <;> omega
  have htw:=homogeneous_twist hd hε (bank_symbol_twist hd ε hε c (by omega)) k (by omega)
  have hsplit:Wnorm (homogeneous Y k)=
      (∑j∈Bad,‖coef (homogeneous Y k) j‖)+(∑j∈Good,‖coef (homogeneous Y k) j‖) := by
    unfold Wnorm Bad Good topWordSupport
    rw [Finset.sum_filter_add_sum_filter_not]
  have hmass:=unsigned_homogeneous_mass a c hc k
  have hbad:=badHomogeneous_mass hD hk c hc
  change (∑j∈Bad,‖coef (homogeneous Y k) j‖)≤_ at hbad
  have hnorm(j:ℤ):‖coef (signedHom s X k) j‖=‖coef (homogeneous Y k) j‖ :=
    (signedHom_coef_norm s X k j).trans (twist_norm hε le_rfl htw j)
  change universalMass ((m:ℝ)*c) k-
       (homogeneousCount k:ℝ)*((k^2*m^(2*k-1):ℕ):ℝ)*c^(2*k)≤
    ∑ j∈Good,‖coef (signedHom s X k) j‖
  simp_rw [hnorm]
  linarith

lemma normalized_word_error (B:ℝ)(m k:ℕ)(hm:0<m)(hk:0<k):
    (homogeneousCount k:ℝ)*((k^2*m^(2*k-1):ℕ):ℝ)*(B/(m:ℝ))^(2*k)=
      (homogeneousCount k:ℝ)*(k:ℝ)^2*B^(2*k)/(m:ℝ) := by
  have hm0:(m:ℝ)≠0:=by exact_mod_cast hm.ne'
  have hpow:(m:ℝ)^(2*k)=(m:ℝ)^(2*k-1)*(m:ℝ) := by
    rw [←pow_succ,show 2*k-1+1=2*k by omega]
  push_cast
  rw [div_pow,hpow]
  field_simp [hm0,pow_ne_zero _ hm0]
  <;> ring

/-- Pure order-k high-frequency mass, uniformly in the bank size and
positions, with an exact finite collision loss and no lower-order
coefficient contribution. This is the large Wiener norm mechanism. -/
theorem bank_top_mass {m k:ℕ}{a:Fin m→ℕ}(hD:Dissociated (4*k) a)
    (hm:0<m)(hk:0<k)(ε:Fin m→ℝ)(hε:∀i,ε i=1∨ε i= -1)
    (B:ℝ)(hB:0≤B)(s:Mode):
    ∃ Ω:Finset ℤ,Ω.card≤m^(2*k) ∧
      (∀ n<k,∀ j∈Ω,coef (signedHom s (bankSymbol (signedBank a ε (B/(m:ℝ)))) n) j=0) ∧
      universalMass B k-(homogeneousCount k:ℝ)*(k:ℝ)^2*B^(2*k)/(m:ℝ)≤
        ∑ j∈Ω,‖coef (signedHom s (bankSymbol (signedBank a ε (B/(m:ℝ)))) k) j‖ := by
  let c:=B/(m:ℝ)
  have hc:0≤c:=by unfold c;positivity
  refine ⟨topWordSupport a c k,topSupport_card a c hc k,?_,?_⟩
  · intro n hn j hj
    exact topSupport_lower_zero hD hk ε hε c s n hn j hj
  · have h:=topWord_mass_unscaled hD hk ε hε c hc s
    have hmc:(m:ℝ)*c=B:=by unfold c;field_simp [show (m:ℝ)≠0 by exact_mod_cast hm.ne']
    rw [hmc] at h
    have he:=normalized_word_error B m k hm hk
    change (homogeneousCount k:ℝ)*((k^2*m^(2*k-1):ℕ):ℝ)*c^(2*k)=_ at he
    rw [he] at h
    exact h

#print axioms topSupport_card
#print axioms topSupport_lower_zero
#print axioms topWord_mass_unscaled
#print axioms bank_top_mass
end BaxterNLFT
end
