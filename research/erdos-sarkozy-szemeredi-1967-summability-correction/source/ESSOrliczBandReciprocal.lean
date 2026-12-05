module
public import ESSOrliczBandShadow

@[expose] public section
namespace ESS1967
open Finset BenkoskiErdos1974
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 450000

/-- Exact reciprocal sum obtained by taking products of the selected
prime subsets. In particular products of all earlier prime subsets
have mass precisely the earlier Euler factor. -/
theorem orlicz_event_product_sum {P:Finset ℕ}(hP:∀p∈P,p.Prime)
    (E:Finset ℕ→Prop):
    (∑a∈(P.powerset.filter E).image chosenPrimeProduct,(a:ℝ)⁻¹)=
      primeEulerProduct P*eventProb P reciprocalBernoulli E:=by
  have hinj:Set.InjOn chosenPrimeProduct ↑(P.powerset.filter E):=by
    intro S hS R hR he
    have hs:S⊆P:=Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
    have hr:R⊆P:=Finset.mem_powerset.mp (Finset.mem_filter.mp hR).1
    exact orlicz_prime_product_inj
      (fun p hp=>hP p (hs hp)) (fun p hp=>hP p (hr hp)) he
  rw [Finset.sum_image hinj,ess_weighted_event hP]
  apply Finset.sum_congr rfl
  intro R _
  rw [chosenPrimeProduct,Nat.cast_prod,Finset.prod_inv_distrib]

lemma orlicz_all_product_sum {P:Finset ℕ}(hP:∀p∈P,p.Prime):
    (∑a∈P.powerset.image chosenPrimeProduct,(a:ℝ)⁻¹)=primeEulerProduct P:=by
  simpa only [Finset.filter_true,eventProb_univ,mul_one] using
    (orlicz_event_product_sum hP (fun _=>True))

lemma orlicz_actual_primeFactors_subset {a X:ℕ}(ha:0<a)(hax:a<X):
    a.primeFactors⊆allPrimeSet X:=by
  intro p hp
  have pp:=Nat.prime_of_mem_primeFactors hp
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
    ⟨by have:=pp.two_le;omega,(Nat.le_of_dvd ha (Nat.dvd_of_mem_primeFactors hp)).trans hax.le⟩,pp⟩

/-- Literal numerical reciprocal sum is bounded by the products
in the current exact band plus all squarefree products in the old
prefix. The current exact event allows even products above the
numerical cutoff; this only enlarges the right hand side. -/
theorem orlicz_reciprocal_band_le {A:Set ℕ}{x:ℝ}{Q:Finset ℕ}
    (hA:PrimitiveSquarefree A)(hQP:Q⊆orliczPrimePrefix x):
    reciprocalBelowReal A x≤
      primeEulerProduct (orliczPrimePrefix x)*
        eventProb (orliczPrimePrefix x) reciprocalBernoulli (orliczBandExact A Q)+
      primeEulerProduct Q:=by
  let P:=orliczPrimePrefix x
  let E:=orliczBandExact A Q
  let U:=(Finset.range ⌈x⌉₊).filter (fun a=>a∈A)
  let F:=Q.powerset.image chosenPrimeProduct
  let G:=(P.powerset.filter E).image chosenPrimeProduct
  have hP:∀p∈P,p.Prime:=orlicz_prefix_prime x
  have hQ:∀p∈Q,p.Prime:=fun p hp=>hP p (hQP hp)
  have hsub:U⊆F∪G:=by
    intro a ha
    obtain ⟨hax,hAa⟩:=Finset.mem_filter.mp ha
    have hAP:=hA.1 a hAa
    have hsup:a.primeFactors⊆P:=
      orlicz_actual_primeFactors_subset (by omega) (Finset.mem_range.mp hax)
    have haEq:chosenPrimeProduct a.primeFactors=a:=
      Nat.prod_primeFactors_of_squarefree hAP.2
    by_cases h:a.primeFactors⊆Q
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨a.primeFactors,Finset.mem_powerset.mpr h,haEq⟩)
    · have hE:E a.primeFactors:=by
        change chosenPrimeProduct a.primeFactors∈A ∧ ¬a.primeFactors⊆Q
        exact ⟨by rw [haEq]; exact hAa,h⟩
      exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨a.primeFactors,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsup,hE⟩,haEq⟩)
  have hd:Disjoint F G:=by
    rw [Finset.disjoint_left]
    intro a haF haG
    obtain ⟨S,hS,hSa⟩:=Finset.mem_image.mp haF
    obtain ⟨R,hR,hRa⟩:=Finset.mem_image.mp haG
    have hs:S⊆Q:=Finset.mem_powerset.mp hS
    obtain ⟨hr,hE⟩:=Finset.mem_filter.mp hR
    have hr':R⊆P:=Finset.mem_powerset.mp hr
    have he:S=R:=orlicz_prime_product_inj (fun p hp=>hQ p (hs hp))
      (fun p hp=>hP p (hr' hp)) (hSa.trans hRa.symm)
    exact hE.2 (he ▸ hs)
  change (∑a∈U,(a:ℝ)⁻¹)≤primeEulerProduct P*eventProb P reciprocalBernoulli E+
    primeEulerProduct Q
  calc
    _≤∑a∈F∪G,(a:ℝ)⁻¹:=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _=>by positivity)
    _=(∑a∈F,(a:ℝ)⁻¹)+(∑a∈G,(a:ℝ)⁻¹):=Finset.sum_union hd
    _=primeEulerProduct Q+primeEulerProduct P*eventProb P reciprocalBernoulli E:=by
      rw [orlicz_all_product_sum hQ,orlicz_event_product_sum hP E]
    _=_:=by ring

#print axioms orlicz_event_product_sum
#print axioms orlicz_reciprocal_band_le
end
end ESS1967
