module
public import ESSOrliczBandBase

@[expose] public section
namespace ESS1967
open Finset BenkoskiErdos1974
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 450000

/-- Literal cross-band shadows of a primitive squarefree family are
disjoint even after restriction from a common ambient prime set. -/
lemma orlicz_shadow_incompatible {A:Set ℕ}{P Q P' Q' S:Finset ℕ}
    (hA:PrimitiveSquarefree A)(hP:∀p∈P,p.Prime)(hP':∀p∈P',p.Prime)
    (horder:P⊆Q')(hQ':Q'⊆P')
    (hi:orliczBandShadow A Q (S∩P))
    (hj:orliczBandShadow A Q' (S∩P')) : False:=by
  obtain ⟨R,hR,hRE,_⟩:=hi
  obtain ⟨T,hT,hTE,hTold⟩:=hj
  have hRP:R⊆P:=hR.trans Finset.inter_subset_right
  have hTP:T⊆P':=hT.trans Finset.inter_subset_right
  have hRQ:R⊆Q':=hRP.trans horder
  have hRT:R⊆T:=by
    intro p hp
    have hpS:p∈S:=(Finset.mem_inter.mp (hR hp)).1
    have hpQ:p∈Q':=hRQ hp
    have hpT:p∈T∩Q':=by
      rw [hTold]
      exact Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hpS,hQ' hpQ⟩,hpQ⟩
    exact (Finset.mem_inter.mp hpT).1
  have he:chosenPrimeProduct R=chosenPrimeProduct T:=
    hA.2 _ hRE.1 _ hTE.1 (primeProd_divides hRT)
  have hEq:R=T:=orlicz_prime_product_inj
    (fun p hp=>hP p (hRP hp)) (fun p hp=>hP' p (hTP hp)) he
  exact hTE.2 (hEq ▸ hRQ)

lemma orlicz_sampleAvg_sum {ι:Type*}(P:Finset ℕ)(I:Finset ι)
    (f:ι→Finset ℕ→ℝ):
    sampleAvg P reciprocalBernoulli (fun S=>∑i∈I,f i S)=
      ∑i∈I,sampleAvg P reciprocalBernoulli (f i):=by
  unfold sampleAvg
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]

lemma orlicz_disjoint_indicator_sum {ι:Type*}[DecidableEq ι](I:Finset ι)
    (E:ι→Prop)(hd:∀i∈I,∀j∈I,i≠j→E i→E j→False):
    (∑i∈I,eventIndicator (E i))≤1:=by
  by_cases h:∃i∈I,E i
  · obtain ⟨i,hi,hE⟩:=h
    rw [Finset.sum_eq_single i]
    · rw [eventIndicator_pos hE]
    · intro j hj hji
      exact eventIndicator_neg (fun hjE=>hd j hj i hi hji hjE hE)
    · exact fun hn=>False.elim (hn hi)
  · have he:∀i∈I,eventIndicator (E i)=0:=by
      intro i hi
      exact eventIndicator_neg (fun hE=>h ⟨i,hi,hE⟩)
    rw [Finset.sum_congr rfl he,Finset.sum_const_zero]
    norm_num

/-- Total shadow probability of all prime bands in any finite index
set is bounded by one. No independence of the different band events
is asserted; they are disjoint on a common finite Bernoulli space. -/
theorem orlicz_shadows_finset_le_one {A:Set ℕ}(hA:PrimitiveSquarefree A)
    (P Q:ℕ→Finset ℕ)(I:Finset ℕ)
    (hQP:∀i∈I,Q i⊆P i)(hP:∀i∈I,∀p∈P i,p.Prime)
    (horder:∀i∈I,∀j∈I,i<j→P i⊆Q j):
    (∑i∈I,eventProb (P i) reciprocalBernoulli (orliczBandShadow A (Q i)))≤1:=by
  let M:=I.biUnion P
  have hsub:∀i∈I,P i⊆M:=by
    intro i hi p hp
    exact Finset.mem_biUnion.mpr ⟨i,hi,hp⟩
  let E:ℕ→Finset ℕ→Prop:=fun i S=>orliczBandShadow A (Q i) (S∩P i)
  have heq:∀i∈I,eventProb (P i) reciprocalBernoulli (orliczBandShadow A (Q i))=
      eventProb M reciprocalBernoulli (E i):=by
    intro i hi
    exact (eventProb_restrict (hsub i hi) reciprocalBernoulli _).symm
  rw [Finset.sum_congr rfl heq]
  unfold eventProb
  rw [←orlicz_sampleAvg_sum M I]
  rw [←sampleAvg_one M reciprocalBernoulli]
  apply sampleAvg_mono (fun p _=>reciprocalBernoulli_bounds p)
  intro S _
  apply orlicz_disjoint_indicator_sum I (fun i=>E i S)
  intro i hi j hj hne hEi hEj
  rcases lt_or_gt_of_ne hne with hij|hji
  · exact orlicz_shadow_incompatible hA (hP i hi) (hP j hj)
      (horder i hi j hj hij) (hQP j hj) hEi hEj
  · exact orlicz_shadow_incompatible hA (hP j hj) (hP i hi)
      (horder j hj i hi hji) (hQP i hi) hEj hEi

/-- Initial segment form of the disjoint shadow ledger. -/
theorem orlicz_shadows_sum_le_one {A:Set ℕ}(hA:PrimitiveSquarefree A)
    (P Q:ℕ→Finset ℕ)(N:ℕ)
    (hQP:∀i<N,Q i⊆P i)(hP:∀i<N,∀p∈P i,p.Prime)
    (horder:∀i j,i<j→j<N→P i⊆Q j):
    (∑i∈range N,eventProb (P i) reciprocalBernoulli (orliczBandShadow A (Q i)))≤1:=
  orlicz_shadows_finset_le_one hA P Q (range N)
    (fun i hi=>hQP i (Finset.mem_range.mp hi))
    (fun i hi=>hP i (Finset.mem_range.mp hi))
    (fun i _ j hj hij=>horder i j hij (Finset.mem_range.mp hj))

#print axioms orlicz_shadows_finset_le_one
#print axioms orlicz_shadows_sum_le_one
end
end ESS1967
