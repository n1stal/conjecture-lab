module
public import ESSOrliczFiniteShadow
public import ESSBernoulliSplit
public import ESSPrescribedCutoff

@[expose] public section
namespace ESS1967
open Finset BenkoskiErdos1974 WeightedLYM
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 500000

/-- The literal prime prefix for the real numerical cutoff. -/
def orliczPrimePrefix (x:ℝ) : Finset ℕ := allPrimeSet ⌈x⌉₊

def orliczPrev (x:ℕ→ℝ)(i:ℕ) : ℝ := if i=0 then 100 else x (i-1)

def orliczBand (x:ℕ→ℝ)(i:ℕ) : Finset ℕ :=
  orliczPrimePrefix (x i) \ orliczPrimePrefix (orliczPrev x i)

/-- The selected prime set is exactly a member of the primitive family
and has a prime in the current (new) band. -/
def orliczBandExact (A:Set ℕ)(Q:Finset ℕ)(S:Finset ℕ):Prop :=
  chosenPrimeProduct S∈A ∧ ¬S⊆Q

/-- The selected set has exactly the old coordinates of a prime-set
witness and contains all the witness's new coordinates. -/
def orliczBandShadow (A:Set ℕ)(Q:Finset ℕ)(S:Finset ℕ):Prop :=
  ∃R:Finset ℕ,R⊆S ∧ orliczBandExact A Q R ∧ R∩Q=S∩Q

def orliczBandFiber (A:Set ℕ)(Q B S:Finset ℕ):Finset (Finset ℕ) :=
  B.powerset.filter (fun R=>orliczBandExact A Q (S∪R))

lemma orlicz_prefix_mono {x y:ℝ}(h:x≤y):
    orliczPrimePrefix x⊆orliczPrimePrefix y:=by
  intro p hp
  have pp:=(allPrimeSet_mem hp).1
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
    ⟨by have:=pp.two_le;omega,(allPrimeSet_mem hp).2.trans (Nat.ceil_mono h)⟩,pp⟩

lemma orlicz_prefix_prime (x:ℝ) (p:ℕ)(hp:p∈orliczPrimePrefix x):p.Prime:=
  (allPrimeSet_mem hp).1

lemma orlicz_prime_product_inj {S R:Finset ℕ}
    (hS:∀p∈S,p.Prime)(hR:∀p∈R,p.Prime)
    (h:chosenPrimeProduct S=chosenPrimeProduct R):S=R:=by
  have hs:(chosenPrimeProduct S).primeFactors=S:=Nat.primeFactors_prod hS
  have hr:(chosenPrimeProduct R).primeFactors=R:=Nat.primeFactors_prod hR
  rw [h] at hs
  exact hs.symm.trans hr

lemma orlicz_exact_shadow {A:Set ℕ}{Q S:Finset ℕ}
    (h:orliczBandExact A Q S):orliczBandShadow A Q S:=
  ⟨S,subset_rfl,h,rfl⟩

lemma orlicz_fiber_antichain {A:Set ℕ}{Q B S:Finset ℕ}
    (hA:PrimitiveSquarefree A)(hQB:Disjoint Q B)(hS:S⊆Q)
    (hQ:∀p∈Q,p.Prime)(hB:∀p∈B,p.Prime):
    weightedAntichain (orliczBandFiber A Q B S):=by
  intro R hR R' hR' hRR'
  obtain ⟨hRsub,hRE⟩:=Finset.mem_filter.mp hR
  obtain ⟨hR'sub,hR'E⟩:=Finset.mem_filter.mp hR'
  have hRsub':R⊆B:=Finset.mem_powerset.mp hRsub
  have hR'sub':R'⊆B:=Finset.mem_powerset.mp hR'sub
  have hu:S∪R⊆S∪R':=Finset.union_subset_union subset_rfl hRR'
  have he:chosenPrimeProduct (S∪R)=chosenPrimeProduct (S∪R') :=
    hA.2 _ hRE.1 _ hR'E.1 (primeProd_divides hu)
  have hSp : ∀p∈S,p.Prime := fun p hp=>hQ p (hS hp)
  have hRp : ∀p∈R,p.Prime := fun p hp=>hB p (hRsub' hp)
  have hR'p : ∀p∈R',p.Prime := fun p hp=>hB p (hR'sub' hp)
  have heU:S∪R=S∪R':=orlicz_prime_product_inj
    (fun p hp=>(Finset.mem_union.mp hp).elim (hSp p) (hRp p))
    (fun p hp=>(Finset.mem_union.mp hp).elim (hSp p) (hR'p p)) he
  have h1:=split_inter_right hQB hS hRsub'
  have h2:=split_inter_right hQB hS hR'sub'
  rw [heU] at h1
  exact h1.symm.trans h2

lemma orlicz_fiber_exact {A:Set ℕ}{Q B S R:Finset ℕ}(hR:R⊆B):
    orliczBandExact A Q (S∪R)↔R∈orliczBandFiber A Q B S:=by
  simp [orliczBandFiber,Finset.mem_powerset.mpr hR]

lemma orlicz_fiber_shadow {A:Set ℕ}{Q B S R:Finset ℕ}
    (hQB:Disjoint Q B)(hS:S⊆Q)(hR:R⊆B):
    orliczBandShadow A Q (S∪R)↔
      upperShadow (orliczBandFiber A Q B S) R:=by
  constructor
  · rintro ⟨T,hT,hE,hEQ⟩
    have hTQ:T∩Q=S:=hEQ.trans (split_inter_left hQB hS hR)
    have hTB:T∩B⊆R:=by
      intro p hp
      have hU: p∈S∪R:=hT (Finset.mem_inter.mp hp).1
      rcases Finset.mem_union.mp hU with h|h
      · exact (Finset.disjoint_left.mp hQB (hS h) (Finset.mem_inter.mp hp).2).elim
      · exact h
    have hTsplit:(T∩Q)∪(T∩B)=T:=by
      ext p
      constructor
      · intro h
        rcases Finset.mem_union.mp h with h|h <;> exact (Finset.mem_inter.mp h).1
      · intro h
        rcases Finset.mem_union.mp (hT h) with hs|hr
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨h,hS hs⟩)
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨h,hR hr⟩)
    rw [hTQ] at hTsplit
    refine ⟨T∩B,?_,hTB⟩
    apply (orlicz_fiber_exact (hTB.trans hR)).mp
    rw [hTsplit]
    exact hE
  · rintro ⟨T,hT,hTR⟩
    have hE:orliczBandExact A Q (S∪T):=
      (orlicz_fiber_exact (hTR.trans hR)).mpr hT
    refine ⟨S∪T,Finset.union_subset_union subset_rfl hTR,hE,?_⟩
    rw [split_inter_left hQB hS (hTR.trans hR),split_inter_left hQB hS hR]

lemma orlicz_split_prob {Q B:Finset ℕ}(hd:Disjoint Q B)
    (E:Finset ℕ→Prop):
    eventProb (Q∪B) reciprocalBernoulli E=
      sampleAvg Q reciprocalBernoulli (fun S=>
        eventProb B reciprocalBernoulli (fun R=>E (S∪R))) :=
  sampleAvg_disjoint_product _ _ _ hd _

/-- Lift the finite antichain point-tail estimate over an actual
old-prefix fiber; arbitrarily large r is permitted. -/
theorem orlicz_band_param {T r:ℕ}{A:Set ℕ}{Q P:Finset ℕ}
    (hA:PrimitiveSquarefree A)(hQP:Q⊆P)(hP:∀p∈P,p.Prime)
    (hnew:∀p∈P\Q,T<p)(hT:100≤T)(hr:8≤r):
    Real.sqrt (harmMass (P\Q))*eventProb P reciprocalBernoulli (orliczBandExact A Q)≤
      16*((r:ℝ)+3)*eventProb P reciprocalBernoulli (orliczBandShadow A Q)+
        Real.exp (-((r:ℝ)^2/16)):=by
  let B:=P\Q
  let u:=Real.sqrt (harmMass B)
  let C:ℝ:=16*((r:ℝ)+3)
  let e:ℝ:=Real.exp (-((r:ℝ)^2/16))
  have hd:Disjoint Q B:=by
    rw [Finset.disjoint_left]
    intro p hp hB
    exact (Finset.mem_sdiff.mp hB).2 hp
  have hU:Q∪B=P:=Finset.union_sdiff_of_subset hQP
  have hB:∀p∈B,p.Prime∧T<p:=fun p hp=>
    ⟨hP p (Finset.mem_sdiff.mp hp).1,hnew p hp⟩
  have hQ:∀p∈Q,p.Prime:=fun p hp=>hP p (hQP hp)
  have hEP:∀S⊆Q,eventProb B reciprocalBernoulli (fun R=>orliczBandExact A Q (S∪R))=
        eventProb B reciprocalBernoulli (fun R=>R∈orliczBandFiber A Q B S):=by
    intro S hS
    unfold eventProb
    apply sampleAvg_congr
    intro R hR
    change eventIndicator (orliczBandExact A Q (S∪R))=eventIndicator (R∈orliczBandFiber A Q B S)
    rw [orlicz_fiber_exact hR]
  have hSP:∀S⊆Q,eventProb B reciprocalBernoulli (fun R=>orliczBandShadow A Q (S∪R))=
        eventProb B reciprocalBernoulli (upperShadow (orliczBandFiber A Q B S)):=by
    intro S hS
    unfold eventProb
    apply sampleAvg_congr
    intro R hR
    change eventIndicator (orliczBandShadow A Q (S∪R))=eventIndicator (upperShadow (orliczBandFiber A Q B S) R)
    rw [orlicz_fiber_shadow hd hS hR]
  change u*eventProb P reciprocalBernoulli (orliczBandExact A Q)≤
    C*eventProb P reciprocalBernoulli (orliczBandShadow A Q)+e
  rw [←hU,orlicz_split_prob hd,orlicz_split_prob hd,←sampleAvg_smul,←sampleAvg_smul,
    ←sampleAvg_const Q reciprocalBernoulli e,←sampleAvg_add]
  apply sampleAvg_mono (fun p _=>reciprocalBernoulli_bounds p)
  intro S hS
  change u*eventProb B reciprocalBernoulli (fun R=>orliczBandExact A Q (S∪R))≤
    C*eventProb B reciprocalBernoulli (fun R=>orliczBandShadow A Q (S∪R))+e
  rw [hEP S hS,hSP S hS]
  exact orlicz_finite_shadow_param hT hB hr _
    (orlicz_fiber_antichain hA hd hS hQ (fun p hp=>(hB p hp).1))

#print axioms orlicz_band_param
end
end ESS1967
