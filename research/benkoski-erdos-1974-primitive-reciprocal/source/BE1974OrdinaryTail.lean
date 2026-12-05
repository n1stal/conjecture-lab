module
public import BE1974OrdinaryHigh
public import BE1974OrdinaryLow
public import BE1974OrdinaryMertensPools
public import BE1974OrdinaryDrawsRepeat

@[expose] public section
namespace BenkoskiErdos1974
open Finset
open scoped Classical BigOperators

lemma all_pool_prime {T t p : ℕ} (hp : p∈earlyPool T t ∪ latePool t) : Nat.Prime p := by
  rcases mem_union.mp hp with h|h
  · exact earlyPool_prime h
  · exact latePool_prime h

lemma all_pool_le {T t p : ℕ} (hp : p∈earlyPool T t ∪ latePool t) :
    p ≤ ordinaryUpper t := by
  rcases mem_union.mp hp with h|h
  · exact earlyPool_le h
  · exact latePool_le h

lemma all_pool_gt {T t p : ℕ} (hT : T < ordinaryLower t)
    (hp : p∈earlyPool T t ∪ latePool t) : T < p := by
  rcases mem_union.mp hp with h|h
  · exact earlyPool_gt h
  · exact hT.trans (latePool_gt h)

lemma no_repeat_probability {T t : ℕ} (hT : 1000≤T) (ht : 0<t)
    (hz : T<ordinaryLower t)
    (hL : (622:ℝ)*(t:ℝ)≤harmMass (earlyPool T t))
    (hR : (69:ℝ)*(t:ℝ)≤harmMass (latePool t)) :
    (9/10:ℝ) < pairProb (earlyPool T t) (latePool t) (622*t) (383*t)
      (fun f g=>Function.Injective f ∧ Function.Injective g) := by
  let P := earlyPool T t
  let Q := latePool t
  let h1 := harmMass P
  let h2 := harmMass Q
  let z := ordinaryLower t
  have htR : (0:ℝ)<t := by exact_mod_cast ht
  have hh1 : 0<h1 := (by positivity : 0<(622:ℝ)*(t:ℝ)).trans_le hL
  have hh2 : 0<h2 := (by positivity : 0<(69:ℝ)*(t:ℝ)).trans_le hR
  have htail1 := square_inverse_sum_tail T (by omega : 0<T) P
    (fun p hp=>earlyPool_gt hp)
  have htail2 := square_inverse_sum_tail z (ordinaryLower_pos t) Q
    (fun p hp=>latePool_gt hp)
  have hRatio1 : ((622*t:ℕ):ℝ)/h1≤1 := by
    apply (div_le_one hh1).2
    push_cast
    exact hL
  have hRatio2 : ((383*t:ℕ):ℝ)/h2≤6 := by
    apply (div_le_iff₀ hh2).2
    push_cast
    nlinarith
  have hSq1 : ((622*t:ℕ):ℝ)^2/h1^2≤1 := by
    rw [←div_pow]
    simpa using pow_le_pow_left₀ (by positivity : 0≤((622*t:ℕ):ℝ)/h1)
      hRatio1 2
  have hSq2 : ((383*t:ℕ):ℝ)^2/h2^2≤36 := by
    rw [←div_pow]
    calc
      _ ≤ (6:ℝ)^2 := pow_le_pow_left₀
        (by positivity : 0≤((383*t:ℕ):ℝ)/h2) hRatio2 2
      _ = 36 := by norm_num
  have hT1 : (T:ℝ)⁻¹≤1/1000 := by
    rw [←one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hT)
  have hT2 : (z:ℝ)⁻¹≤1/1000 := by
    rw [←one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (show 1000≤z by omega))
  have hprob := pairProb_no_repeat_lower P Q (622*t) (383*t) hh1 hh2
  have hbound :
      1-pairProb P Q (622*t) (383*t)
        (fun f g=>Function.Injective f ∧ Function.Injective g)≤37/1000 := calc
    _ ≤ ((622*t:ℕ):ℝ)^2/h1^2*(∑p∈P,((p:ℝ)⁻¹)^2)+
        ((383*t:ℕ):ℝ)^2/h2^2*(∑p∈Q,((p:ℝ)⁻¹)^2) := hprob
    _ ≤ 1*(T:ℝ)⁻¹+36*(z:ℝ)⁻¹ := by
      apply add_le_add
      · exact mul_le_mul hSq1 (by simpa only [inv_pow] using htail1)
          (by positivity) (by norm_num)
      · exact mul_le_mul hSq2 (by simpa only [inv_pow] using htail2)
          (by positivity) (by norm_num)
    _ ≤ _ := by linarith
  linarith

/-- Every distinct outcome has either a large/early primitive witness,
or a small primitive witness at one of its actual late slots. -/
lemma ordinary_outcome_cover {T t : ℕ} (ht : 3≤t)
    {f : Fin (622*t) → ℕ} {g : Fin (383*t) → ℕ}
    (hf : f∈drawSupport (earlyPool T t) (622*t))
    (hg : g∈drawSupport (latePool t) (383*t))
    (hfinj : Function.Injective f) (hginj : Function.Injective g) :
    (∃ S∈highWitnessSets T t,S⊆pickedSet f g) ∨
      ∃ v∈lowIndices t,LowWitnessEvent t v f g := by
  classical
  let P := earlyPool T t
  let Q := latePool t
  have hfP : ∀i,f i∈P := mem_drawSupport.mp hf
  have hgQ : ∀i,g i∈Q := mem_drawSupport.mp hg
  have hD : Disjoint P Q := ordinaryPools_disjoint T t
  have hslot := slotVal_injective hfP hgQ hD hfinj hginj
  let S := pickedSet f g
  have hsSub : S⊆P∪Q := pickedSet_subset hfP hgQ
  have hsPrime : ∀p∈S,Nat.Prime p := fun p hp=>all_pool_prime (hsSub hp)
  have hsLe : ∀p∈S,p≤ordinaryUpper t := fun p hp=>all_pool_le (hsSub hp)
  have hsCard : S.card=1005*t := by
    change (pickedSet f g).card=1005*t
    rw [pickedSet_card hslot]
    omega
  have hbad := ordinary_bad_product ht S hsCard hsPrime hsLe
  obtain ⟨u,huD,huB⟩ := exists_primitive_dvd (primeProd_pos hsPrime) hbad
  have huSF := (primeProd_squarefree S hsPrime).squarefree_of_dvd huD
  let R := u.primeFactors
  have hRSub : R⊆S := (squarefree_dvd_primeProd_iff hsPrime huSF).mp huD
  have hRp : (∏p∈R,p)=u := Nat.prod_primeFactors_of_squarefree huSF
  have hRbad : PrimitiveBad (∏p∈R,p) := by rw [hRp]; exact huB
  by_cases hG : R∩Q=∅ ∨ 888*t≤R.card
  · left
    exact ⟨R,mem_highWitnessSets.mpr ⟨hRSub.trans hsSub,hRbad,hG⟩,hRSub⟩
  · right
    have hn := not_or.mp hG
    have hLate : (R∩Q).Nonempty := Finset.nonempty_iff_ne_empty.mpr hn.1
    have hSm : R.card<888*t := by omega
    obtain ⟨i,hi⟩ := witnessSlots_late hfP hgQ hD hRSub hLate
    let I := witnessSlots f g R
    refine ⟨(I,i),?_,?_⟩
    · exact mem_product.mpr ⟨mem_powerset.mpr (subset_univ _),mem_univ _⟩
    · refine ⟨hfinj,hginj,hi,?_,?_⟩
      · rwa [witnessSlots_card hRSub hslot]
      · change PrimitiveBad (∏j∈I,slotVal f g j)
        rw [witnessSlots_prod hRSub hslot]
        exact hRbad

/-- The literal finite positive reciprocal mass beyond every prime cutoff.
The actual witnesses are squarefree primitive bad integers, not proxies. -/
theorem ordinary_rough_tail (T : ℕ) :
    ∃ U : Finset ℕ,
      (∀ u∈U, SquarefreeBad u ∧ ∀p∈u.primeFactors,T<p) ∧
        (1/2:ℝ)<∑u∈U,(u:ℝ)⁻¹ := by
  classical
  let T' := max T 1000
  obtain ⟨t0,hpool⟩ := ordinary_pool_bounds T'
  let t := max t0 3
  have ht : 3≤t := le_max_right _ _
  obtain ⟨ht1,hz,hLnat,hRnat,hUnat⟩ := hpool t (le_max_left _ _)
  have htR : 0<t := by omega
  let P := earlyPool T' t
  let Q := latePool t
  have hL : (622:ℝ)*(t:ℝ)≤harmMass P := by exact_mod_cast hLnat
  have hR : (69:ℝ)*(t:ℝ)≤harmMass Q := by exact_mod_cast hRnat
  have hU : harmMass P+harmMass Q≤(695:ℝ)*(t:ℝ) := by exact_mod_cast hUnat
  have htReal : (0:ℝ)<t := by exact_mod_cast htR
  have h1 : 0<harmMass P := (by positivity : 0<(622:ℝ)*(t:ℝ)).trans_le hL
  have h2 : 0<harmMass Q := (by positivity : 0<(69:ℝ)*(t:ℝ)).trans_le hR
  let E := fun (f:Fin (622*t)→ℕ) (g:Fin (383*t)→ℕ) =>
    Function.Injective f ∧ Function.Injective g
  let H := fun (f:Fin (622*t)→ℕ) (g:Fin (383*t)→ℕ) =>
    ∃ S∈highWitnessSets T' t,S⊆pickedSet f g
  let L := fun (f:Fin (622*t)→ℕ) (g:Fin (383*t)→ℕ) =>
    ∃ v∈lowIndices t,LowWitnessEvent t v f g
  have hE : (9/10:ℝ)<pairProb P Q (622*t) (383*t) E :=
    no_repeat_probability (le_max_right _ _) htR hz hL hR
  have hC : pairProb P Q (622*t) (383*t) E ≤
      pairProb P Q (622*t) (383*t) (fun f g=>H f g ∨ L f g) := by
    apply pairProb_mono h1 h2
    intro f hf g hg he
    exact ordinary_outcome_cover ht hf hg he.1 he.2
  have hOr := pairProb_or_le P Q (622*t) (383*t) h1 h2 H L
  have hHigh : pairProb P Q (622*t) (383*t) H ≤
      ∑ S∈highWitnessSets T' t,((∏p∈S,p:ℕ):ℝ)⁻¹ :=
    high_witness_union_probability htR hL hR hU
  have hLow : pairProb P Q (622*t) (383*t) L ≤1/100 :=
    low_witness_union_probability ht h1 hR
  have hMass : (1/2:ℝ)<∑ S∈highWitnessSets T' t,((∏p∈S,p:ℕ):ℝ)⁻¹ := by
    linarith
  let prodMap := fun S : Finset ℕ => ∏p∈S,p
  let U := (highWitnessSets T' t).image prodMap
  have hPrime (S : Finset ℕ) (hS : S∈highWitnessSets T' t) :
      ∀p∈S,Nat.Prime p := by
    intro p hp
    exact all_pool_prime ((mem_highWitnessSets.mp hS).1 hp)
  refine ⟨U,?_,?_⟩
  · intro u hu
    obtain ⟨S,hS,rfl⟩ := mem_image.mp hu
    have hSprime := hPrime S hS
    have hSbad := (mem_highWitnessSets.mp hS).2.1
    refine ⟨⟨primeProd_squarefree S hSprime,hSbad⟩,?_⟩
    rw [Nat.primeFactors_prod hSprime]
    intro p hp
    exact (le_max_left T 1000).trans_lt
      (all_pool_gt hz ((mem_highWitnessSets.mp hS).1 hp))
  · have hinj : Set.InjOn prodMap (↑(highWitnessSets T' t) : Set (Finset ℕ)) := by
      intro S hS S' hS' he
      have h := congrArg Nat.primeFactors he
      change (∏p∈S,p).primeFactors=(∏p∈S',p).primeFactors at h
      rwa [Nat.primeFactors_prod (hPrime S hS),Nat.primeFactors_prod (hPrime S' hS')] at h
    unfold U
    rw [Finset.sum_image hinj]
    exact hMass

end BenkoskiErdos1974
