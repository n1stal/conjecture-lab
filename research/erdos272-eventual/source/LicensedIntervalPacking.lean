/- Exact interval endpoint and token-pool cardinalities for the licensed
three-pool stability argument. Actual finite sets. -/
module
public import LicensedOrientation
public import ThreePoolSaturation

@[expose] public section
namespace Erdos272Licensed
open Finset Szabo272
open scoped BigOperators

def probeInterval (c m x z:ℕ):Finset ℕ:=Icc (c+1+x) (c+x+m+z)

def intervalParams (T:ℕ):Finset (ℕ×ℕ):=
  ((Icc 0 T) ×ˢ (Icc 0 T)).filter (fun p=>p.1+p.2≤T)

def intervalCandidates (N c m:ℕ):Finset (Finset ℕ):=
  (intervalParams (N-c-m)).image (fun p=>probeInterval c m p.1 p.2)

lemma mem_intervalParams {T:ℕ}{p:ℕ×ℕ}:p∈intervalParams T↔p.1+p.2≤T:=by
  simp only [intervalParams,Finset.mem_filter,Finset.mem_product,Finset.mem_Icc]
  constructor
  ·exact fun h=>h.2
  ·intro h
   exact ⟨⟨⟨Nat.zero_le _,by omega⟩,⟨Nat.zero_le _,by omega⟩⟩,h⟩

lemma probeInterval_card {c m x z:ℕ}(hm:1≤m):
    (probeInterval c m x z).card=m+z:=by
  rw [probeInterval,Nat.card_Icc]
  omega

lemma probeInterval_injective {c m:ℕ}(hm:1≤m):
    Function.Injective (fun p:ℕ×ℕ=>probeInterval c m p.1 p.2):=by
  intro p q h
  change probeInterval c m p.1 p.2 = probeInterval c m q.1 q.2 at h
  have hp0:c+1+p.1∈probeInterval c m p.1 p.2:=by
    exact Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩
  have hq0:c+1+q.1∈probeInterval c m q.1 q.2:=by
    exact Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩
  have hp1:=Finset.mem_Icc.mp (h ▸ hp0)
  have hq1:=Finset.mem_Icc.mp (h.symm ▸ hq0)
  have he:p.1=q.1:=by omega
  have hc:=congrArg Finset.card h
  simp only [probeInterval_card hm] at hc
  exact Prod.ext he (by omega)

/-- Injection from weak endpoint sums into two-element subsets. -/
lemma intervalParams_card_le (T:ℕ):
    (intervalParams T).card≤(T+2).choose 2:=by
  let f (p:ℕ×ℕ):Finset ℕ:={p.1,p.1+p.2+1}
  have hm:Set.MapsTo f (intervalParams T:Set (ℕ×ℕ))
      (((Icc 0 (T+1)).powersetCard 2):Set (Finset ℕ)):=by
    intro p hp
    have h:=mem_intervalParams.mp hp
    apply Finset.mem_powersetCard.mpr
    refine ⟨?_,?_⟩
    ·intro x hx
     have hx':x=p.1 ∨ x=p.1+p.2+1:=by simpa [f] using hx
     rcases hx' with rfl|rfl
     ·exact Finset.mem_Icc.mpr ⟨Nat.zero_le _,by omega⟩
     ·exact Finset.mem_Icc.mpr ⟨Nat.zero_le _,by omega⟩
    ·change ({p.1,p.1+p.2+1}:Finset ℕ).card=2
     have hne:p.1≠p.1+p.2+1:=by omega
     rw [Finset.card_insert_of_notMem (by simpa using hne),Finset.card_singleton]
  have hi:Set.InjOn f (intervalParams T:Set (ℕ×ℕ)):=by
    intro p hp q hq he
    have hp0:p.1∈f p:=by simp [f]
    have hp1:p.1+p.2+1∈f p:=by simp [f]
    have hq0:q.1∈f q:=by simp [f]
    have hq1:q.1+q.2+1∈f q:=by simp [f]
    rw [he] at hp0 hp1
    rw [←he] at hq0 hq1
    have h1:p.1=q.1 ∨ p.1=q.1+q.2+1:=by simpa [f] using hp0
    have h2:q.1=p.1 ∨ q.1=p.1+p.2+1:=by simpa [f] using hq0
    have h3:p.1+p.2+1=q.1 ∨ p.1+p.2+1=q.1+q.2+1:=by simpa [f] using hp1
    have he1:p.1=q.1:=by omega
    have he2:p.2=q.2:=by omega
    exact Prod.ext he1 he2
  have h:=Finset.card_le_card_of_injOn f hm hi
  simpa [Finset.card_powersetCard,Nat.card_Icc] using h

private lemma twice_choose_two (a:ℕ):2*a.choose 2=a*(a-1):=by
  rw [Nat.choose_two_right]
  exact Nat.mul_div_cancel' (Nat.even_mul_pred_self a).two_dvd

lemma intervalCandidates_card_upper {N c m:ℕ}(hN:2≤N)(hcm:c+m≤N):
    ((intervalCandidates N c m).card:ℝ)≤
      ((N:ℝ)-(m:ℝ))^2/2+2*(N:ℝ):=by
  let T:=N-c-m
  have hcard:(intervalCandidates N c m).card≤(T+2).choose 2:=
    Finset.card_image_le.trans (intervalParams_card_le T)
  have hchoose:2*((T+2).choose 2:ℝ)=((T:ℝ)+2)*((T:ℝ)+1):=by
    have hNat:2*(T+2).choose 2=(T+2)*(T+1):=by
      rw [twice_choose_two]
      congr 1
    exact_mod_cast hNat
  have hcardR:((intervalCandidates N c m).card:ℝ)≤((T+2).choose 2:ℝ):=by exact_mod_cast hcard
  have hmN:m≤N:=by omega
  have ht: (T:ℝ)≤(N:ℝ)-(m:ℝ):=by
    have hT:T≤N-m:=by dsimp [T];omega
    rw [←Nat.cast_sub hmN]
    exact_mod_cast hT
  have ht2:(T:ℝ)^2≤((N:ℝ)-(m:ℝ))^2:=pow_le_pow_left₀ (by positivity) ht 2
  have hN2:(2:ℝ)≤(N:ℝ):=by exact_mod_cast hN
  have hm0:0≤(m:ℝ):=by positivity
  nlinarith only [hchoose,hcardR,ht,ht2,hN2,hm0]

lemma MixedFamilies.unit_subset_candidates {N:ℕ}(D:MixedFamilies N)
    (hright:∀A∈D.unitAway,A⊆Icc (D.center+1) N)
    (m:ℕ)(hm:1≤m)(hmin:∀A∈D.unitAway,m≤A.card):
    D.unitAway⊆intervalCandidates N D.center m:=by
  intro A hA
  obtain ⟨a,b,hab,hAeq⟩:=D.unit_is_interval hA
  have haA:a∈A:=by rw [hAeq];exact Finset.mem_Icc.mpr ⟨le_rfl,hab⟩
  have hbA:b∈A:=by rw [hAeq];exact Finset.mem_Icc.mpr ⟨hab,le_rfl⟩
  have ha:= (Finset.mem_Icc.mp (hright A hA haA)).1
  have hb:= (Finset.mem_Icc.mp (hright A hA hbA)).2
  have hlen:A.card=b+1-a:=by rw [hAeq,Nat.card_Icc]
  have hml:=hmin A hA
  let x:=a-(D.center+1)
  let z:=A.card-m
  have hparam:(x,z)∈intervalParams (N-D.center-m):=by
    apply mem_intervalParams.mpr
    dsimp [x,z]
    omega
  apply Finset.mem_image.mpr
  refine ⟨(x,z),hparam,?_⟩
  unfold probeInterval
  have h1:D.center+1+x=a:=by dsimp [x];omega
  have h2:D.center+x+m+z=b:=by dsimp [x,z];omega
  rw [h1,h2,←hAeq]

lemma MixedFamilies.unit_card_upper {N:ℕ}(D:MixedFamilies N)
    (hN:2≤N)(hright:∀A∈D.unitAway,A⊆Icc (D.center+1) N)
    (m:ℕ)(hm:1≤m)(hmin:∀A∈D.unitAway,m≤A.card)(hcm:D.center+m≤N):
    (D.unitAway.card:ℝ)≤((N:ℝ)-(m:ℝ))^2/2+2*(N:ℝ):=by
  have hcard:=Finset.card_le_card (D.unit_subset_candidates hright m hm hmin)
  exact (by exact_mod_cast hcard:
    (D.unitAway.card:ℝ)≤((intervalCandidates N D.center m).card:ℝ)).trans
      (intervalCandidates_card_upper hN hcm)

lemma select_interval_box {N c m w x0:ℕ}{J:Finset (Finset ℕ)}
    (hm:1≤m)(hx:x0+2*w≤N-c-m)
    (hmissing:((intervalCandidates N c m)\J).card<w*w):
    ∃x z:ℕ,x0≤x ∧ x<x0+w ∧ z<w ∧ probeInterval c m x z∈J:=by
  classical
  let box:Finset (ℕ×ℕ):=(range w) ×ˢ (range w)
  let f(p:ℕ×ℕ):Finset ℕ:=probeInterval c m (x0+p.1) p.2
  have hf:Function.Injective f:=by
    intro p q h
    have he:(x0+p.1,p.2)=(x0+q.1,q.2):=probeInterval_injective hm h
    have h1:=congrArg Prod.fst he
    have h2:=congrArg Prod.snd he
    dsimp at h1 h2
    exact Prod.ext (by omega) h2
  have hcard:(box.image f).card=w*w:=by
    rw [Finset.card_image_of_injective _ hf]
    simp [box]
  by_contra hno
  have hsub:box.image f⊆intervalCandidates N c m\J:=by
    intro B hB
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hB
    have hp':=Finset.mem_product.mp hp
    have hp1:=Finset.mem_range.mp hp'.1
    have hp2:=Finset.mem_range.mp hp'.2
    refine Finset.mem_sdiff.mpr ⟨?_,?_⟩
    ·apply Finset.mem_image.mpr
     refine ⟨(x0+p.1,p.2),mem_intervalParams.mpr (by omega),rfl⟩
    ·intro hj
     exact hno ⟨x0+p.1,p.2,by omega,by omega,hp2,hj⟩
  have hh:=Finset.card_le_card hsub
  omega

/-- The actual licensed intrinsic witness sets are disjoint. -/
lemma MixedFamilies.pairwise_witness {N:ℕ}(D:MixedFamilies N):
    (D.crooked:Set (Finset ℕ)).PairwiseDisjoint (Qs D.center):=by
  intro S hS T hT hne
  exact W6 D.admissible
    (Finset.mem_union_left _ (Finset.mem_union_left _ hS))
    (Finset.mem_union_left _ (Finset.mem_union_left _ hT))
    hne (D.crooked_spec T hT).2

lemma MixedFamilies.away_erase_sub {N:ℕ}(D:MixedFamilies N){B:Finset ℕ}(hB:B∈D.awayAP):
    B⊆(Icc 1 N).erase D.center:=by
  intro x hx
  exact Finset.mem_erase.mpr ⟨by intro he;exact (D.away_spec B hB).2.2 (he ▸ hx),D.subAway B hB hx⟩

lemma MixedFamilies.crooked_away_hit {N:ℕ}(D:MixedFamilies N){B:Finset ℕ}(hB:B∈D.awayAP):
    ∀S∈D.crooked,(S∩B).Nonempty:=by
  intro S hS
  have hne:S≠B:=by intro he;exact (D.away_spec B hB).2.2 (he ▸ (D.crooked_spec S hS).2)
  exact Qe D.admissible (Finset.mem_union_left _ (Finset.mem_union_left _ hS))
    (Finset.mem_union_right _ hB) hne

lemma MixedFamilies.crooked_sub_admissible {N:ℕ}(D:MixedFamilies N):
    Erdos272.IsArithInterSet N D.crooked:=
  actual_admissible_subfamily D.admissible
    (Finset.subset_union_left.trans Finset.subset_union_left)

lemma MixedFamilies.crooked_hit_count {N:ℕ}(D:MixedFamilies N)(hN:1≤N)
    {B:Finset ℕ}(hB:B∈D.awayAP):
    (D.crooked.card:ℝ)≤(B.card:ℝ)*(N:ℝ)-(B.card:ℝ)^2/2+
      8*(512:ℝ)^6*(N:ℝ)^((7:ℝ)/5):=
  Q6 N D.center hN D.center_mem D.crooked B D.crooked_sub_admissible
    (fun S hS=>(D.crooked_spec S hS).1) (fun S hS=>(D.crooked_spec S hS).2)
    (D.away_erase_sub hB) (D.crooked_away_hit hB)

lemma MixedFamilies.poolMiss_eq {N:ℕ}(D:MixedFamilies N)(B:Finset ℕ):
    Erdos272Eventual.poolMiss D.crooked (Qs D.center) (Qj N D.center B)=
      D.crooked\Qa D.center B D.crooked:=by
  classical
  ext S
  rw [Erdos272Eventual.poolMiss,Finset.mem_filter,Finset.mem_sdiff,Qp]
  constructor
  ·rintro ⟨hS,hzero⟩
   refine ⟨hS,?_⟩
   rintro ⟨_,e,he,heB⟩
   have he':e∈Qj N D.center B:=Finset.mem_filter.mpr
     ⟨Wd (D.subCrooked S hS) he,heB⟩
   have hn:(Qs D.center S∩Qj N D.center B).Nonempty:=⟨e,Finset.mem_inter.mpr ⟨he,he'⟩⟩
   have :=Finset.card_pos.mpr hn
   omega
  ·rintro ⟨hS,hno⟩
   refine ⟨hS,?_⟩
   apply Finset.card_eq_zero.mpr
   apply Finset.eq_empty_iff_forall_notMem.mpr
   intro e he
   have he' := Finset.mem_inter.mp he
   exact hno ⟨hS,e,he'.1,(Finset.mem_filter.mp he'.2).2⟩

lemma MixedFamilies.pool_miss_bound {N:ℕ}(D:MixedFamilies N)(hN:1≤N)
    {B:Finset ℕ}(hB:B∈D.awayAP):
    ((Erdos272Eventual.poolMiss D.crooked (Qs D.center) (Qj N D.center B)).card:ℝ)≤
      8*(512:ℝ)^6*(N:ℝ)^((7:ℝ)/5):=by
  rw [D.poolMiss_eq]
  exact Qw N D.center hN D.crooked B D.crooked_sub_admissible
    (fun S hS=>(D.crooked_spec S hS).1) (fun S hS=>(D.crooked_spec S hS).2)
    (D.away_erase_sub hB) (D.crooked_away_hit hB)

#print axioms intervalCandidates_card_upper
#print axioms select_interval_box
#print axioms MixedFamilies.pool_miss_bound
end Erdos272Licensed
