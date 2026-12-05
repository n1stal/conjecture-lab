module
public import ESWeakP7Slab

@[expose] public section
noncomputable section
namespace ErdosSos1986.P7
open Finset
open scoped Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000

def bandIndex {m:ℕ} (J:ℕ) (v:Vertex m) : ℕ := (level v/J).log2

def bandStart (J t:ℕ):ℕ:=2^t*J

lemma band_mem_slab {m J:ℕ} {v:Vertex m} (hJ:0<J)(hv:J≤level v):
    v∈slab m (bandStart J (bandIndex J v)) := by
  apply mem_slab.mpr
  exact dyadicBand hJ hv

lemma bandStart_ge {J t:ℕ}:J≤bandStart J t := by
  unfold bandStart
  have h:1≤2^t:=Nat.one_le_pow _ _ (by decide)
  simpa using Nat.mul_le_mul_right J h

lemma band_noedge {m J:ℕ} {G:Finset (Finset (Vertex m))}
    (hG:Good m G)(hJ:0<J){u v:Vertex m}(hu:J≤level u)(hv:J≤level v)
    (hpar:bandIndex J u%2=bandIndex J v%2)(hne:bandIndex J u≠bandIndex J v):
    ({u,v}:Finset (Vertex m))∉G := by
  have hlocal:=hG.2.1
  have hp (x y:Vertex m) (hx:J≤level x)(hy:J≤level y)
      (ht:bandIndex J x+2≤bandIndex J y):({x,y}:Finset (Vertex m))∉G:=by
    have hx':=mem_slab.mp (band_mem_slab hJ hx)
    have hy':=mem_slab.mp (band_mem_slab hJ hy)
    have hpow:2^(bandIndex J x+2)≤2^(bandIndex J y):=Nat.pow_le_pow_right (by decide) ht
    have hcomp:4*bandStart J (bandIndex J x)≤bandStart J (bandIndex J y):=by
      unfold bandStart
      rw [pow_add] at hpow
      have hh:=Nat.mul_le_mul_right J hpow
      norm_num at hh
      nlinarith only [hh]
    have hlt:2*level x<level y:=by omega
    exact hlocal x y (by omega) hlt
  rcases lt_or_gt_of_ne hne with h|h
  · exact hp u v hu hv (by omega)
  · simpa [pair_comm] using hp v u hv hu (by omega)

lemma sum_sq_le_sq_sum {α:Type*} [DecidableEq α] (T:Finset α)(f:α→ℕ):
    (∑t∈T,(f t)^2)≤(∑t∈T,f t)^2 := by
  classical
  induction T using Finset.induction_on with
  | empty=>simp
  | insert t T ht ih =>
    rw [sum_insert ht,sum_insert ht]
    nlinarith [ih,Nat.zero_le (f t*(∑u∈T,f u))]

/-- A parity collection of dyadic slabs can be handled as a disjoint
union; the graph locality, not a relaxation, guarantees independence. -/
lemma parity_bands_independent {m J:ℕ} {G:Finset (Finset (Vertex m))}
    (hG:Good m G)(hJ:firstLevel≤J)
    (A:Finset (Vertex m))(hA:∀v∈A,J≤level v)
    (r:ℕ)(hpar:∀v∈A,bandIndex J v%2=r)
    (hsize:A.card≤2^16*slabUnit J):
    ∃ I⊆A,Independent G I ∧ A.card≤slabConstant^2*I.card^2 := by
  classical
  let T:=A.image (bandIndex J)
  let fiber (t:ℕ):=A.filter (fun v=>bandIndex J v=t)
  have hJpos:0<J:=by unfold firstLevel at hJ;omega
  have hchoose (t:T):∃ I⊆fiber t.val,Independent G I∧(fiber t.val).card≤slabConstant^2*I.card^2:=by
    apply slab_independent hG (hJ.trans bandStart_ge) (L:=bandStart J t.val)
    · intro v hv
      have hh:=mem_filter.mp hv
      have hm:=band_mem_slab hJpos (hA v hh.1)
      rw [hh.2] at hm
      exact hm
    · have hf:(fiber t.val).card≤A.card:=card_le_card (filter_subset _ _)
      have hL:slabUnit J≤slabUnit (bandStart J t.val):=by
        unfold slabUnit
        exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 16 bandStart_ge)
      exact hf.trans (hsize.trans (Nat.mul_le_mul_left _ hL))
  let pick (t:T):=Classical.choose (hchoose t)
  have hp (t:T):pick t⊆fiber t.val∧Independent G (pick t)∧(fiber t.val).card≤slabConstant^2*(pick t).card^2:=
    Classical.choose_spec (hchoose t)
  let I:=T.attach.biUnion pick
  have hIA:I⊆A:=by
    intro v hv
    obtain ⟨t,ht,hvt⟩:=mem_biUnion.mp hv
    exact (mem_filter.mp ((hp t).1 hvt)).1
  have hIdis:(T.attach:Set T).PairwiseDisjoint pick:=by
    intro x hx y hy hxy
    apply disjoint_left.mpr
    intro v hvx hvy
    have ha:bandIndex J v=x.val:=(mem_filter.mp ((hp x).1 hvx)).2
    have hb:bandIndex J v=y.val:=(mem_filter.mp ((hp y).1 hvy)).2
    exact hxy (Subtype.ext (ha.symm.trans hb))
  have hIc:I.card=∑t∈T.attach,(pick t).card:=card_biUnion hIdis
  have hInd:Independent G I:=by
    apply (independent_pairs hG.1).mpr
    intro u hu v hv hne he
    obtain ⟨a,ha,hua⟩:=mem_biUnion.mp hu
    obtain ⟨b,hb,hvb⟩:=mem_biUnion.mp hv
    by_cases hab:a=b
    · subst b
      exact (independent_pairs hG.1).mp (hp a).2.1 u hua v hvb hne he
    · have htf:bandIndex J u≠bandIndex J v:=by
        have h1:bandIndex J u=a.val:=(mem_filter.mp ((hp a).1 hua)).2
        have h2:bandIndex J v=b.val:=(mem_filter.mp ((hp b).1 hvb)).2
        exact fun h=>hab (Subtype.ext (h1.symm.trans (h.trans h2)))
      exact band_noedge hG hJpos (hA u (hIA hu)) (hA v (hIA hv))
        ((hpar u (hIA hu)).trans (hpar v (hIA hv)).symm) htf he
  refine ⟨I,hIA,hInd,?_⟩
  have hAcard:A.card=∑t∈T.attach,(fiber t.val).card:=by
    calc
      _=∑t∈T,(fiber t).card:=card_eq_sum_card_image (bandIndex J) A
      _=_:=(sum_attach T (fun t:ℕ=>(fiber t).card)).symm
  calc
    A.card=∑t∈T.attach,(fiber t.val).card:=hAcard
    _≤∑t∈T.attach,slabConstant^2*(pick t).card^2:=sum_le_sum fun t _=>(hp t).2.2
    _=slabConstant^2*(∑t∈T.attach,(pick t).card^2):=by rw [mul_sum]
    _≤slabConstant^2*(∑t∈T.attach,(pick t).card)^2:=Nat.mul_le_mul_left _ (sum_sq_le_sq_sum _ _)
    _=_:=by rw [hIc]

def heredConstant : ℕ := 2^(8*firstLevel)+2*slabConstant

/-- A single positive absolute hereditary bound on the full graph,
including every induced subset below the first slab scale. -/
theorem good_hereditary {m:ℕ} {G:Finset (Finset (Vertex m))}
    (hG:Good m G) : HeredSqrt heredConstant G := by
  classical
  intro S
  by_cases hs0:S.Nonempty
  · let k:=S.card
    have hk:0<k:=card_pos.mpr hs0
    by_cases hs:k≤slabUnit firstLevel
    · obtain ⟨v,hv⟩:=hs0
      refine ⟨{v},singleton_subset_iff.mpr hv,independent_single hG.1 v,?_⟩
      have hpow:slabUnit firstLevel=(2^(8*firstLevel))^2:=by
        unfold slabUnit
        rw [←pow_mul]
        ring
      have hh:2^(8*firstLevel)≤heredConstant:=by unfold heredConstant;exact Nat.le_add_right _ _
      rw [card_singleton,one_pow,mul_one]
      exact hs.trans (by rw [hpow];exact Nat.pow_le_pow_left hh 2)
    · let J:=Nat.log (2^16) k
      have hJ:firstLevel≤J:=by
        apply (Nat.le_log_iff_pow_le (by decide:1<2^16) hk.ne').mpr
        have hpow:(2^16)^firstLevel=slabUnit firstLevel:=by unfold slabUnit;rw [←pow_mul]
        rw [hpow]
        exact (lt_of_not_ge hs).le
      have hJpos:0<J:=by unfold firstLevel at hJ;omega
      have hlow:slabUnit J≤k:=by
        unfold slabUnit
        rw [pow_mul]
        exact Nat.pow_log_le_self (2^16) hk.ne'
      have hhigh:k<2^16*slabUnit J:=by
        have hh:=Nat.lt_pow_succ_log_self (b:=2^16) (by decide) k
        unfold slabUnit
        rw [pow_mul]
        change k<(2^16)^(J+1) at hh
        simpa [pow_succ,Nat.mul_comm] using hh
      let A:=S.filter (fun v=>J≤level v)
      let C:=S.filter (fun v=>level v<J)
      have hC:C⊆lowLevels m J:=by
        intro v hv
        exact mem_prefix.mpr (mem_filter.mp hv).2
      have hcard:A.card+C.card=S.card:=by
        have hh:=card_filter_add_card_filter_not (s:=S) (fun v=>J≤level v)
        simpa [A,C,not_le] using hh
      have hCcard:3*C.card≤k:=
        (Nat.mul_le_mul_left _ (card_le_card hC)).trans ((prefix_card3 m J hJpos).trans hlow)
      have hAcard:2*k≤3*A.card:=by dsimp [k] at *;omega
      let P:=A.filter (fun v=>bandIndex J v%2=0)
      let R:=A.filter (fun v=>bandIndex J v%2≠0)
      have hPR:P.card+R.card=A.card:=card_filter_add_card_filter_not (s:=A) (fun v=>bandIndex J v%2=0)
      have hpick:∃ B⊆A, A.card≤2*B.card∧∃ r:ℕ,∀v∈B,bandIndex J v%2=r:=by
        by_cases h:P.card≤R.card
        · refine ⟨R,filter_subset _ _,by omega,1,?_⟩
          intro v hv
          have hh:bandIndex J v%2≠0:=(mem_filter.mp hv).2
          have hz:=Nat.mod_lt (bandIndex J v) (by decide:0<2)
          omega
        · refine ⟨P,filter_subset _ _,by omega,0,?_⟩
          intro v hv
          exact (mem_filter.mp hv).2
      obtain ⟨B,hBA,hBcard,r,hr⟩:=hpick
      have hAS:A⊆S:=filter_subset _ _
      have hBS:B⊆S:=hBA.trans hAS
      have hBQ:B.card≤2^16*slabUnit J:=(card_le_card hBS).trans hhigh.le
      obtain ⟨I,hIB,hI,hIc⟩:=parity_bands_independent hG hJ B
        (fun v hv=>(mem_filter.mp (hBA hv)).2) r hr hBQ
      have hBtotal:k≤3*B.card:=by omega
      refine ⟨I,hIB.trans hBS,hI,?_⟩
      have hconst:3*slabConstant^2≤heredConstant^2:=by
        have h:2*slabConstant≤heredConstant:=by unfold heredConstant;exact Nat.le_add_left _ _
        have hp:=Nat.pow_le_pow_left h 2
        nlinarith
      calc
        S.card=k:=rfl
        _≤3*B.card:=hBtotal
        _≤3*(slabConstant^2*I.card^2):=Nat.mul_le_mul_left _ hIc
        _≤_:=by simpa [mul_assoc] using Nat.mul_le_mul_right (I.card^2) hconst
  · have he:S=∅:=not_nonempty_iff_eq_empty.mp hs0
    subst S
    refine ⟨∅,empty_subset _,?_,by simp⟩
    intro E hE hsub
    have hh:=card_le_card hsub
    rw [hG.1 E hE,card_empty] at hh
    omega

/-- Number of geometric bands needed for all m levels, padded upward
to a single simple binary-log expression. -/
def weightAllowance (m:ℕ):ℚ := 512*((firstLevel+m).log2+1:ℕ)

theorem good_weight_bound {m:ℕ} {G:Finset (Finset (Vertex m))}
    (hG:Good m G) {I:Finset (Vertex m)} (hI:Independent G I) :
    weightSum I≤weightAllowance m := by
  classical
  let T:=I.image (bandIndex firstLevel)
  let fiber (t:ℕ):=I.filter (fun v=>bandIndex firstLevel v=t)
  have hL:0<firstLevel:=by unfold firstLevel;decide
  have hcard:T.card≤(firstLevel+m).log2+1:=by
    have hsub:T⊆range ((firstLevel+m).log2+1):=by
      intro t ht
      obtain ⟨v,hv,rfl⟩:=mem_image.mp ht
      have hdiv:level v/firstLevel≤firstLevel+m:=(Nat.div_le_self _ _).trans (level_lt v).le
      have hlog: (level v/firstLevel).log2≤(firstLevel+m).log2:=by
        rw [Nat.log2_eq_log_two,Nat.log2_eq_log_two]
        exact Nat.log_mono_right hdiv
      exact mem_range.mpr (by dsimp [bandIndex];omega)
    simpa using card_le_card hsub
  have hf (t:ℕ)(ht:t∈T):weightSum (fiber t)≤512:=by
    have hsub:fiber t⊆slab m (bandStart firstLevel t):=by
      intro v hv
      have hh:=mem_filter.mp hv
      have hm:=band_mem_slab hL (level_ge v)
      rw [hh.2] at hm
      exact hm
    exact (hG.2.2.2.2 _ bandStart_ge _ hsub (independent_subset hI (filter_subset _ _))).le
  unfold weightAllowance
  calc
    weightSum I=∑t∈T,weightSum (fiber t):=by
      unfold weightSum fiber
      exact (sum_fiberwise_of_maps_to (fun v hv=>mem_image_of_mem _ hv) weight).symm
    _≤∑t∈T,(512:ℚ):=sum_le_sum hf
    _=(512:ℚ)*(T.card:ℚ):=by simp [nsmul_eq_mul,mul_comm]
    _≤_:=by exact_mod_cast Nat.mul_le_mul_left 512 hcard

end ErdosSos1986.P7
#print axioms ErdosSos1986.P7.good_hereditary
#print axioms ErdosSos1986.P7.good_weight_bound
