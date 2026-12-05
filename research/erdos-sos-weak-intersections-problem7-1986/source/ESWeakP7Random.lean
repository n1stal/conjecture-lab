module
public import ESWeakP7RandomTail
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section
noncomputable section
namespace ErdosSos1986.P7
open Finset
open scoped Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000

private lemma emptyPairs (α:Type*) : (∅:Finset α).powersetCard 2=∅ :=
  powersetCard_eq_empty.mpr (by simp)

lemma sum_geom_le_two (q:ℚ) (h0:0≤q)(h1:q≤1/2)(n:ℕ):
    (∑i∈range n,q^i)≤2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ']
    simp only [pow_zero,pow_succ,←sum_mul]
    nlinarith [mul_le_mul_of_nonneg_right ih h0]

lemma sum_geom_positive (q:ℚ)(h0:0≤q)(h1:q≤1/2)(n:ℕ):
    (∑i∈range (n+1),if i=0 then 0 else q^i)≤2*q := by
  rw [sum_range_succ']
  simp only [Nat.succ_ne_zero,if_false,if_true,pow_succ,←sum_mul,add_zero]
  exact mul_le_mul_of_nonneg_right (sum_geom_le_two q h0 h1 n) h0

lemma bernProb_or_le {α:Type*} [DecidableEq α] (D:Finset α) (p:α→ℚ)
    (hp:∀ e∈D,0≤p e∧p e≤1) (P Q:Finset α→Prop):
    bernProb D p (fun G=>P G∨Q G)≤bernProb D p P+bernProb D p Q := by
  unfold bernProb
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro G hG
  have hm:=bernMass_nonneg D G p (mem_powerset.mp hG) hp
  by_cases hP:P G <;> by_cases hQ:Q G <;> simp [hP,hQ] <;> linarith

def slabBad {m:ℕ} (L:ℕ) (U:Finset (Vertex m))
    (G:Finset (Finset (Vertex m))) : Prop :=
  densityBad L U G∨smallBad L U G∨weightBad U G

lemma slabBad_prob_bound {m L:ℕ} (hL:firstLevel≤L) {U:Finset (Vertex m)}
    (hU:U⊆slab m L) :
    bernProb (edgeUniverse m) edgeProb (slabBad L U)≤
      (if U.card=0 then 0 else 3*(1/2:ℚ)^(40*L*U.card)) := by
  classical
  have hp:∀ E∈edgeUniverse m,0≤edgeProb E∧edgeProb E≤1:=fun E hE=>
    ⟨(edgeProb_range hE).1,by linarith [(edgeProb_range hE).2]⟩
  by_cases h:U.card=0
  · have he:U=∅:=card_eq_zero.mp h
    subst U
    unfold bernProb
    simp only [card_empty,if_true]
    rw [show (∑ G∈(edgeUniverse m).powerset,if slabBad L ∅ G then bernMass (edgeUniverse m) G edgeProb else 0)=0 by
      apply sum_eq_zero
      intro G hG
      have hg:edgeCount G ∅=0:=by
        rw [slab_count_eq (mem_powerset.mp hG)]
        simp [emptyPairs]
      simp [slabBad,densityBad,smallBad,weightBad,weightSum,hg]]
  · rw [if_neg h]
    have hne:U.Nonempty:=card_pos.mp (Nat.pos_of_ne_zero h)
    have h1:=density_bad_bound hL hU hne
    have h2:=small_bad_bound hL hU hne
    have h3:=weight_bad_bound hL hU hne
    have hor:=bernProb_or_le (edgeUniverse m) edgeProb hp (densityBad L U)
      (fun G=>smallBad L U G∨weightBad U G)
    have hor2:=bernProb_or_le (edgeUniverse m) edgeProb hp (smallBad L U) (weightBad U)
    unfold slabBad
    linarith

lemma powerset_geo_bound {α:Type*} [DecidableEq α] (S:Finset α)
    (L:ℕ)(hL:firstLevel≤L)(hS:S.card≤2^(32*L)):
    (∑ U∈S.powerset,if U.card=0 then 0 else 3*(1/2:ℚ)^(40*L*U.card))≤(1/2:ℚ)^L := by
  rw [sum_powerset_apply_card (fun s=>if s=0 then 0 else 3*(1/2:ℚ)^(40*L*s))]
  let q:ℚ:=(1/2)^ (8*L)
  have hq0:0≤q:=by positivity
  have hq1:q≤1/2:=by
    dsimp [q]
    calc
      _≤(1/2:ℚ)^1:=half_pow_antitone (by unfold firstLevel at hL;omega)
      _=_:=by norm_num
  have hterm:(∑s∈range (S.card+1),S.card.choose s • (if s=0 then 0 else 3*(1/2:ℚ)^(40*L*s)))≤
      ∑s∈range (S.card+1),3*(if s=0 then 0 else q^s) := by
    apply sum_le_sum
    intro s hs
    by_cases hz:s=0
    · simp [hz]
    · rw [if_neg hz,if_neg hz,nsmul_eq_mul]
      have hn:S.card.choose s≤(2^(32*L))^s:=
        (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left hS _)
      have hh:(S.card.choose s:ℚ)≤((2:ℚ)^(32*L))^s:=by exact_mod_cast hn
      have he:((2:ℚ)^(32*L))^s*(1/2:ℚ)^(40*L*s)=q^s:=by
        dsimp [q]
        rw [←pow_mul,show 40*L*s=32*L*s+8*L*s by ring,pow_add,←mul_assoc,
          ←mul_pow,show (2:ℚ)*(1/2)=1 by norm_num,one_pow,one_mul,pow_mul]
      calc
        _≤((2:ℚ)^(32*L))^s*(3*(1/2:ℚ)^(40*L*s)):=mul_le_mul_of_nonneg_right hh (by positivity)
        _=3*q^s:=by rw [←he];ring
  have hgeo:=sum_geom_positive q hq0 hq1 S.card
  rw [←mul_sum] at hterm
  have hbound:=hterm.trans (mul_le_mul_of_nonneg_left hgeo (by norm_num:0≤(3:ℚ)))
  have hqbound:3*(2*q)≤(1/2:ℚ)^L:=by
    dsimp [q]
    rw [show 8*L=L+7*L by ring,pow_add]
    have h6:(6:ℚ)*(1/2:ℚ)^(7*L)≤1:=by
      have hh:(1/2:ℚ)^(7*L)≤(1/2:ℚ)^3:=half_pow_antitone (by unfold firstLevel at hL;omega)
      norm_num at hh
      linarith
    have hp:=mul_le_mul_of_nonneg_left h6 (show (0:ℚ)≤(1/2:ℚ)^L by positivity)
    nlinarith
  exact hbound.trans hqbound

lemma slab_any_bad_prob {m L:ℕ}(hL:firstLevel≤L):
    bernProb (edgeUniverse m) edgeProb (fun G=>∃U∈(slab m L).powerset,slabBad L U G)≤(1/2:ℚ)^L := by
  have hp:∀ E∈edgeUniverse m,0≤edgeProb E∧edgeProb E≤1:=fun E hE=>
    ⟨(edgeProb_range hE).1,by linarith [(edgeProb_range hE).2]⟩
  calc
    _≤∑ U∈(slab m L).powerset,bernProb (edgeUniverse m) edgeProb (slabBad L U):=
      bernProb_union _ _ hp _ _
    _≤∑ U∈(slab m L).powerset,if U.card=0 then 0 else 3*(1/2:ℚ)^(40*L*U.card):=by
      apply sum_le_sum
      intro U hU
      exact slabBad_prob_bound hL (mem_powerset.mp hU)
    _≤_:=powerset_geo_bound _ L hL (slab_card_upper m L)

lemma tail_sum_half (a b:ℕ) :
    (∑ L∈Icc a (a+b),(1/2:ℚ)^L)≤2*(1/2:ℚ)^a := by
  have he:Icc a (a+b)=(range (b+1)).image (fun i=>a+i):=by
    ext L
    simp only [mem_Icc,mem_image,mem_range]
    constructor
    · intro h
      exact ⟨L-a,by omega,by omega⟩
    · rintro ⟨i,hi,rfl⟩;omega
  rw [he,sum_image (fun x hx y hy h=>by omega)]
  simp only [pow_add,←mul_sum]
  have h:=sum_geom_le_two (1/2:ℚ) (by norm_num) (by norm_num) (b+1)
  simpa [mul_comm] using mul_le_mul_of_nonneg_left h (show (0:ℚ)≤(1/2:ℚ)^a by positivity)

lemma slab_small_from_density {m L:ℕ} (hL:firstLevel≤L)
    {G:Finset (Finset (Vertex m))} {U:Finset (Vertex m)}
    (hsize:L^2*U.card≤slabUnit L) (hbig:L^2≤U.card)
    (hden:(edgeCount G U:ℚ)≤64*(slabProb L*(U.card:ℚ)^2+(L:ℚ)*U.card)):
    edgeCount G U≤128*U.card*(U.card.sqrt+1) := by
  let s:=U.card
  let q:=2^(8*L)
  have hs:s<(s.sqrt+1)^2:=Nat.lt_succ_sqrt' s
  have hq:0<q:=by positivity
  have hq2:q^2=slabUnit L:=by dsimp [q,slabUnit]; rw [←pow_mul]; congr 1 <;> ring
  have hprod:(L*s)^2≤(q*(s.sqrt+1))^2:=by
    calc
      _=(L^2*s)*s:=by ring
      _≤q^2*s:=Nat.mul_le_mul_right _ (by rw [hq2];exact hsize)
      _≤q^2*(s.sqrt+1)^2:=Nat.mul_le_mul_left _ hs.le
      _=_:=by ring
  have hmul:L*s≤q*(s.sqrt+1):=(Nat.pow_le_pow_iff_left (by decide : (2:ℕ)≠0)).mp hprod
  have hLsqrt:L≤s.sqrt+1:=by
    change L^2≤s at hbig
    nlinarith
  have hp:slabProb L*(s:ℚ)≤(s.sqrt+1:ℕ):=by
    unfold slabProb
    have hqQ:(q:ℚ)=(2:ℚ)^(8*L):=by simp [q]
    rw [←hqQ]
    have hpos:(0:ℚ)<q:=by exact_mod_cast hq
    field_simp [hpos.ne']
    exact_mod_cast hmul
  have hLQ:(L:ℚ)≤(s.sqrt+1:ℕ):=by exact_mod_cast hLsqrt
  have hsp:(0:ℚ)≤s:=by positivity
  have htotal:(edgeCount G U:ℚ)≤(128:ℚ)*s*(s.sqrt+1:ℕ):=by
    have h1:=mul_le_mul_of_nonneg_right hp hsp
    have h2:=mul_le_mul_of_nonneg_right hLQ hsp
    change (edgeCount G U:ℚ)≤64*(slabProb L*(s:ℚ)^2+(L:ℚ)*s) at hden
    nlinarith
  exact_mod_cast htotal

/-- A genuine multiscale graph with all simultaneous slab constraints.
This is a finite rational probabilistic proof, not a random oracle or
an assumption of an asymptotic graph. -/
theorem exists_good (m:ℕ) : ∃ G:Finset (Finset (Vertex m)),Good m G := by
  classical
  let D:=edgeUniverse m
  let bad (G:Finset (Finset (Vertex m))) : Prop :=
    ∃ L∈Icc firstLevel (firstLevel+m),∃ U∈(slab m L).powerset,slabBad L U G
  have hp:∀ E∈D,0≤edgeProb E∧edgeProb E≤1:=fun E hE=>
    ⟨(edgeProb_range hE).1,by linarith [(edgeProb_range hE).2]⟩
  have hprob:bernProb D edgeProb bad<1:=by
    apply lt_of_le_of_lt (bernProb_union D edgeProb hp _ _)
    have hsum:(∑L∈Icc firstLevel (firstLevel+m),
      bernProb D edgeProb (fun G=>∃U∈(slab m L).powerset,slabBad L U G))≤
        ∑L∈Icc firstLevel (firstLevel+m),(1/2:ℚ)^L:=by
      apply sum_le_sum
      intro L hL
      exact slab_any_bad_prob (mem_Icc.mp hL).1
    apply lt_of_le_of_lt hsum
    apply lt_of_le_of_lt (tail_sum_half firstLevel m)
    unfold firstLevel
    norm_num
  obtain ⟨G,hG,_,hgood⟩:=bernProb_exists_good D edgeProb hp bad hprob
  have hl:=graph_uniform_local hG
  have hslab (L:ℕ)(hL:firstLevel≤L)(U:Finset (Vertex m))(hU:U⊆slab m L):
      ¬slabBad L U G:=by
    by_cases h:L≤firstLevel+m
    · exact fun hb=>hgood ⟨L,mem_Icc.mpr ⟨hL,h⟩,U,mem_powerset.mpr hU,hb⟩
    · have he:U=∅:=by
        apply card_eq_zero.mp
        by_contra hz
        obtain ⟨v,hv⟩:=card_pos.mp (Nat.pos_of_ne_zero hz)
        have h1: L≤level v:=(mem_slab.mp (hU hv)).1
        have h2:=level_lt v
        omega
      subst U
      have h0:edgeCount G ∅=0:=by rw [slab_count_eq hG];simp [emptyPairs]
      simp [slabBad,densityBad,smallBad,weightBad,weightSum,h0]
  refine ⟨G,hl.1,hl.2,?_,?_,?_⟩
  · intro L hL U hU
    exact le_of_not_gt (fun h=>hslab L hL U hU (Or.inl h))
  · intro L hL U hU hs
    by_cases hsmall:U.card<L^2
    · exact le_of_not_gt (fun h=>hslab L hL U hU (Or.inr (Or.inl ⟨hsmall,h⟩)))
    · apply slab_small_from_density hL hs (le_of_not_gt hsmall)
      exact le_of_not_gt (fun h=>hslab L hL U hU (Or.inl h))
  · intro L hL I hI hind
    exact lt_of_not_ge (fun h=>hslab L hL I hI (Or.inr (Or.inr ⟨h,hind⟩)))

end ErdosSos1986.P7
#print axioms ErdosSos1986.P7.exists_good
