module
public import ESWeakP7RandomGeometry
public import ESWeakP7Product
public import Mathlib.Data.Nat.Choose.Bounds

@[expose] public section
noncomputable section
namespace ErdosSos1986.P7
open Finset
open scoped Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000

lemma half_pow_antitone {a b:ℕ} (hab:a≤b) : (1/2:ℚ)^b≤(1/2:ℚ)^a := by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le hab
  rw [pow_add]
  have hk:(1/2:ℚ)^k≤1:=pow_le_one₀ (by norm_num) (by norm_num)
  simpa using mul_le_mul_of_nonneg_left hk (show (0:ℚ)≤(1/2:ℚ)^a by positivity)

lemma powerset_pairs_le_square {α:Type*} [DecidableEq α] (U:Finset α) :
    (U.powersetCard 2).card≤U.card^2 := by
  rw [card_powersetCard]
  exact Nat.choose_le_pow _ _

lemma bern_mgf_tail {α:Type*} [DecidableEq α] (D T:Finset α) (p:α→ℚ)
    (hT:T⊆D) (hp:∀ e∈D,0≤p e∧p e≤1) (K A:ℕ)
    (hprod: (∏e∈T,(1+p e))≤(2:ℚ)^(K+1)) :
    bernProb D p (fun G=>K+A+1≤(G∩T).card)≤(1/2:ℚ)^A := by
  classical
  have hsum:(2:ℚ)^(K+A+1)*bernProb D p (fun G=>K+A+1≤(G∩T).card)≤
      ∑G∈D.powerset,bernMass D G p*(2:ℚ)^(G∩T).card := by
    unfold bernProb
    rw [mul_sum]
    apply sum_le_sum
    intro G hG
    have hn:=bernMass_nonneg D G p (mem_powerset.mp hG) hp
    by_cases h:K+A+1≤(G∩T).card
    · rw [if_pos h,mul_comm ((2:ℚ)^(K+A+1))]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) h) hn
    · rw [if_neg h,mul_zero]
      positivity
  rw [bern_mgf D T p hT] at hsum
  have hh:(∏e∈T,(1-p e+p e*(2:ℚ)))=∏e∈T,(1+p e):=by
    apply prod_congr rfl
    intro e he
    ring
  rw [hh] at hsum
  have hc:(2:ℚ)^(K+A+1)*((1/2:ℚ)^A)=2^(K+1):=by
    rw [show K+A+1=K+1+A by omega,pow_add,one_div_pow]
    field_simp
  have hle: (2:ℚ)^(K+A+1)*bernProb D p (fun G=>K+A+1≤(G∩T).card)≤
      (2:ℚ)^(K+A+1)*(1/2:ℚ)^A := by rw [hc];exact hsum.trans hprod
  exact le_of_mul_le_mul_left hle (by positivity)

private lemma edge_range_one {m:ℕ} {E:Finset (Vertex m)} (hE:E∈edgeUniverse m):
    0≤edgeProb E∧edgeProb E≤1 :=
  ⟨(edgeProb_range hE).1,by linarith [(edgeProb_range hE).2]⟩

def densityBad {m:ℕ} (L:ℕ) (U:Finset (Vertex m))
    (G:Finset (Finset (Vertex m))) : Prop :=
  64*(slabProb L*(U.card:ℚ)^2+(L:ℚ)*U.card)<(edgeCount G U:ℚ)

def smallBad {m:ℕ} (L:ℕ) (U:Finset (Vertex m))
    (G:Finset (Finset (Vertex m))) : Prop :=
  U.card<L^2 ∧ 128*U.card*(U.card.sqrt+1)<edgeCount G U

def weightBad {m:ℕ} (U:Finset (Vertex m))
    (G:Finset (Finset (Vertex m))) : Prop :=
  512≤weightSum U ∧ Independent G U

theorem density_bad_bound {m L:ℕ} (hL:firstLevel≤L) {U:Finset (Vertex m)}
    (hU:U⊆slab m L) (hne:U.Nonempty) :
    bernProb (edgeUniverse m) edgeProb (densityBad L U)≤(1/2:ℚ)^(40*L*U.card) := by
  classical
  let s:=U.card
  let q:=2^(8*L)
  let K:=8*L*(s^2/q+1)
  let A:=40*L*s
  let T:=U.powersetCard 2
  have hT:T⊆edgeUniverse m:=slab_pairs_eligible hU
  have hq:0<q:=by positivity
  have hs:0<s:=card_pos.mpr hne
  have hdivlo:s^2≤q*(s^2/q+1):=by
    have h:=Nat.mod_add_div (s^2) q
    have hn:=Nat.mod_lt (s^2) hq
    nlinarith only [h,hn]
  have hdivhi:q*(s^2/q)≤s^2:=Nat.mul_div_le _ _
  have hsum: (∑ E∈T,edgeProb E)≤2*slabProb L*(s:ℚ)^2:=by
    calc
      _≤∑ E∈T,2*slabProb L:=sum_le_sum fun E hE=>edgeProb_slab_le hL hU hE
      _=(T.card:ℚ)*(2*slabProb L):=by simp [nsmul_eq_mul]
      _≤_:=by
        have ht:(T.card:ℚ)≤(s:ℚ)^2:=by exact_mod_cast powerset_pairs_le_square U
        simpa only [mul_comm (2*slabProb L) ((s:ℚ)^2)] using
          mul_le_mul_of_nonneg_right ht (show (0:ℚ)≤2*slabProb L from mul_nonneg (by norm_num) (slabProb_pos hL).le)
  have hKlo:(8:ℚ)*slabProb L*(s:ℚ)^2≤K := by
    have he:((q:ℕ):ℚ)=(2:ℚ)^(8*L):=by simp [q]
    have hh: (s:ℚ)^2≤(q:ℚ)*((s^2/q:ℕ):ℚ)+q:=by
      exact_mod_cast (show s^2≤q*(s^2/q)+q by simpa [mul_add] using hdivlo)
    change (8:ℚ)*slabProb L*(s:ℚ)^2≤(K:ℚ)
    unfold slabProb
    rw [←he]
    dsimp [K]
    push_cast
    have hqQ:(0:ℚ)<q:=by exact_mod_cast hq
    field_simp [hqQ.ne']
    nlinarith [mul_le_mul_of_nonneg_left hh (show (0:ℚ)≤8*L by positivity)]
  have hKhi:(K:ℚ)≤8*slabProb L*(s:ℚ)^2+8*L:=by
    have he:((q:ℕ):ℚ)=(2:ℚ)^(8*L):=by simp [q]
    have hh:(q:ℚ)*((s^2/q:ℕ):ℚ)≤(s:ℚ)^2:=by exact_mod_cast hdivhi
    change (K:ℚ)≤_
    unfold slabProb
    rw [←he]
    dsimp [K]
    push_cast
    have hqQ:(0:ℚ)<q:=by exact_mod_cast hq
    field_simp [hqQ.ne']
    nlinarith [mul_le_mul_of_nonneg_left hh (show (0:ℚ)≤8*L by positivity)]
  have hprod:=prod_mgf_bound K T edgeProb
    (fun e he=>edgeProb_range (hT he)) (by linarith)
  apply le_trans (bernProb_mono (edgeUniverse m) edgeProb (fun E hE=>edge_range_one hE) ?_)
    (bern_mgf_tail (edgeUniverse m) T edgeProb hT (fun E hE=>edge_range_one hE) K A hprod)
  intro G hG hb
  have heq:=slab_count_eq hG (U:=U)
  have hR: (K:ℚ)+A+1≤64*(slabProb L*(s:ℚ)^2+(L:ℚ)*s):=by
    have hLs:(L:ℚ)≤(L:ℚ)*s:=by
      have hh:(1:ℚ)≤s:=by exact_mod_cast hs
      nlinarith [mul_le_mul_of_nonneg_left hh (show (0:ℚ)≤L by positivity)]
    have hL1:(1:ℚ)≤L:=by unfold firstLevel at hL; exact_mod_cast (show 1≤L by omega)
    dsimp [A]
    push_cast
    nlinarith [mul_nonneg (slabProb_pos hL).le (sq_nonneg (s:ℚ))]
  have hb':64*(slabProb L*(s:ℚ)^2+(L:ℚ)*s)<((G∩T).card:ℚ):=by
    simpa [densityBad,s,T,heq] using hb
  exact_mod_cast (show (K:ℚ)+(A:ℚ)+1≤((G∩T).card:ℚ) from hR.trans hb'.le)

lemma small_prob_base {L s:ℕ} (hL:firstLevel≤L)(hs:s<L^2):
    2*slabProb L*(s:ℚ)^2≤(1/2:ℚ)^L := by
  have hpoly:L^5≤2^L:=fifth_le_pow hL
  have hs2:s^2≤(L^2)^2:=Nat.pow_le_pow_left hs.le 2
  have ht:2*L*s^2≤2^(L+1):=by
    calc
      _≤2*L*(L^2)^2:=Nat.mul_le_mul_left _ hs2
      _=2*L^5:=by ring
      _≤2*2^L:=Nat.mul_le_mul_left _ hpoly
      _=2^(L+1):=by rw [pow_succ,Nat.mul_comm]
  have hpow:2^(L+1)*2^L≤2^(8*L):=by
    rw [←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold firstLevel at hL;omega)
  have hnat:2*L*s^2*2^L≤2^(8*L):=(Nat.mul_le_mul_right _ ht).trans hpow
  have hq:(2:ℚ)*L*(s:ℚ)^2*2^L≤2^(8*L):=by exact_mod_cast hnat
  unfold slabProb
  rw [div_pow,one_pow]
  have hn1:(0:ℚ)<2^L:=by positivity
  have hn2:(0:ℚ)<2^(8*L):=by positivity
  field_simp [hn1.ne',hn2.ne']
  nlinarith

theorem small_bad_bound {m L:ℕ} (hL:firstLevel≤L) {U:Finset (Vertex m)}
    (hU:U⊆slab m L) (hne:U.Nonempty) :
    bernProb (edgeUniverse m) edgeProb (smallBad L U)≤(1/2:ℚ)^(40*L*U.card) := by
  classical
  let T:=U.powersetCard 2
  let s:=U.card
  let t:=128*s
  by_cases hs:s<L^2
  · have hu:∀ e∈T,edgeProb e≤2*slabProb L:=fun e he=>edgeProb_slab_le hL hU he
    have hT:T⊆edgeUniverse m:=slab_pairs_eligible hU
    calc
      _≤bernProb (edgeUniverse m) edgeProb (fun G=>t≤(G∩T).card):=by
        apply bernProb_mono _ _ (fun E hE=>edge_range_one hE)
        intro G hG hb
        have hc:=hb.2
        change 128*s*(s.sqrt+1)<edgeCount G U at hc
        rw [slab_count_eq hG] at hc
        have hh:s≤s*(s.sqrt+1):=by nlinarith
        dsimp [t];nlinarith
      _≤(T.card.choose t:ℚ)*(2*slabProb L)^t:=bernProb_count_ge _ _ _ hT (fun E hE=>edge_range_one hE) _ hu t
      _≤((T.card:ℚ)*(2*slabProb L))^t:=by
        calc
          _≤(T.card:ℚ)^t*(2*slabProb L)^t:=by
            apply mul_le_mul_of_nonneg_right _ (pow_nonneg (mul_nonneg (by norm_num) (slabProb_pos hL).le) _)
            exact_mod_cast Nat.choose_le_pow _ _
          _=_:=(mul_pow _ _ _).symm
      _≤((1/2:ℚ)^L)^t:=by
        apply pow_le_pow_left₀ (mul_nonneg (by positivity) (mul_nonneg (by norm_num) (slabProb_pos hL).le)) _ t
        have hcard:(T.card:ℚ)≤(s:ℚ)^2:=by exact_mod_cast powerset_pairs_le_square U
        have hh:=mul_le_mul_of_nonneg_right hcard (show (0:ℚ)≤2*slabProb L from mul_nonneg (by norm_num) (slabProb_pos hL).le)
        exact hh.trans (by simpa [mul_comm,mul_left_comm,mul_assoc] using small_prob_base hL hs)
      _≤(1/2:ℚ)^(40*L*U.card):=by
        rw [←pow_mul]
        apply half_pow_antitone
        dsimp [t,s]
        calc
          40*L*U.card≤128*L*U.card:=Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
          _=L*(128*U.card):=by ring
  · unfold bernProb
    have hh:(∑ G∈(edgeUniverse m).powerset,if smallBad L U G then bernMass (edgeUniverse m) G edgeProb else 0)=0:=by
      apply sum_eq_zero
      intro G hG
      simp [smallBad,hs,s]
    rw [hh]
    positivity

lemma weight_le_one {m:ℕ} (v:Vertex m) : weight v≤1 := by
  unfold weight
  apply div_le_one_of_le₀ _ (by positivity)
  exact one_le_pow₀ (by norm_num)

theorem weight_bad_bound {m L:ℕ} (hL:firstLevel≤L) {U:Finset (Vertex m)}
    (hU:U⊆slab m L) (hne:U.Nonempty) :
    bernProb (edgeUniverse m) edgeProb (weightBad U)≤(1/2:ℚ)^(40*L*U.card) := by
  classical
  let s:=U.card
  let T:=U.powersetCard 2
  have hT:T⊆edgeUniverse m:=slab_pairs_eligible hU
  by_cases hw:(512:ℚ)≤weightSum U
  · have hsW:weightSum U≤(s:ℚ):=by
      unfold weightSum
      calc
        _≤∑ v∈U,(1:ℚ):=sum_le_sum fun v hv=>weight_le_one v
        _=_:=by simp [s]
    have hs:2≤s:=by
      have hh:(512:ℚ)≤s:=hw.trans hsW
      exact_mod_cast (show (2:ℚ)≤s by linarith)
    have hsum:=slab_prob_total_lower hU
    have hmass:(2:ℚ)*(40*L*s:ℕ)≤∑e∈T,edgeProb e:=by
      have hsub:((s-1:ℕ):ℚ)=(s:ℚ)-1:=by rw [Nat.cast_sub (by omega)]; norm_num
      have hsl:(s:ℚ)≥2:=by exact_mod_cast hs
      have hLq:0≤(L:ℚ):=by positivity
      rw [hsub] at hsum
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left hw (mul_nonneg hLq (by linarith : (0:ℚ)≤(s:ℚ)-1)),
        mul_nonneg hLq (show 0≤(s:ℚ)-2 by linarith)]
    calc
      _≤bernProb (edgeUniverse m) edgeProb (fun G=>Disjoint G T):=by
        apply bernProb_mono _ _ (fun E hE=>edge_range_one hE)
        intro G hG hB
        exact (slab_indep_iff hG U).mp hB.2
      _=∏e∈T,(1-edgeProb e):=bernProb_none _ _ _ hT
      _≤_:=prod_none_bound (40*L*s) T edgeProb (fun E hE=>edge_range_one (hT hE)) hmass
  · unfold bernProb
    rw [show (∑ G∈(edgeUniverse m).powerset,if weightBad U G then bernMass (edgeUniverse m) G edgeProb else 0)=0 by
      apply sum_eq_zero
      intro G hG
      simp [weightBad,hw]]
    positivity

end ErdosSos1986.P7
