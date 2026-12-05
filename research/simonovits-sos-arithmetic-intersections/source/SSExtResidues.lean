module
public import SSExtGcdDensity
@[expose] public section
namespace SimonovitsSos
open Finset
open scoped Classical

namespace GcdDensity
def lowSeg (K G D : ℕ) : Finset ℕ := (Icc 1 D).filter fun d=> Nat.gcd d K≤G

lemma low_segments {K G s D : ℕ} (hK:0<K) (hD:K≤D)
    (hper:s*(low K G).card≤2*G*K) :
    s*(lowSeg K G D).card≤4*G*D := by
  let f (d : ℕ) := (d/K,d%K)
  have hm : Set.MapsTo f (lowSeg K G D : Finset _) ((range (D/K+1)).product (low K G) : Finset _) := by
    intro d hd
    obtain ⟨hd',hg⟩:=mem_filter.mp hd
    refine mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_Icc.mp hd').2)),?_⟩
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hK), by rwa [gcd_mod_same]⟩
  have hi : Function.Injective f := by
    intro u v h
    have h1:=congrArg Prod.fst h;have h2:=congrArg Prod.snd h
    change u/K=v/K at h1
    change u%K=v%K at h2
    calc u = _ := (Nat.div_add_mod u K).symm
         _ = _ := by rw [h1,h2]
         _ = v := Nat.div_add_mod _ _
  have hc:=Finset.card_le_card_of_injOn f hm hi.injOn
  have hcnt:=hc.trans (Finset.card_product (range (D/K+1)) (low K G)).le
  simp only [card_range] at hcnt
  calc s*(lowSeg K G D).card ≤ s*((D/K+1)*(low K G).card) := Nat.mul_le_mul_left _ hcnt
       _ = (D/K+1)*(s*(low K G).card) := by ring
       _ ≤ (D/K+1)*(2*G*K) := Nat.mul_le_mul_left _ hper
       _ = (2*G)*(D/K*K+K) := by ring
       _ ≤ (2*G)*(2*D) := Nat.mul_le_mul_left _ (by have := Nat.div_mul_le_self D K;omega)
       _ = _ := by ring

def weight (n H K d : ℕ) : ℕ := (d/Nat.gcd d K)*ticketWeight n H d

lemma weight_clean {n H d D K : ℕ} (_hd: 0<d) (hdD : d≤D) :
    Nat.gcd d K * weight n H K d ≤ 2*D+2*H*(n.sqrt+1) := by
  unfold weight ticketWeight
  rw [←Nat.mul_assoc,Nat.mul_div_cancel' (Nat.gcd_dvd_left d K)]
  rw [Nat.mul_add]
  have hdiv:=Nat.div_mul_le_self (2*H*(n.sqrt+1)) d
  rw [Nat.mul_comm d (_/d)]
  omega

/-- A direct dyadic dilation/packing proof of vanishing density of small gcd,
with a fixed factorial modulus. It does not use either primes or analytic limits. -/
theorem low_residues (A H Q : ℕ) (hA:1≤A) (_hH:1≤H) (hQ:1≤Q) :
    ∃ K≥1, ∃ N, ∀ n≥N,
    Q*(∑ d∈Icc 1 (A*(n.sqrt+1)), (d/Nat.gcd d K)*ticketWeight n H d)≤n := by
  let J:=2*A+2*H
  let G:=8*A*J*Q+1
  let s:=4*G*G
  let K:=(G*2^s).factorial
  have hG : 0<G := Nat.succ_pos _
  have hs : 0<s := by dsimp [s];positivity
  have hK : 0<K := Nat.factorial_pos _
  refine ⟨K,hK,K*K+1,?_⟩
  intro n hn
  let q:=n.sqrt+1
  let D:=A*q
  let B:=lowSeg K G D
  let T:=Icc 1 D
  let w:=weight n H K
  have hnpos : 0<n := by omega
  have hKq : K≤n.sqrt := Nat.le_sqrt.mpr (by omega)
  have hq : 1≤q:= Nat.succ_pos _
  have hKD : K≤D := by
    calc K ≤ q := by dsimp [q];omega
         _ = 1*q := by simp
         _ ≤ A*q := Nat.mul_le_mul_right _ hA
  have hB:=low_segments hK hKD (low_period hG hs)
  change s*B.card≤4*G*D at hB
  have hsub : B⊆T := Finset.filter_subset _ _
  have hw (d : ℕ) (hd : d∈T) : Nat.gcd d K*w d≤J*q := by
    have hw':=weight_clean (n:=n) (H:=H) (K:=K) (mem_Icc.mp hd).1 (mem_Icc.mp hd).2
    change Nat.gcd d K *w d≤2*D+2*H*q at hw'
    exact hw'.trans_eq (by dsimp [D,J];ring)
  have hl : (∑ d∈B, w d)≤B.card*(J*q) := by
    calc _ ≤ ∑ _d∈B, (J*q) := by
          refine sum_le_sum fun d hd=>?_ 
          exact (Nat.le_mul_of_pos_left (w d) (Nat.gcd_pos_of_pos_right d hK)).trans (hw d (hsub hd))
         _ = _ := by simp
  have hr : G*(∑ d∈T\B, w d)≤D*(J*q) := by
    rw [Finset.mul_sum]
    calc (∑ d∈T\B,G*w d) ≤ ∑ _d∈T\B,J*q := by
          refine sum_le_sum fun d hd=>?_
          obtain ⟨hdT,hdn⟩:=mem_sdiff.mp hd
          have hg : G≤Nat.gcd d K := by
            by_contra h; exact hdn (mem_filter.mpr ⟨hdT,by omega⟩)
          exact (Nat.mul_le_mul_right _ hg).trans (hw d hdT)
         _ = (T\B).card*(J*q) := by simp
         _ ≤ D*(J*q) := by
           apply Nat.mul_le_mul_right
           simpa [T,Nat.card_Icc] using (card_le_card (sdiff_subset (s:=T) (t:=B)))
  have hL : G*(∑ d∈B,w d)≤D*(J*q) := by
    have h : s*(∑ d∈B,w d)≤(4*G*D)*(J*q) := by
      calc _ ≤ s*(B.card*(J*q)) := Nat.mul_le_mul_left _ hl
           _ = (s*B.card)*(J*q) := by ac_rfl
           _ ≤ _ := Nat.mul_le_mul_right _ hB
    apply Nat.le_of_mul_le_mul_left (c:=4*G) _ (by positivity)
    simpa only [s,Nat.mul_assoc] using h
  have hsum : G*(∑d∈T,w d)≤2*D*(J*q) := by
    have he:=Finset.sum_sdiff hsub (f:=w)
    rw [←he,Nat.mul_add]
    calc _ ≤ D*(J*q)+D*(J*q) := Nat.add_le_add hr hL
         _ = _ := by ring
  have hqq : q*q≤4*n := by
    have hpos : 1≤n.sqrt := Nat.le_sqrt.mpr hnpos
    have hd : q≤2*n.sqrt := by dsimp [q];omega
    calc q*q≤(2*n.sqrt)*(2*n.sqrt) := Nat.mul_le_mul hd hd
         _ = 4*(n.sqrt*n.sqrt) := by ring
         _ ≤ _ := Nat.mul_le_mul_left _ (Nat.sqrt_le _)
  have hnum : Q*(G*(∑d∈T,w d))≤G*n := by
    calc _ ≤ Q*(2*D*(J*q)) := Nat.mul_le_mul_left _ hsum
         _ = (Q*2*A*J)*(q*q) := by dsimp [D];ring
         _ ≤ (Q*2*A*J)*(4*n) := Nat.mul_le_mul_left _ hqq
         _ ≤ G*n := by
           have he : (Q*2*A*J)*4+1=G := by dsimp [G];ring
           rw [←Nat.mul_assoc]
           exact Nat.mul_le_mul_right _ (by omega)
  apply Nat.le_of_mul_le_mul_left _ hG
  change G*(Q*(∑d∈T,w d))≤G*n
  simpa only [Nat.mul_left_comm G Q] using hnum
end GcdDensity
end SimonovitsSos
