module
public import SSExtBase
public import Mathlib.Data.Nat.Factorial.Basic
@[expose] public section
namespace SimonovitsSos.GcdDensity
open Finset
open scoped Classical

def fiber (K g : ℕ) : Finset ℕ := (range K).filter fun d=> Nat.gcd d K=g
def below (K g h : ℕ) : Finset ℕ := (range K).filter fun d=> Nat.gcd d K<g*h

lemma gcd_mod_same (d K : ℕ) : Nat.gcd (d%K) K=Nat.gcd d K := by
  rw [←Nat.gcd_rec,Nat.gcd_comm]

/-- Since jg divides K, multiply one gcd-fiber g into the exact fiber jg. -/
lemma gcd_scaled {j g K d : ℕ} (_hj : 0<j) (hg : Nat.gcd d K=g)
    (hdv : j*g∣K) : Nat.gcd (j*d) K = j*g := by
  obtain ⟨v,rfl⟩:=hdv
  rw [Nat.mul_assoc] at hg ⊢
  rw [Nat.gcd_mul_left]
  congr 1
  apply Nat.dvd_antisymm
  · calc Nat.gcd d (g*v) ∣ Nat.gcd d (j*(g*v)) := Nat.gcd_dvd_gcd_of_dvd_right d (Nat.dvd_mul_left _ _)
         _ = g := hg
  · apply Nat.dvd_gcd
    · exact hg ▸ Nat.gcd_dvd_left d (j*(g*v))
    · exact Nat.dvd_mul_right _ _

lemma block_fiber {K g h : ℕ} (hK : 0<K) (hg : 0<g) (hh : 0<h)
    (hjdiv : ∀ j, h≤j →j<2*h → j*g∣K) :
    (fiber K g).card ≤ 2*((below K g (2*h))\(below K g h)).card := by
  classical
  let A:=fiber K g
  let J:=Ico h (2*h)
  let B:=(below K g (2*h))\(below K g h)
  let f (p : ℕ×ℕ) : ℕ×ℕ := (p.1*p.2/K,p.1*p.2%K)
  have hmap : Set.MapsTo f (J.product A : Finset _) ((range (2*h)).product B : Finset _) := by
    intro p hp
    rcases p with ⟨j,d⟩
    obtain ⟨hj,hd⟩:=mem_product.mp hp
    obtain ⟨hjl,hju⟩:=mem_Ico.mp hj
    obtain ⟨hdK,hdg⟩:=mem_filter.mp hd
    have hdK':d<K:=mem_range.mp hdK
    have hjpos : 0<j := by omega
    have he:=gcd_scaled hjpos hdg (hjdiv _ hjl hju)
    have hskip : Nat.gcd (j*d%K) K=j*g := (gcd_mod_same _ _).trans he
    apply mem_product.mpr
    constructor
    · apply mem_range.mpr
      exact (Nat.div_lt_iff_lt_mul hK).mpr ((Nat.mul_lt_mul_of_pos_left hdK' hjpos).trans_le
        (Nat.mul_le_mul_right _ (by omega)))
    · apply mem_sdiff.mpr
      refine ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hK),?_⟩,?_⟩
      · rw [hskip,Nat.mul_comm j]
        exact Nat.mul_lt_mul_of_pos_left hju hg
      · intro hn
        have hp':= (mem_filter.mp hn).2
        rw [hskip,Nat.mul_comm j] at hp'
        exact (not_lt_of_ge (Nat.mul_le_mul_left g hjl)) hp'
  have hinj : Set.InjOn f (J.product A : Finset _) := by
    rintro ⟨j,d⟩ hp ⟨i,e⟩ hq he
    have hm : j*d=i*e := by
      have h1:=congrArg Prod.fst he
      have h2:=congrArg Prod.snd he
      change j*d/K=i*e/K at h1
      change j*d%K=i*e%K at h2
      calc j*d = _ := (Nat.div_add_mod (j*d) K).symm
           _ = _ := by rw [h1,h2]
           _ = i*e := Nat.div_add_mod _ _
    obtain ⟨hj,hd⟩:=mem_product.mp hp
    obtain ⟨hi,he'⟩:=mem_product.mp hq
    obtain ⟨hjl,hju⟩:=mem_Ico.mp hj
    obtain ⟨hil,hiu⟩:=mem_Ico.mp hi
    have hjpos : 0<j := by omega
    have hipos : 0 < i := by omega
    have hgj:=gcd_scaled hjpos (mem_filter.mp hd).2 (hjdiv _ hjl hju)
    have hgi:=gcd_scaled hipos (mem_filter.mp he').2 (hjdiv _ hil hiu)
    rw [hm,hgi] at hgj
    obtain rfl : i=j := Nat.eq_of_mul_eq_mul_right hg hgj
    obtain rfl : d=e := Nat.eq_of_mul_eq_mul_left hjpos hm
    rfl
  have hc:=Finset.card_le_card_of_injOn f hmap hinj
  have hcnt := (Finset.card_product J A).symm.le.trans (hc.trans (Finset.card_product (range (2*h)) B).le)
  simp only [card_range,J,Nat.card_Ico] at hcnt
  have hsub : 2*h-h=h := by omega
  rw [hsub] at hcnt
  apply Nat.le_of_mul_le_mul_left _ hh
  calc h*A.card ≤ 2*h*B.card := hcnt
       _ = h*(2*B.card) := by ring

lemma one_fiber {K g s : ℕ} (hK : 0<K) (hg : 0<g)
    (hdv : ∀ j, 0<j → j≤2^s → j*g∣K) :
    s*(fiber K g).card≤2*K := by
  have aux : ∀ t≤s, t*(fiber K g).card≤2*(below K g (2^t)).card := by
    intro t
    induction t with
    | zero=>simp
    | succ t ih=>
      intro hts
      have h₁:=ih (by omega)
      have hp : 0<2^t := by positivity
      have ht : (2:ℕ)^(t+1)≤2^s := Nat.pow_le_pow_right (by decide) hts
      have h₂:=block_fiber hK hg hp (fun j hj hu=>hdv _ (by omega) (by
        rw [pow_succ] at ht
        omega))
      have hsub : below K g (2^t) ⊆ below K g (2*2^t) := by
        intro z hz
        have hle:=Nat.mul_le_mul_left g (show 2^t≤2*2^t by omega)
        exact mem_filter.mpr ⟨(mem_filter.mp hz).1,lt_of_lt_of_le (mem_filter.mp hz).2 hle⟩
      have hcard:=Finset.card_le_card hsub
      rw [Finset.card_sdiff_of_subset hsub] at h₂
      rw [Nat.succ_mul,pow_succ,Nat.mul_comm (2^t)]
      omega
  have h:=aux s (le_refl _)
  exact h.trans (Nat.mul_le_mul_left _ (by
    simpa only [card_range] using (card_le_card (Finset.filter_subset _ (range K)) :
      (below K g (2^s)).card≤(range K).card)))

def low (K G : ℕ) : Finset ℕ := (range K).filter fun d=> Nat.gcd d K≤G

lemma low_period {G s : ℕ} (_hG : 0<G) (_hs : 0<s) :
    let K:=(G*2^s).factorial
    s*(low K G).card≤2*G*K := by
  dsimp only
  let K:=(G*2^s).factorial
  have hK : 0<K := Nat.factorial_pos _
  have hsub : low K G ⊆ (Icc 1 G).biUnion (fiber K) := by
    intro d hd
    obtain ⟨hdk,hg⟩:=mem_filter.mp hd
    exact mem_biUnion.mpr ⟨_,mem_Icc.mpr ⟨Nat.gcd_pos_of_pos_right d hK,hg⟩,
      mem_filter.mpr ⟨hdk,rfl⟩⟩
  have hsum : s*(low K G).card≤∑ g∈Icc 1 G, s*(fiber K g).card := by
    rw [←Finset.mul_sum]
    exact Nat.mul_le_mul_left _ ((card_le_card hsub).trans Finset.card_biUnion_le)
  calc s*(low K G).card ≤ _ := hsum
       _ ≤ ∑ g∈Icc 1 G, 2*K := by
         apply Finset.sum_le_sum
         intro g hg
         obtain ⟨hg1,hgG⟩:=mem_Icc.mp hg
         apply one_fiber hK hg1
         intro j hj hjs
         apply Nat.dvd_factorial (Nat.mul_pos hj hg1)
         calc j*g ≤ 2^s*G := Nat.mul_le_mul hjs hgG
              _ = G*2^s := by ac_rfl
       _ = 2*G*K := by simp [Nat.card_Icc];ring
end SimonovitsSos.GcdDensity
