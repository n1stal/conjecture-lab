module
public import SSUnifSparseGeometry
public import SSExtTicketCount

@[expose] public section

namespace SimonovitsSos
open Finset Erdos272Prior
open scoped Classical

noncomputable def scaledYs (g c H K e a b d s : ℕ) : Finset ℕ :=
  (Icc (c-H*(s*(g.sqrt+1))-d) (c+H*(s*(g.sqrt+1)))).filter fun y=>y%d∈extResidues d K e a b

noncomputable def scaledTicketPool (g c H K e a b s : ℕ) (E : Finset ℕ) : Finset (ℕ×ℕ) :=
  (allowedSteps g E).biUnion fun d=>(scaledYs g c H K e a b d s).image fun y=>(d,y)

/-- Exact integer dilation of the physical ticket width. -/
lemma scaled_div_weight {A d s : ℕ} (hd : 0<d) (hs : 1≤s) :
    2+(s*A)/d≤s*(2+A/d) := by
  have hA : A<d*(A/d+1) := by
    have hm:=Nat.mod_lt A hd
    have he:=Nat.mod_add_div A d
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have hprod := Nat.mul_lt_mul_of_pos_left hA hs
  have hdiv : (s*A)/d<s*(A/d+1) := by
    apply (Nat.div_lt_iff_lt_mul hd).mpr
    calc
      s*A<s*(d*(A/d+1)) := hprod
      _ = _ := by ring
  rw [Nat.mul_add,Nat.mul_one] at hdiv
  rw [Nat.mul_add]
  omega

lemma scaledYs_card_le {g c H K e a b d s : ℕ} (hd : 0<d) (hs : 1≤s) :
    (scaledYs g c H K e a b d s).card≤
      (extResidues d K e a b).card*(s*ticketWeight g H d) := by
  classical
  let lo:=c-H*(s*(g.sqrt+1))-d
  let hi:=c+H*(s*(g.sqrt+1))
  let Y:=fun r=>(Icc lo hi).filter fun y=>y%d=r
  let R:=extResidues d K e a b
  have hrep : scaledYs g c H K e a b d s=R.biUnion Y := by
    ext y
    constructor
    · intro hy
      obtain ⟨hI,hr⟩:=mem_filter.mp hy
      exact mem_biUnion.mpr ⟨y%d,hr,mem_filter.mpr ⟨hI,rfl⟩⟩
    · intro hy
      obtain ⟨r,hr,hyR⟩:=mem_biUnion.mp hy
      obtain ⟨hI,he⟩:=mem_filter.mp hyR
      exact mem_filter.mpr ⟨hI,by rw [he]; exact hr⟩
  rw [hrep]
  apply (Finset.card_biUnion_le).trans
  have hspan : hi-lo≤2*H*(s*(g.sqrt+1))+d := by
    rw [show 2*H*(s*(g.sqrt+1))=2*(H*(s*(g.sqrt+1))) by ring]
    dsimp [lo,hi]
    omega
  have hscale : 2+(2*H*(s*(g.sqrt+1)))/d≤s*ticketWeight g H d := by
    unfold ticketWeight
    rw [show 2*H*(s*(g.sqrt+1))=s*(2*H*(g.sqrt+1)) by ring]
    exact scaled_div_weight hd hs
  calc
    _ ≤ ∑ r∈R,(2+(2*H*(s*(g.sqrt+1)))/d) := sum_le_sum (fun r _=>residue_interval_card hd hspan)
    _ ≤ ∑ r∈R,(s*ticketWeight g H d) := sum_le_sum (fun _ _=>hscale)
    _ = R.card*(s*ticketWeight g H d) := by simp

theorem scaledTicketPool_card {g c H K e a b D s : ℕ} {E : Finset ℕ}
    (hs : 1≤s) (hD : 0<D) (he : e∈E) (hDe : D≤e) :
    (scaledTicketPool g c H K e a b s E).card≤
       s*(∑ d∈allowedSteps g E,min (d/Nat.gcd d K) (g/D)*ticketWeight g H d) := by
  classical
  unfold scaledTicketPool
  apply Finset.card_biUnion_le.trans
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro d hd
  have hdp := (mem_Icc.mp (mem_filter.mp hd).1).1
  have hq := quotient_bound_from_step hdp hD hDe ((mem_filter.mp hd).2 e he)
  have hr := extResidues_card_le (d:=d) (K:=K) (e:=e) (a:=a) (b:=b) hdp
  have hr' : (extResidues d K e a b).card≤min (d/Nat.gcd d K) (g/D) := by
    omega
  calc
    _ ≤ (scaledYs g c H K e a b d s).card := Finset.card_image_le
    _ ≤ (extResidues d K e a b).card*(s*ticketWeight g H d) := scaledYs_card_le hdp hs
    _ ≤ (min (d/Nat.gcd d K) (g/D))*(s*ticketWeight g H d) := Nat.mul_le_mul_right _ hr'
    _ = _ := by ring

end SimonovitsSos
