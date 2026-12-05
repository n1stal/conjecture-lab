module
public import SSExtTicketGeometry

@[expose] public section

namespace SimonovitsSos
open Finset Erdos272Prior
open scoped Classical

noncomputable def extResidues (d K e a b : ℕ) : Finset ℕ :=
  (range d).filter fun r=>r%Nat.gcd d K=a%Nat.gcd d K ∧ r%Nat.gcd d e=b%Nat.gcd d e

noncomputable def extYs (n c H K e a b d : ℕ) : Finset ℕ :=
  (Icc (c-H*(n.sqrt+1)-d) (c+H*(n.sqrt+1))).filter fun y=>y%d∈extResidues d K e a b

noncomputable def extTicketPool (n c H K e a b : ℕ) (E : Finset ℕ) : Finset (ℕ×ℕ) :=
  (allowedSteps n E).biUnion fun d=>(extYs n c H K e a b d).image fun y=>(d,y)

lemma residueClass_card {d g a : ℕ} (hg : 0<g) (hgd : g∣d) :
    ((range d).filter fun r=>r%g=a%g).card≤d/g := by
  have hcount : ((range d).filter fun r=>r%g=a%g).card≤(range (d/g)).card := by
    apply card_le_card_of_injOn (fun r : ℕ=>r/g)
    · intro r hr
      have hrd:=mem_range.mp (mem_filter.mp hr).1
      apply mem_range.mpr
      apply (Nat.div_lt_iff_lt_mul hg).mpr
      rw [Nat.div_mul_cancel hgd]
      exact hrd
    · intro r hr s hs he
      have hmr:=(mem_filter.mp hr).2
      have hms:=(mem_filter.mp hs).2
      have hq1:=Nat.mod_add_div r g
      have hq2:=Nat.mod_add_div s g
      change r/g=s/g at he
      rw [hmr,he] at hq1
      rw [hms] at hq2
      omega
  simpa using hcount

lemma extResidues_card_le {d K e a b : ℕ} (hd : 0<d) :
    (extResidues d K e a b).card≤min (d/Nat.gcd d K) (d/Nat.gcd d e) := by
  have h1 : extResidues d K e a b⊆(range d).filter (fun r=>r%Nat.gcd d K=a%Nat.gcd d K) := by
    intro r hr
    exact mem_filter.mpr ⟨(mem_filter.mp hr).1,(mem_filter.mp hr).2.1⟩
  have h2 : extResidues d K e a b⊆(range d).filter (fun r=>r%Nat.gcd d e=b%Nat.gcd d e) := by
    intro r hr
    exact mem_filter.mpr ⟨(mem_filter.mp hr).1,(mem_filter.mp hr).2.2⟩
  exact le_min ((card_le_card h1).trans
      (residueClass_card (Nat.gcd_pos_of_pos_left K hd) (Nat.gcd_dvd_left d K)))
    ((card_le_card h2).trans
      (residueClass_card (Nat.gcd_pos_of_pos_left e hd) (Nat.gcd_dvd_left d e)))

lemma residue_interval_card {lo hi w d r : ℕ} (hd : 0<d) (hspan : hi-lo≤w+d) :
    ((Icc lo hi).filter fun y=>y%d=r).card≤2+w/d := by
  classical
  let G := (Icc lo hi).filter fun y=>y%d=r
  change G.card≤_
  by_cases hG : G.Nonempty
  · let v:=G.min' hG
    have hv : v∈G := Finset.min'_mem _ _
    have hvr := (mem_filter.mp hv).2
    have hvlo := (mem_Icc.mp (mem_filter.mp hv).1).1
    have hcount : G.card≤(range (2+w/d)).card := by
      apply card_le_card_of_injOn (fun y : ℕ=>(y-v)/d)
      · intro y hy
        have hxy := Finset.min'_le G _ hy
        have hyv := (mem_Icc.mp (mem_filter.mp hy).1).2
        have hdiff : y-v≤w+d := by omega
        have hle : (y-v)/d*d≤w+d := (Nat.div_mul_le_self (y-v) d).trans hdiff
        have hlt : (y-v)/d<2+w/d := by
          by_contra hh
          have hmul := Nat.mul_le_mul_right d (show 2+w/d≤(y-v)/d by omega)
          have hm:=Nat.mod_lt w hd
          have he:=Nat.mod_add_div w d
          nlinarith
        exact mem_range.mpr hlt
      · intro y hy z hz heq
        have hy0 := Finset.min'_le G _ hy
        have hz0 := Finset.min'_le G _ hz
        have hym:=(mem_filter.mp hy).2
        have hzm:=(mem_filter.mp hz).2
        have hydiv : d∣y-v := (Nat.modEq_iff_dvd' hy0).mp (show v≡y [MOD d] from hvr.trans hym.symm)
        have hzdiv : d∣z-v := (Nat.modEq_iff_dvd' hz0).mp (show v≡z [MOD d] from hvr.trans hzm.symm)
        have h1:=Nat.div_mul_cancel hydiv
        have h2:=Nat.div_mul_cancel hzdiv
        change (y-v)/d=(z-v)/d at heq
        rw [heq] at h1
        omega
    simpa using hcount
  · rw [not_nonempty_iff_eq_empty.mp hG,card_empty]
    exact Nat.zero_le _

lemma extYs_card_le {n c H K e a b d : ℕ} (hd : 0<d) :
    (extYs n c H K e a b d).card≤
      (extResidues d K e a b).card*ticketWeight n H d := by
  classical
  let lo:=c-H*(n.sqrt+1)-d
  let hi:=c+H*(n.sqrt+1)
  let Y:=fun r=>(Icc lo hi).filter fun y=>y%d=r
  let R:=extResidues d K e a b
  have hrep : extYs n c H K e a b d=R.biUnion Y := by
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
  have hspan : hi-lo≤2*H*(n.sqrt+1)+d := by
    rw [show 2*H*(n.sqrt+1)=2*(H*(n.sqrt+1)) by ring]
    dsimp [lo,hi]
    omega
  calc
    _ ≤ ∑ r∈R,ticketWeight n H d := sum_le_sum (fun r _=>residue_interval_card hd hspan)
    _ = R.card*ticketWeight n H d := by simp

lemma quotient_bound_from_step {n d e D : ℕ} (hd : 0<d) (hD : 0<D)
    (hDe : D≤e) (hle : d*e≤n*Nat.gcd d e) :
    d/Nat.gcd d e≤n/D := by
  let g:=Nat.gcd d e
  have hg : 0<g := Nat.gcd_pos_of_pos_left e hd
  have hgdiv : g∣d := Nat.gcd_dvd_left d e
  have heq : d/g*g=d := Nat.div_mul_cancel hgdiv
  have hq : (d/g*e)*g≤n*g := by
    calc
      _ = (d/g*g)*e := by ring
      _ = d*e := by rw [heq]
      _ ≤ _ := hle
  have hqe : d/g*e≤n := Nat.le_of_mul_le_mul_right hq hg
  exact (Nat.le_div_iff_mul_le hD).mpr ((Nat.mul_le_mul_left (d/g) hDe).trans hqe)

theorem extTicketPool_card {n c H K e a b D : ℕ} {E : Finset ℕ}
    (hD : 0<D) (he : e∈E) (hDe : D≤e) :
    (extTicketPool n c H K e a b E).card≤
       ∑ d∈allowedSteps n E,min (d/Nat.gcd d K) (n/D)*ticketWeight n H d := by
  classical
  unfold extTicketPool
  apply Finset.card_biUnion_le.trans
  apply sum_le_sum
  intro d hd
  have hdp := (mem_Icc.mp (mem_filter.mp hd).1).1
  have hq := quotient_bound_from_step hdp hD hDe ((mem_filter.mp hd).2 e he)
  have hr := extResidues_card_le (d:=d) (K:=K) (e:=e) (a:=a) (b:=b) hdp
  have hr' : (extResidues d K e a b).card≤min (d/Nat.gcd d K) (n/D) := by
    omega
  exact Finset.card_image_le.trans ((extYs_card_le hdp).trans (Nat.mul_le_mul_right _ hr'))

lemma extResidues_of_modEq {d K e a b y : ℕ} (hd : 0<d)
    (hK : y≡a [MOD Nat.gcd d K]) (he : y≡b [MOD Nat.gcd d e]) :
    y%d∈extResidues d K e a b := by
  refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hd),?_,?_⟩
  · rw [Nat.mod_mod_of_dvd y (Nat.gcd_dvd_left d K)]
    exact hK
  · rw [Nat.mod_mod_of_dvd y (Nat.gcd_dvd_left d e)]
    exact he

end SimonovitsSos
