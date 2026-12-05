module
public import SSExtSaturationNum
@[expose] public section
namespace SimonovitsSos
open Finset Erdos272Prior
open scoped Classical

def satCenter (n : ℕ) : ℕ := n/2+1
def satRow (c d : ℕ) (z : ℕ×ℕ) : Finset ℕ :=
  natAP (c-d*z.1) d (z.1+z.2+1)
def satLine (k n d : ℕ) : Finset (Finset ℕ) :=
  (satParams k n d).image (satRow (satCenter n) d)
def satFamily (k n : ℕ) : Finset (Finset ℕ) :=
  (Icc 1 n.sqrt).biUnion (satLine k n)

theorem sat_param_iff {k n d : ℕ} {z : ℕ×ℕ} : z ∈ satParams k n d ↔
    z.1<satQ n d ∧ z.2<satQ n d ∧ k*d≤z.1 ∧ k*d≤z.2 ∧ k*n.sqrt≤max z.1 z.2 := by
  simp [satParams, and_assoc]

theorem sat_extent {n d a : ℕ} (hd : 0<d) (h : a<satQ n d) :
    d*a < satCenter n ∧ satCenter n+d*a ≤ n := by
  have h' : 2*(a+1)≤n/d := by dsimp [satQ] at h; omega
  have hq := (Nat.mul_le_mul_right d h').trans (Nat.div_mul_le_self _ _)
  have hs : 2*(d*a)+2*d≤n := by nlinarith
  unfold satCenter
  omega

theorem sat_row_ground {k n d : ℕ} {z : ℕ×ℕ} (hd : 0<d) (hz : z ∈ satParams k n d) :
    satRow (satCenter n) d z ⊆ Icc 1 n := by
  obtain ⟨hz1,hz2,_⟩ := sat_param_iff.mp hz
  obtain ⟨hl,_⟩ := sat_extent hd hz1
  obtain ⟨_,hr⟩ := sat_extent hd hz2
  intro x hx
  obtain ⟨i,hi,hx⟩:=mem_natAP.mp hx
  have hidx := Nat.mul_le_mul_right d (show i≤z.1+z.2 by omega)
  rw [Nat.add_mul, Nat.mul_comm z.1 d, Nat.mul_comm z.2 d] at hidx
  exact mem_Icc.mpr (by omega)

theorem sat_row_step {k n d : ℕ} {z : ℕ×ℕ} (hk : 2≤k) (hd : 0<d)
    (hz : z∈satParams k n d) : HasStep (satRow (satCenter n) d z) d := by
  have hcard : (satRow (satCenter n) d z).card=z.1+z.2+1 := natAP_card hd
  have hz1 := (sat_param_iff.mp hz).2.2.1
  have hpos:=Nat.mul_pos (show 0<k by omega) hd
  let a:=satCenter n-d*z.1
  refine ⟨hd,by omega,a%d,a/d,Nat.mod_lt _ hd,?_⟩
  rw [hcard]
  change natAP a d _ = natAP (a%d+d*(a/d)) d _
  rw [Nat.mod_add_div]

theorem sat_row_inj {k n d : ℕ} (hd : 0<d) :
    Set.InjOn (satRow (satCenter n) d) (satParams k n d : Set (ℕ×ℕ)) := by
  rintro z hz w hw he
  let c:=satCenter n
  have hlz := (sat_extent hd (sat_param_iff.mp hz).1).1
  have hlw := (sat_extent hd (sat_param_iff.mp hw).1).1
  have minmem (v : ℕ×ℕ) : c-d*v.1 ∈ satRow c d v :=
    mem_natAP.mpr ⟨0,by omega,by simp⟩
  have h1 : c-d*z.1 ∈ satRow c d w := he ▸ minmem z
  have h2 : c-d*w.1 ∈ satRow c d z := he.symm ▸ minmem w
  obtain ⟨i,_,hi⟩:=mem_natAP.mp h1
  obtain ⟨j,_,hj⟩:=mem_natAP.mp h2
  change d*z.1<c at hlz
  change d*w.1<c at hlw
  have eqmul : d*z.1=d*w.1 := by omega
  have eql := Nat.eq_of_mul_eq_mul_left hd eqmul
  have eqcard := congrArg Finset.card he
  change (natAP _ d (z.1+z.2+1)).card = (natAP _ d (w.1+w.2+1)).card at eqcard
  rw [natAP_card hd,natAP_card hd] at eqcard
  exact Prod.ext eql (by omega)

theorem sat_family_card {k n : ℕ} (hk : 2≤k) : (satFamily k n).card =
    ∑ d∈Icc 1 n.sqrt,(satParams k n d).card := by
  classical
  unfold satFamily
  rw [Finset.card_biUnion]
  · apply sum_congr rfl
    intro d hd
    apply card_image_of_injOn
    exact sat_row_inj (mem_Icc.mp hd).1
  · intro d hd e he hne
    apply Finset.disjoint_left.mpr
    intro S hS hT
    obtain ⟨z,hz,ez⟩:=mem_image.mp hS
    obtain ⟨w,hw,ew⟩:=mem_image.mp hT
    have hz' : HasStep S d := ez ▸ sat_row_step hk (mem_Icc.mp hd).1 hz
    have hw' : HasStep S e := ew ▸ sat_row_step hk (mem_Icc.mp he).1 hw
    exact hne (hasStep_unique hz' hw')

/-- Coordinates in either half of a centered native interval. -/
theorem sat_right_mem {c d a : ℕ} {z : ℕ×ℕ} (hc : d*z.1≤c) (hr : a≤z.2) :
    c+d*a ∈ satRow c d z := by
  apply mem_natAP.mpr
  refine ⟨z.1+a,by omega,?_⟩
  rw [Nat.add_mul,Nat.mul_comm z.1 d,Nat.mul_comm a d]
  omega

theorem sat_left_mem {c d a : ℕ} {z : ℕ×ℕ} (hc : d*z.1≤c) (hl : a≤z.1) :
    c-d*a ∈ satRow c d z := by
  apply mem_natAP.mpr
  refine ⟨z.1-a,by omega,?_⟩
  rw [Nat.sub_mul,Nat.mul_comm z.1 d,Nat.mul_comm a d]
  have ht := Nat.mul_le_mul_left d hl
  omega

theorem sat_cross_left {c d e k : ℕ} {z w : ℕ×ℕ} (hd : 0<d) (he : 0<e)
    (hz : d*z.1≤c) (hw : e*w.1≤c) (hL : k*e≤z.1) (hL' : k*d≤w.1) :
    k≤(satRow c d z ∩ satRow c e w).card := by
  let f := fun i : ℕ => c-d*(i*e)
  have hhi {i : ℕ} (hi : i<k) : d*(i*e)≤c :=
    (Nat.mul_le_mul_left d ((Nat.mul_le_mul_right e (Nat.le_of_lt hi)).trans hL)).trans hz
  have hin : Set.InjOn f (range k : Set ℕ) := by
    intro i hi j hj eq
    have hx:=hhi (mem_range.mp hi)
    have hy:=hhi (mem_range.mp hj)
    change c-d*(i*e)=c-d*(j*e) at eq
    apply Nat.eq_of_mul_eq_mul_right he
    apply Nat.eq_of_mul_eq_mul_left hd
    omega
  have hsub : (range k).image f ⊆ satRow c d z ∩ satRow c e w := by
    intro x hx
    obtain ⟨i,hi,rfl⟩:=mem_image.mp hx
    have hik: i≤k := Nat.le_of_lt (mem_range.mp hi)
    apply mem_inter.mpr
    constructor
    · exact sat_left_mem hz ((Nat.mul_le_mul_right e hik).trans hL)
    · change c-d*(i*e)∈_
      rw [show d*(i*e)=e*(i*d) by ring]
      exact sat_left_mem hw ((Nat.mul_le_mul_right d hik).trans hL')
  simpa only [card_image_of_injOn hin,card_range] using (card_le_card hsub)

theorem sat_cross_right {c d e k : ℕ} {z w : ℕ×ℕ} (hd : 0<d) (he : 0<e)
    (hz : d*z.1≤c) (hw : e*w.1≤c) (hR : k*e≤z.2) (hR' : k*d≤w.2) :
    k≤(satRow c d z ∩ satRow c e w).card := by
  have hsub : natAP c (d*e) k ⊆ satRow c d z ∩ satRow c e w := by
    intro x hx
    obtain ⟨i,hi,eq⟩:=mem_natAP.mp hx
    subst x
    have hik := Nat.le_of_lt hi
    apply mem_inter.mpr
    constructor
    · rw [show i*(d*e)=d*(i*e) by ring]
      exact sat_right_mem hz ((Nat.mul_le_mul_right e hik).trans hR)
    · rw [show i*(d*e)=e*(i*d) by ring]
      exact sat_right_mem hw ((Nat.mul_le_mul_right d hik).trans hR')
  simpa only [natAP_card (Nat.mul_pos hd he)] using (card_le_card hsub)

private theorem sat_cross_le {n k d e : ℕ} {z w : ℕ×ℕ} (hd : 0<d) (he : 0<e)
    (hde : d≤e) (heH : e≤n.sqrt) (hZ : z∈satParams k n d) (hW : w∈satParams k n e) :
    k≤(satRow (satCenter n) d z ∩ satRow (satCenter n) e w).card := by
  obtain ⟨z1,_,_,_,zm⟩:=sat_param_iff.mp hZ
  obtain ⟨w1,_,wL,wR,_⟩:=sat_param_iff.mp hW
  have hz := Nat.le_of_lt (sat_extent hd z1).1
  have hw := Nat.le_of_lt (sat_extent he w1).1
  have hzM := (Nat.mul_le_mul_left k heH).trans zm
  have hWk := Nat.mul_le_mul_left k hde
  by_cases hl : k*e≤z.1
  · exact sat_cross_left hd he hz hw hl (hWk.trans wL)
  · have hr : k*e≤z.2 := by omega
    exact sat_cross_right hd he hz hw hr (hWk.trans wR)

theorem sat_family_ok {k n : ℕ} (hk : 2≤k) : AdmissibleK k n (satFamily k n) := by
  classical
  have repr {S : Finset ℕ} (h : S∈satFamily k n) :
      ∃ d∈Icc 1 n.sqrt, ∃ z∈satParams k n d, satRow (satCenter n) d z=S := by
    obtain ⟨d,hd,hS⟩:=mem_biUnion.mp h
    obtain ⟨z,hz,he⟩:=mem_image.mp hS
    exact ⟨d,hd,z,hz,he⟩
  have hsize {S T : Finset ℕ} (hS : S∈satFamily k n) (hT : T∈satFamily k n) :
      k≤(S∩T).card := by
    obtain ⟨d,hd,z,hz,rfl⟩:=repr hS
    obtain ⟨e,he,w,hw,rfl⟩:=repr hT
    rcases Nat.le_total d e with h | h
    · exact sat_cross_le (mem_Icc.mp hd).1 (mem_Icc.mp he).1 h (mem_Icc.mp he).2 hz hw
    · rw [Finset.inter_comm]
      exact sat_cross_le (mem_Icc.mp he).1 (mem_Icc.mp hd).1 h (mem_Icc.mp hd).2 hw hz
  have hprog {S : Finset ℕ} (h : S∈satFamily k n) : IsProg S := by
    obtain ⟨d,hd,z,hz,rfl⟩:=repr h
    exact hasStep_prog (sat_row_step hk (mem_Icc.mp hd).1 hz)
  refine ⟨⟨?_,?_⟩,fun S hS T hT _=> hsize hS hT⟩
  · intro S hS
    obtain ⟨d,hd,z,hz,rfl⟩:=repr hS
    exact mem_powerset.mpr (sat_row_ground (mem_Icc.mp hd).1 hz)
  · intro S hS T hT _
    exact ap_inter_positive (hprog hS) (hprog hT) (hk.trans (hsize hS hT))

end SimonovitsSos
