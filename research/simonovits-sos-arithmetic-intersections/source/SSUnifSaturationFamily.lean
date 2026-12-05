module
public import SSUnifSaturationNum
@[expose] public section
namespace SimonovitsSos
open Finset Erdos272Prior
open scoped Classical

def uSatLine (k n d : ℕ) : Finset (Finset ℕ) :=
  (uSatParams k n d).image (satRow (satCenter n) d)
def uSatFamily (k n : ℕ) : Finset (Finset ℕ) :=
  (Icc 1 (uSatCut k n)).biUnion (uSatLine k n)

theorem us_param_iff {k n d : ℕ} {z : ℕ×ℕ} : z ∈ uSatParams k n d ↔
    z.1<satQ n d ∧ z.2<satQ n d ∧ k*d≤z.1 ∧ k*d≤z.2 ∧ k*(uSatCut k n)≤max z.1 z.2 := by
  simp [uSatParams, and_assoc]

theorem us_row_ground {k n d : ℕ} {z : ℕ×ℕ} (hd : 0<d) (hz : z ∈ uSatParams k n d) :
    satRow (satCenter n) d z ⊆ Icc 1 n := by
  obtain ⟨hz1,hz2,_⟩ := us_param_iff.mp hz
  obtain ⟨hl,_⟩ := sat_extent hd hz1
  obtain ⟨_,hr⟩ := sat_extent hd hz2
  intro x hx
  obtain ⟨i,hi,hx⟩:=mem_natAP.mp hx
  have hidx := Nat.mul_le_mul_right d (show i≤z.1+z.2 by omega)
  rw [Nat.add_mul, Nat.mul_comm z.1 d, Nat.mul_comm z.2 d] at hidx
  exact mem_Icc.mpr (by omega)

theorem us_row_step {k n d : ℕ} {z : ℕ×ℕ} (hk : 2≤k) (hd : 0<d)
    (hz : z∈uSatParams k n d) : HasStep (satRow (satCenter n) d z) d := by
  have hcard : (satRow (satCenter n) d z).card=z.1+z.2+1 := natAP_card hd
  have hz1 := (us_param_iff.mp hz).2.2.1
  have hpos:=Nat.mul_pos (show 0<k by omega) hd
  let a:=satCenter n-d*z.1
  refine ⟨hd,by omega,a%d,a/d,Nat.mod_lt _ hd,?_⟩
  rw [hcard]
  change natAP a d _ = natAP (a%d+d*(a/d)) d _
  rw [Nat.mod_add_div]

theorem us_row_inj {k n d : ℕ} (hd : 0<d) :
    Set.InjOn (satRow (satCenter n) d) (uSatParams k n d : Set (ℕ×ℕ)) := by
  rintro z hz w hw he
  let c:=satCenter n
  have hlz := (sat_extent hd (us_param_iff.mp hz).1).1
  have hlw := (sat_extent hd (us_param_iff.mp hw).1).1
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

theorem us_family_card {k n : ℕ} (hk : 2≤k) : (uSatFamily k n).card =
    ∑ d∈Icc 1 (uSatCut k n),(uSatParams k n d).card := by
  classical
  unfold uSatFamily
  rw [Finset.card_biUnion]
  · apply sum_congr rfl
    intro d hd
    apply card_image_of_injOn
    exact us_row_inj (mem_Icc.mp hd).1
  · intro d hd e he hne
    apply Finset.disjoint_left.mpr
    intro S hS hT
    obtain ⟨z,hz,ez⟩:=mem_image.mp hS
    obtain ⟨w,hw,ew⟩:=mem_image.mp hT
    have hz' : HasStep S d := ez ▸ us_row_step hk (mem_Icc.mp hd).1 hz
    have hw' : HasStep S e := ew ▸ us_row_step hk (mem_Icc.mp he).1 hw
    exact hne (hasStep_unique hz' hw')

private theorem us_cross_le {n k d e : ℕ} {z w : ℕ×ℕ} (hd : 0<d) (he : 0<e)
    (hde : d≤e) (heH : e≤(uSatCut k n)) (hZ : z∈uSatParams k n d) (hW : w∈uSatParams k n e) :
    k≤(satRow (satCenter n) d z ∩ satRow (satCenter n) e w).card := by
  obtain ⟨z1,_,_,_,zm⟩:=us_param_iff.mp hZ
  obtain ⟨w1,_,wL,wR,_⟩:=us_param_iff.mp hW
  have hz := Nat.le_of_lt (sat_extent hd z1).1
  have hw := Nat.le_of_lt (sat_extent he w1).1
  have hzM := (Nat.mul_le_mul_left k heH).trans zm
  have hWk := Nat.mul_le_mul_left k hde
  by_cases hl : k*e≤z.1
  · exact sat_cross_left hd he hz hw hl (hWk.trans wL)
  · have hr : k*e≤z.2 := by omega
    exact sat_cross_right hd he hz hw hr (hWk.trans wR)

theorem us_family_ok {k n : ℕ} (hk : 2≤k) : AdmissibleK k n (uSatFamily k n) := by
  classical
  have repr {S : Finset ℕ} (h : S∈uSatFamily k n) :
      ∃ d∈Icc 1 (uSatCut k n), ∃ z∈uSatParams k n d, satRow (satCenter n) d z=S := by
    obtain ⟨d,hd,hS⟩:=mem_biUnion.mp h
    obtain ⟨z,hz,he⟩:=mem_image.mp hS
    exact ⟨d,hd,z,hz,he⟩
  have hsize {S T : Finset ℕ} (hS : S∈uSatFamily k n) (hT : T∈uSatFamily k n) :
      k≤(S∩T).card := by
    obtain ⟨d,hd,z,hz,rfl⟩:=repr hS
    obtain ⟨e,he,w,hw,rfl⟩:=repr hT
    rcases Nat.le_total d e with h | h
    · exact us_cross_le (mem_Icc.mp hd).1 (mem_Icc.mp he).1 h (mem_Icc.mp he).2 hz hw
    · rw [Finset.inter_comm]
      exact us_cross_le (mem_Icc.mp he).1 (mem_Icc.mp hd).1 h (mem_Icc.mp hd).2 hw hz
  have hprog {S : Finset ℕ} (h : S∈uSatFamily k n) : IsProg S := by
    obtain ⟨d,hd,z,hz,rfl⟩:=repr h
    exact hasStep_prog (us_row_step hk (mem_Icc.mp hd).1 hz)
  refine ⟨⟨?_,?_⟩,fun S hS T hT _=> hsize hS hT⟩
  · intro S hS
    obtain ⟨d,hd,z,hz,rfl⟩:=repr hS
    exact mem_powerset.mpr (us_row_ground (mem_Icc.mp hd).1 hz)
  · intro S hS T hT _
    exact ap_inter_positive (hprog hS) (hprog hT) (hk.trans (hsize hS hT))

end SimonovitsSos

