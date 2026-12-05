module
public import SSNearBuckets
public import SSArithmeticDirections
@[expose] public section

namespace SimonovitsSos
open Finset
open scoped Classical
namespace NearModel

lemma window_span {h : ℕ} {q : Key} {x y : ℕ} (hd : 0<q.1)
    (hx : x∈window h q) (hy : y∈window h q) : y-x<q.1*(3*h) := by
  obtain ⟨i,hi,hib,hix⟩:=mem_nativeAP.mp hx
  obtain ⟨j,hj,hjb,hjy⟩:=mem_nativeAP.mp hy
  have hij : j-i<3*h := by omega
  rw [hix,hjy,Nat.add_sub_add_left,←Nat.mul_sub]
  exact Nat.mul_lt_mul_of_pos_left hij hd

lemma lcm_eq_quot_times {d e : ℕ} (hd : 0<d) : e*(d/Nat.gcd d e)=Nat.lcm d e := by
  have hg : 0<Nat.gcd d e := Nat.gcd_pos_of_pos_left e hd
  apply Nat.eq_of_mul_eq_mul_right hg
  calc
    e*(d/Nat.gcd d e)*Nat.gcd d e = e*((d/Nat.gcd d e)*Nat.gcd d e) := by ring
    _=e*d := by rw [Nat.div_mul_cancel (Nat.gcd_dvd_left d e)]
    _=Nat.lcm d e * Nat.gcd d e := by rw [Nat.mul_comm (Nat.lcm d e),Nat.gcd_mul_lcm,Nat.mul_comm]

lemma windows_quot_from_two {h : ℕ} {q p : Key} (hq : 0<q.1) (hp : 0<p.1)
    (htwo : 2≤(window h q∩window h p).card) : q.1/Nat.gcd q.1 p.1≤3*h := by
  obtain ⟨u,hu,v,hv,huv⟩:=Finset.one_lt_card.mp (by omega : 1<(window h q∩window h p).card)
  let x:=min u v
  let y:=max u v
  have hxy : x<y := by dsimp [x,y];omega
  have hx : x∈window h q∩window h p := by
    dsimp [x]
    rcases le_total u v with h|h
    · simpa [min_eq_left h] using hu
    · simpa [min_eq_right h] using hv
  have hy : y∈window h q∩window h p := by
    dsimp [y]
    rcases le_total u v with h|h
    · simpa [max_eq_right h] using hv
    · simpa [max_eq_left h] using hu
  have hdq : q.1∣y-x := native_dvd_diff (Finset.mem_inter.mp hx).1 (Finset.mem_inter.mp hy).1 hxy.le
  have hdp : p.1∣y-x := native_dvd_diff (Finset.mem_inter.mp hx).2 (Finset.mem_inter.mp hy).2 hxy.le
  have hL : Nat.lcm q.1 p.1∣y-x := Nat.lcm_dvd hdq hdp
  have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hxy) hL
  have hspan := window_span hp (Finset.mem_inter.mp hx).2 (Finset.mem_inter.mp hy).2
  have heq:=lcm_eq_quot_times (d:=q.1) (e:=p.1) hq
  rw [←heq] at hle
  exact Nat.le_of_mul_le_mul_left (hle.trans hspan.le) hp

/-- A set of directions occurring in grid windows uses at most 2n/h steps. -/
lemma directions_weight_bound {n h : ℕ} {G : Finset (Finset ℕ)} (M : NearModel G)
    (hG : Admissible n G) (hh : 64≤h) (hband : InBand G h)
    {K : Finset Key} (hK : K⊆M.keys h) : h*(directions K).card≤2*n := by
  have hsub : directions K⊆Icc 1 (2*n/h) := by
    intro d hd
    obtain ⟨q,hq,hdq⟩:=Finset.mem_image.mp hd
    have hs:=M.mk_key_stats hG hh hband (hK hq)
    rw [←hdq]
    exact Finset.mem_Icc.mpr ⟨by omega,(Nat.le_div_iff_mul_le (by omega : 0<h)).mpr hs.2.2.1⟩
  have hc:=Finset.card_le_card hsub
  have hc' : (directions K).card≤2*n/h := by simpa using hc
  have hm:=Nat.mul_le_mul_left h hc'
  exact hm.trans (by simpa [Nat.mul_comm] using Nat.div_mul_le_self (2*n) h)

lemma heavy_directions_bound {n h : ℕ} {G : Finset (Finset ℕ)} (M : NearModel G)
    (hG : Admissible n G) (hh : 64≤h) (hband : InBand G h) :
    (directions (M.heavy h)).card≤12*h := by
  have h:=directions_le (H:=3*h) (by omega) (directions (M.heavy h)) (by
    intro d hd
    obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hd
    exact (M.mk_key_stats hG hh hband (Finset.mem_filter.mp hq).1).1) (by
    intro d hd e he
    obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hd
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp he
    exact windows_quot_from_two (M.mk_key_stats hG hh hband (Finset.mem_filter.mp hq).1).1
      (M.mk_key_stats hG hh hband (Finset.mem_filter.mp hp).1).1 (M.heavy_windows_two hG hh hband hq hp))
  omega

lemma heavy_same_dir_compare {n h : ℕ} {G : Finset (Finset ℕ)} (M : NearModel G)
    (hG : Admissible n G) (hh : 64≤h) (hmod : 8∣h) (hband : InBand G h)
    {q p : Key} (hq : q∈M.heavy h) (hp : p∈M.heavy h) (hdir : q.1=p.1) :
    q.2.1=p.2.1 ∧ q.2.2≤p.2.2+24 ∧ p.2.2≤q.2.2+24 := by
  have htwo:=M.heavy_windows_two hG hh hband hq hp
  have hqstats:=M.mk_key_stats hG hh hband (Finset.mem_filter.mp hq).1
  have hpstats:=M.mk_key_stats hG hh hband (Finset.mem_filter.mp hp).1
  obtain ⟨x,hx⟩:=Finset.card_pos.mp (by omega : 0<(window h q∩window h p).card)
  have hxq:=native_index hqstats.1 hqstats.2.1 (Finset.mem_inter.mp hx).1
  have hxp:=native_index hpstats.1 hpstats.2.1 (Finset.mem_inter.mp hx).2
  rw [hdir] at hxq
  have hw : 0<h/8 := by omega
  have hh8 : 3*h=24*(h/8) := by
    have hh' := Nat.div_mul_cancel hmod
    omega
  refine ⟨hxq.1.symm.trans hxp.1,?_,?_⟩
  · by_contra hn
    have hmul:=Nat.mul_le_mul_right (h/8) (show p.2.2+24≤q.2.2 by omega)
    rw [Nat.add_mul] at hmul
    omega
  · by_contra hn
    have hmul:=Nat.mul_le_mul_right (h/8) (show q.2.2+24≤p.2.2 by omega)
    rw [Nat.add_mul] at hmul
    omega

/-- At most 49 heavy bins in any one direction. The constants deliberately
    allow a symmetric interval around an arbitrary reference bin. -/
lemma heavy_dir_card_bound {n h d : ℕ} {G : Finset (Finset ℕ)} (M : NearModel G)
    (hG : Admissible n G) (hh : 64≤h) (hmod : 8∣h) (hband : InBand G h) :
    (dirKeys (M.heavy h) d).card≤49 := by
  let B:=dirKeys (M.heavy h) d
  by_cases hB : B.Nonempty
  · obtain ⟨q0,hq0⟩:=hB
    have hq0' := Finset.mem_filter.mp hq0
    have compare : ∀ q∈B,q.2.1=q0.2.1 ∧ q.2.2≤q0.2.2+24 ∧ q0.2.2≤q.2.2+24 := by
      intro q hq
      obtain ⟨hqH,hqd⟩:=Finset.mem_filter.mp hq
      exact M.heavy_same_dir_compare hG hh hmod hband hqH hq0'.1 (hqd.trans hq0'.2.symm)
    have hc := Finset.card_le_card_of_injOn (fun q : Key=>q.2.2) (s:=B)
      (t:=Icc (q0.2.2-24) (q0.2.2+24)) (by
        intro q hq
        have hc:=compare q hq
        apply Finset.mem_Icc.mpr
        change q0.2.2-24≤q.2.2 ∧ q.2.2≤q0.2.2+24
        exact ⟨by omega,hc.2.1⟩) (by
        intro q hq p hp hqp
        have hqd : q.1=d := (Finset.mem_filter.mp hq).2
        have hpd : p.1=d := (Finset.mem_filter.mp hp).2
        exact Prod.ext (hqd.trans hpd.symm) (Prod.ext ((compare q hq).1.trans (compare p hp).1.symm) hqp))
    change B.card≤49
    have hI : (Icc (q0.2.2-24) (q0.2.2+24)).card≤49 := by rw [Nat.card_Icc];omega
    exact hc.trans hI
  · have he : B=∅ := Finset.not_nonempty_iff_eq_empty.mp hB
    change B.card≤49
    simp [he]

end NearModel
end SimonovitsSos
