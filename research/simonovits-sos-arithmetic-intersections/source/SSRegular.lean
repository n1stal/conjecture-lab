module
public import SSPencil
@[expose] public section
namespace SimonovitsSos
open Finset Erdos272Prior
open scoped Classical

/-- A shared-core row with progression trace has a canonical first-neighbour
distance, a direction for an anchored progression reaching its gap witness,
and two signs. These four tickets suffice to make that row unique. -/
def Reg (S : Finset ℕ) (c _p d e : ℕ) (u v : Bool) : Prop :=
  ∃ y z a k : ℕ, anchorDistance c y=d ∧ decide (c≤y)=u ∧ decide (c≤z)=v ∧
    IsWitnessPair S c {y,z} ∧ natAP a e k ⊆ S ∧ c∈natAP a e k ∧ z∈natAP a e k

theorem reg_exists {S : Finset ℕ} {c p : ℕ} (hC : ¬IsProg S)
    (hc : c∈S) (hp : p∈S) (hcp : c≠p) (hh : AllTriplesCovered S c p)
    (hT : IsProg (traceAt S c p)) :
    ∃ d ∈ (anchorDistance c p).divisors, ∃ e ∈ (anchorDistance c p).divisors,
      ∃ u v, Reg S c p d e u v := by
  obtain ⟨d,hd,hdiv,ht,_⟩:=allTriplesCovered_grid_of_APtrace hc hp hcp hh hT
  obtain ⟨y,hcon,hy⟩:=apTrace_neighbor hcp hd hdiv ht
  have hw : ∃ z, IsWitnessPair S c {y,z} := by
    rcases hcon with h|h
    · exact witness_pair_of_right_neighbor hC h
    · exact witness_pair_of_left_neighbor hC h
  obtain ⟨z,hz⟩:=hw
  have hzS : z∈S := mem_of_mem_erase (hz.2.1 (by simp))
  obtain ⟨A,hAS,⟨l,hAP⟩,hsub⟩:=hh z hzS
  have hcA : c∈A := hsub (by simp)
  have hpA : p∈A := hsub (by simp)
  have hzA : z∈A := hsub (by simp)
  obtain ⟨a,e,he,hrep⟩:=nat_ap_eq_natAP hAP (trace_anchor_card hcA hpA hcp)
  have hc' : c∈natAP a e A.card := hrep ▸ hcA
  have hp' : p∈natAP a e A.card := hrep ▸ hpA
  have hz' : z∈natAP a e A.card := hrep ▸ hzA
  have hg := (anchorDistance_pos hcp).ne'
  exact ⟨d,Nat.mem_divisors.mpr ⟨hdiv,hg⟩,e,
    Nat.mem_divisors.mpr ⟨natAP_dvd_anchorDistance hc' hp',hg⟩,_,_,y,z,a,A.card,hy,rfl,rfl,
    hz,hrep ▸ hAS,hc',hz'⟩

private lemma eq_of_side_dist {c u v : ℕ} (hs : decide (c≤u)=decide (c≤v))
    (hd : anchorDistance c u=anchorDistance c v) : u=v := by
  by_cases hu : c≤u
  · have hv : c≤v := by by_contra hv; simp [hu,hv] at hs
    simp [anchorDistance,min_eq_left hu,min_eq_left hv,max_eq_right hu,max_eq_right hv] at hd
    omega
  · have hv : ¬c≤v := by intro hv; simp [hu,hv] at hs
    have hu' : u≤c := by omega
    have hv' : v≤c := by omega
    simp [anchorDistance,min_eq_right hu',min_eq_right hv',max_eq_left hu',max_eq_left hv'] at hd
    omega

private lemma nearer_mem {a e k c x y : ℕ} (he : 0<e) (hc : c∈natAP a e k)
    (hy : y∈natAP a e k) (hs : decide (c≤x)=decide (c≤y))
    (hd : anchorDistance c x≤anchorDistance c y) (hxdiv : e∣anchorDistance c x) :
    x∈natAP a e k := by
  by_cases hx : c≤x
  · have hy' : c≤y := by by_contra hh; simp [hx,hh] at hs
    rw [trace_dist hx,trace_dist hy'] at hd
    rw [trace_dist hx] at hxdiv
    exact natAP_between he hc hy hx (by omega) hxdiv
  · have hy' : ¬c≤y := by intro hh; simp [hx,hh] at hs
    have hx' : x≤c := by omega
    have hy'' : y≤c := by omega
    have hxD : anchorDistance c x=c-x := by simp [anchorDistance,min_eq_right hx',max_eq_left hx']
    have hyD : anchorDistance c y=c-y := by simp [anchorDistance,min_eq_right hy'',max_eq_left hy'']
    rw [hxD,hyD] at hd
    have hyx : y≤x := by omega
    have hmodX := trace_modEq_of_anchor hxdiv
    have hmodY := trace_modEq_of_anchor (natAP_dvd_anchorDistance hc hy)
    exact natAP_between he hy hc hyx hx'
      ((Nat.modEq_iff_dvd' hyx).mp (hmodY.symm.trans hmodX))

theorem reg_unique {n c p d e : ℕ} {F : Finset (Finset ℕ)} {S T : Finset ℕ}
    (hF : Erdos272.IsArithInterSet n F) (hS : S∈F) (hT : T∈F)
    (hcS : c∈S) (hcT : c∈T) (he : 0<e)
    {u v : Bool} (hr : Reg S c p d e u v) (hs : Reg T c p d e u v) : S=T := by
  obtain ⟨yi,zi,ai,ki,hydi,hyui,hzvi,hwi,hps,hcpi,hzpi⟩:=hr
  obtain ⟨yj,zj,aj,kj,hydj,hyuj,hzvj,hwj,hpt,hcpj,hzpj⟩:=hs
  have hyy := eq_of_side_dist (hyui.trans hyuj.symm) (hydi.trans hydj.symm)
  subst yj
  rcases le_total (anchorDistance c zi) (anchorDistance c zj) with hh|hh
  · have hzT := hpt (nearer_mem he hcpj hzpj (hzvi.trans hzvj.symm) hh
        (natAP_dvd_anchorDistance hcpi hzpi))
    have hyT : yi∈T := mem_of_mem_erase (hwj.2.1 (by simp))
    exact (witness_pair_private hF hS hT hcS hcT hwi (by intro q hq; simp only [mem_insert,mem_singleton] at hq; rcases hq with rfl|rfl <;> assumption)).symm
  · have hzS := hps (nearer_mem he hcpi hzpi (hzvj.trans hzvi.symm) hh
        (natAP_dvd_anchorDistance hcpj hzpj))
    have hyS : yi∈S := mem_of_mem_erase (hwi.2.1 (by simp))
    exact witness_pair_private hF hT hS hcT hcS hwj (by intro q hq; simp only [mem_insert,mem_singleton] at hq; rcases hq with rfl|rfl <;> assumption)

end SimonovitsSos
