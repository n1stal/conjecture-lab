/- Exact no-all-interior-private-pairs lemma in the dense interval case.
This is the literal AP/witness argument of the independently audited
second-maximum manuscript, not an assumed scalar approximation. -/
module
public import SecondMaxPrefix

@[expose] public section
namespace Erdos272Eventual
open Finset Erdos272Prior
open scoped Classical

/-- Under the dense exterior bound, a bad crooked member has a private
pair which is missing from an actual interval but is not one of the
charged interior corners. -/
theorem secondMax_private_outside_H {n c a b u0 v0 s : ℕ}
    {S:Finset ℕ}{J:Finset (Finset ℕ)}
    (hcI:c∈Icc 1 n)(hca:c<a)(hab:a≤b)(hbn:b≤n)
    (hcu0:c<u0)(hu0a:u0≤a)(hbv0:b≤v0)(hv0n:v0≤n)
    (hs:s=(c-1)+(a-c-1)+(n-b))(hlarge:200*max 1 s≤n)
    (hsub:S⊆Icc 1 n)(hc:c∈S)(hcrooked:IsCrooked S)
    (hintervals:∀T∈J,∃u v:ℕ,c<u ∧ u≤a ∧ b≤v ∧ T=Icc u v)
    (hleft:∃v,Icc a v∈J)(hright:∃u,Icc u b∈J)
    (hmet:∀T∈J,(S∩T).Nonempty)
    (hbad:∀Q,IsWitnessPair S c Q→Q∈missingPairs n c J) :
    ∃Q,IsWitnessPair S c Q ∧ Q∈missingPairs n c J ∧
      Q∉chargedInteriorPairs a b u0 v0 J := by
  classical
  by_contra hn
  have hAll:∀Q,IsWitnessPair S c Q→Q∈chargedInteriorPairs a b u0 v0 J:=by
    intro Q hQ
    by_contra hno
    exact hn ⟨Q,hQ,hbad Q hQ,hno⟩
  have hcN:=Finset.mem_Icc.mp hcI
  have hcOne:=hcN.1
  have hlarge':200*s≤n:=by
    have hh:=Nat.mul_le_mul_left 200 (le_max_right 1 s)
    omega
  have hwide:a-c<b-a:=by omega
  by_cases hcore:(S∩Icc a b).Nonempty
  · obtain ⟨p,hp0⟩:=hcore
    obtain ⟨hp,hpI⟩:=Finset.mem_inter.mp hp0
    have hpB:=Finset.mem_Icc.mp hpI
    have hcp:c<p:=by omega
    have hvpos:0<v0:=by omega
    obtain ⟨Q,hQ⟩:=exists_witness_pair hcrooked hc
    obtain ⟨u,v,hu,hua,hbv,hvv,hJ,hQeq⟩:=chargedInteriorPairs_spec hvpos (hAll Q hQ)
    let x:=u-1
    let z0:=v+1
    have hxQ:x∈Q:=by rw[hQeq];simp [x]
    have hzQ:z0∈Q:=by rw[hQeq];simp [z0]
    have hx: x∈S:=Finset.mem_of_mem_erase (hQ.2.1 hxQ)
    have hz0:z0∈S:=Finset.mem_of_mem_erase (hQ.2.1 hzQ)
    have hcx:c<x:=by dsimp [x];omega
    have hxa:x<a:=by dsimp [x];omega
    have hzb:b<z0:=by dsimp [z0];omega
    let T:=rowPrefix S b
    have hcT:c∈T:=Finset.mem_filter.mpr ⟨hc,by omega⟩
    have hpT:p∈T:=Finset.mem_filter.mpr ⟨hp,hpB.2⟩
    have hxT:x∈T:=Finset.mem_filter.mpr ⟨hx,by omega⟩
    have hTAP:∃l:ℕ∞,(T:Set ℕ).IsAPOfLength l:=by
      by_contra hno
      have hTC:IsCrooked T:=hno
      obtain ⟨R,hR⟩:=exists_witness_pair hTC hcT
      have hRS:IsWitnessPair S c R:=rowPrefix_witness_lift (by omega:c≤b) hR
      obtain ⟨i,j,_hi,_hia,hbj,_hjj,_hJ,hReq⟩:=chargedInteriorPairs_spec hvpos (hAll R hRS)
      have hjR:j+1∈R:=by rw[hReq];simp
      have hjT:j+1∈T:=Finset.mem_of_mem_erase (hR.2.1 hjR)
      have hjB: j+1≤b :=(Finset.mem_filter.mp hjT).2
      omega
    obtain ⟨l,hl⟩:=hTAP
    obtain ⟨a0,d,hd,hrep⟩:=nat_ap_eq_natAP hl (trace_anchor_card hcT hxT hcx.ne)
    have hcNat:c∈natAP a0 d T.card:=(trace_mem_transport hrep).mp hcT
    have hxNat:x∈natAP a0 d T.card:=(trace_mem_transport hrep).mp hxT
    have hdx:=natAP_dvd_anchorDistance hcNat hxNat
    have hdx':d∣x-c:=by simpa [anchorDistance,hcx.le] using hdx
    have hds:d≤s:=by
      have hle:=Nat.le_of_dvd (by omega:x-c>0) hdx'
      omega
    -- Every high point has displacement divisible by the prefix's step.
    have highDiv : ∀z∈S,b<z→d∣z-c := by
      intro z hz hB
      obtain ⟨e,he,hez,hep,hG⟩:=allH_core_high_grid hca hab hvpos hAll hp hpI hz hB
      exact prefix_grid_high_div rfl hrep hcT hpT hcp hpB.2 hB hd he hez hep hG
    -- One high cover gives a prefix point past half of the core endpoint.
    obtain ⟨e0,he0,hez0,hep0,hG0⟩:=allH_core_high_grid hca hab hvpos hAll hp hpI hz0 hzb
    obtain ⟨q,hqT,hqc,hqHalf⟩:=prefix_reaches_half hcp hpB.2 hp hzb he0 hep0 hG0
    have hqNat:q∈natAP a0 d T.card:=(trace_mem_transport hrep).mp hqT
    have hqB:q≤b:=(Finset.mem_filter.mp hqT).2
    -- Use the coprime quarter point of each high displacement to force a
    -- full d-grid from the center to that high point.
    have highFilled : ∀z∈S,b<z→∀y:ℕ,c≤y→y≤z→d∣y-c→y∈S := by
      intro z hz hbz y hcy hyz hdy
      have hzN: z≤n :=(Finset.mem_Icc.mp (hsub hz)).2
      obtain ⟨w,m,hw,hcop,hzm,haW,hhalfW⟩:=quarter_grid_point hcN.1 hca hab hbz hzN hs hd hds hlarge
        (highDiv z hz hbz)
      let p0:=c+w*d
      have hp0c:c≤p0:=by dsimp [p0];omega
      have hp0q:p0≤q:=by dsimp [p0];omega
      have hp0D:d∣p0-c:=by
        refine ⟨w,?_⟩
        dsimp [p0]
        rw [Nat.add_sub_cancel_left,Nat.mul_comm]
      have hp0N:p0∈natAP a0 d T.card:=natAP_between hd hcNat hqNat hp0c hp0q hp0D
      have hp0T:p0∈T:=(trace_mem_transport hrep).mpr hp0N
      have hp0S:p0∈S:=rowPrefix_subset S b hp0T
      have hp0I:p0∈Icc a b:=Finset.mem_Icc.mpr ⟨haW,hp0q.trans hqB⟩
      obtain ⟨e,he,hez,hep,hG⟩:=allH_core_high_grid hca hab hvpos hAll hp0S hp0I hz hbz
      have hwd:e∣w*d:=by
        dsimp [p0] at hep
        simpa using hep
      have hmd:e∣m*d:=by rwa [←hzm]
      have hg:(w*d).gcd (m*d)=d:=by
        rw [Nat.gcd_mul_right]
        change w.gcd m=1 at hcop
        rw [hcop,one_mul]
      have hed:e∣d:=by
        rw [←hg]
        exact Nat.dvd_gcd hwd hmd
      apply hG
      apply (mem_apTrace he).mpr
      have hcz:c≤z:=by omega
      rw [min_eq_left hcz,max_eq_right hcz]
      exact ⟨hcy,hyz,hed.trans hdy⟩
    -- The actual nonempty prefix is one AP. The high fill extends it on
    -- that same grid, not merely on an abstract subset of points.
    have hTpos:0<T.card:=Finset.card_pos.mpr ⟨c,hcT⟩
    have haNat:a0∈natAP a0 d T.card:=mem_natAP.mpr ⟨0,hTpos,by simp⟩
    have haT:a0∈T:=(trace_mem_transport hrep).mpr haNat
    have haS:a0∈S:=rowPrefix_subset S b haT
    have haB:a0≤b:=(Finset.mem_filter.mp haT).2
    have haC:a0≤c:=by
      obtain ⟨i,_hi,he⟩:=mem_natAP.mp hcNat
      omega
    have hdC:d∣c-a0:=by
      have hh:=natAP_dvd_anchorDistance haNat hcNat
      simpa [anchorDistance,haC] using hh
    have allGrid : ∀y∈S,a0≤y ∧ d∣y-a0 := by
      intro y hy
      by_cases hY:y≤b
      · have hyT:y∈T:=Finset.mem_filter.mpr ⟨hy,hY⟩
        have hyNat:y∈natAP a0 d T.card:=(trace_mem_transport hrep).mp hyT
        obtain ⟨i,_hi,he⟩:=mem_natAP.mp hyNat
        have hle:a0≤y:=by omega
        have hdiv:=natAP_dvd_anchorDistance haNat hyNat
        exact ⟨hle,by simpa [anchorDistance,hle] using hdiv⟩
      · have hcy:c≤y:=by omega
        have hdY:=highDiv y hy (by omega)
        have hh:=dvd_add hdC hdY
        have he:y-a0=(c-a0)+(y-c):=by omega
        exact ⟨by omega,by rwa [he]⟩
    let hnS:S.Nonempty:=⟨c,hc⟩
    let zMax:=S.max' hnS
    have hzMax:zMax∈S:=Finset.max'_mem _ _
    have hBMax:b<zMax:=hzb.trans_le (Finset.le_max' S z0 hz0)
    have haZ:a0≤zMax:=(allGrid zMax hzMax).1
    have hSeq:S=apTrace a0 zMax d:=by
      ext y
      rw [mem_apTrace hd,min_eq_left haZ,max_eq_right haZ]
      constructor
      · intro hy
        exact ⟨(allGrid y hy).1,Finset.le_max' _ _ hy,(allGrid y hy).2⟩
      · rintro ⟨hlo,hhi,hdiv⟩
        by_cases hyc:y≤c
        · exact rowPrefix_subset S b ((trace_mem_transport hrep).mpr
            (natAP_between hd haNat hcNat hlo hyc hdiv))
        · have hcy:c≤y:=by omega
          have hh:=Nat.dvd_sub hdiv hdC
          have he:(y-a0)-(c-a0)=y-c:=by omega
          rw [he] at hh
          exact highFilled zMax hzMax hBMax y hcy hhi hh
    apply hcrooked
    rw [hSeq]
    exact apTrace_isAP hd
  · have hdis:Disjoint S (Icc a b):=
      Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hcore)
    obtain ⟨Q,hQ,htrans⟩:=missing_core_transversal_witness hc hca hab hwide hdis
      hintervals hleft hright hmet
    obtain ⟨_,B,hB,hQB⟩:=Finset.mem_filter.mp (hbad Q hQ)
    exact htrans B hB hQB

end Erdos272Eventual
