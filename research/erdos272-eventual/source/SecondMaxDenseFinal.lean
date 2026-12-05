/- Actual eventual nonstar upper-bound theorem. -/
module
public import SecondMaxIntervalLedger
public import SecondMaxAllH
public import LicensedDenseAvoiders
public import EventualKernel

@[expose] public section
namespace Erdos272Eventual
open Finset Filter Erdos272Prior
open scoped Classical

theorem second_dense_right {n c s : ℕ} {F : Finset (Finset ℕ)}
    (hF : Erdos272.IsArithInterSet n F) (hcI : c∈Icc 1 n)
    (hcs : c≤2*s) (hn : 200≤n) (hs : 800*s≤n)
    (hA3 : 3≤(secondAvoiders c F).card)
    (hdense : ∀ B∈secondAvoiders c F,n≤B.card+s) :
    F.card≤n.choose 2+1 := by
  classical
  let A := secondAvoiders c F
  let J := A.filter IsInterval
  let p := 2*s+1
  have hAF : A⊆F := Finset.filter_subset _ _
  have hA := admissible_subfamily hF hAF
  have hA2 : 2≤A.card := by
    change 3≤A.card at hA3
    omega
  have hsmall : 4*s+2<n := by omega
  obtain ⟨hcCentral,hIc⟩ := dense_commonCore_interval hA hA2 hdense hsmall
  have hp : ∀ B∈A,p∈B := by
    intro B hB
    exact commonCore_sub_member hB (hcCentral (Finset.mem_Icc.mpr ⟨le_rfl,by dsimp[p];omega⟩))
  have hcp : c<p := by dsimp[p];omega
  have hpair : ∀ S∈A,∀ T∈A,S≠T→IsInterval (S∩T) := by
    intro S hS T hT hne
    exact dense_pair_inter_isInterval hA hS hT hne (hdense S hS) (hdense T hT) hsmall
  by_cases hJne : J.Nonempty
  · let X := {T // T∈J}
    have hXne : (Finset.univ:Finset X).Nonempty := by
      obtain ⟨T,hT⟩ := hJne
      exact ⟨⟨T,hT⟩,Finset.mem_univ _⟩
    have hex : ∀ T:X,∃ u v,c<u ∧ u≤p ∧ p≤v ∧ v≤n ∧ u≤2*s+1 ∧ n-2*s≤v ∧ T.val=Icc u v := by
      intro T
      obtain ⟨hTA,hI⟩ := Finset.mem_filter.mp T.property
      obtain ⟨u,v,he⟩ := hI
      have hTp := hp T.val hTA
      rw [he] at hTp
      obtain ⟨hup,hpv⟩ := Finset.mem_Icc.mp hTp
      have hno := (Finset.mem_filter.mp hTA).2
      have hcu : c<u := by
        by_contra hno'
        apply hno
        rw [he]
        exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
      have hsub := Finset.mem_powerset.mp (hA.1 hTA)
      have hvI := Finset.mem_Icc.mp (hsub (he.symm ▸
        (Finset.mem_Icc.mpr ⟨by omega,le_rfl⟩ : v∈Icc u v)))
      have hC : Icc (2*s+1) (n-2*s)⊆T.val :=
        hcCentral.trans (commonCore_sub_member hTA)
      have hCend : n-2*s∈T.val := hC (Finset.mem_Icc.mpr ⟨by omega,le_rfl⟩)
      rw [he] at hCend
      exact ⟨u,v,hcu,hup,hpv,hvI.2,by dsimp[p] at hup;omega,
        (Finset.mem_Icc.mp hCend).2,he⟩
    choose u v hcu hup hpv hvn hu2 hv2 hrep using hex
    obtain ⟨Ta,hTa,hTaMax⟩ := Finset.exists_max_image Finset.univ u hXne
    obtain ⟨Tb,hTb,hTbMin⟩ := Finset.exists_min_image Finset.univ v hXne
    obtain ⟨Tu,hTu,hTuMin⟩ := Finset.exists_min_image Finset.univ u hXne
    obtain ⟨Tv,hTv,hTvMax⟩ := Finset.exists_max_image Finset.univ v hXne
    let a := u Ta
    let b := v Tb
    let u0 := u Tu
    let v0 := v Tv
    have hca : c<a := hcu Ta
    have hab : a≤b := (hup Ta).trans (hpv Tb)
    have hbn : b≤n := hvn Tb
    have hcu0 : c<u0 := hcu Tu
    have hua : u0≤a := hTuMin Ta (Finset.mem_univ _)
    have hbv : b≤v0 := hTbMin Tv (Finset.mem_univ _)
    have hv0n : v0≤n := hvn Tv
    have hIeq : commonCore n J=Icc a b := by
      ext x
      constructor
      · intro hx
        obtain ⟨hxR,hxAll⟩ := commonCore_mem.mp hx
        have hxa := hxAll Ta.val Ta.property
        have hxb := hxAll Tb.val Tb.property
        rw [hrep Ta] at hxa
        rw [hrep Tb] at hxb
        exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hxa).1,(Finset.mem_Icc.mp hxb).2⟩
      · intro hx
        obtain ⟨hax,hxb⟩ := Finset.mem_Icc.mp hx
        refine commonCore_mem.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,hxb.trans hbn⟩,?_⟩
        intro T hT
        let Y : X := ⟨T,hT⟩
        change x∈Y.val
        rw [hrep Y]
        exact Finset.mem_Icc.mpr ⟨(hTaMax Y (Finset.mem_univ _)).trans hax,
          hxb.trans (hTbMin Y (Finset.mem_univ _))⟩
    have hU : ∀x∈Icc u0 v0,∃T∈J,x∈T := by
      intro x hx
      obtain ⟨hux,hxv⟩ := Finset.mem_Icc.mp hx
      by_cases hxp : x≤p
      · refine ⟨Tu.val,Tu.property,?_⟩
        rw [hrep Tu]
        exact Finset.mem_Icc.mpr ⟨hux,hxp.trans (hpv Tu)⟩
      · refine ⟨Tv.val,Tv.property,?_⟩
        rw [hrep Tv]
        exact Finset.mem_Icc.mpr ⟨(hup Tv).trans (by omega),hxv⟩
    have hintervals : ∀ T∈J,∃u' v',u0≤u' ∧ u'≤a ∧ b≤v' ∧ v'≤v0 ∧ T=Icc u' v' := by
      intro T hT
      let Y : X := ⟨T,hT⟩
      exact ⟨u Y,v Y,hTuMin Y (Finset.mem_univ _),hTaMax Y (Finset.mem_univ _),
        hTbMin Y (Finset.mem_univ _),hTvMax Y (Finset.mem_univ _),hrep Y⟩
    have hleft : ∃ v,Icc a v∈J := ⟨v Ta,by rw [←hrep Ta];exact Ta.property⟩
    have hright : ∃ u,Icc u b∈J := ⟨u Tb,by rw [←hrep Tb];exact Tb.property⟩
    have hwidth : exteriorWidth n c a b≤4*s := by
      have ha := hu2 Ta
      have hb := hv2 Tb
      have hc := (Finset.mem_Icc.mp hcI).1
      change exteriorWidth n c (u Ta) (v Tb)≤4*s
      unfold exteriorWidth
      omega
    have hsize : 200*max 1 (exteriorWidth n c a b)≤n := by
      by_cases h0 : exteriorWidth n c a b≤1
      · rw [max_eq_left h0];simpa using hn
      · rw [max_eq_right (by omega : 1≤exteriorWidth n c a b)]
        omega
    apply second_interval_ledger hcI hF hA3 hcp hp hpair hca hab hbn hcu0 hua hbv hv0n
      hsize hJne hIeq hintervals hU
    intro S hS
    obtain ⟨hSG,hLg,hC,hbad⟩ := Finset.mem_filter.mp hS
    obtain ⟨hSF,hcS⟩ := Finset.mem_filter.mp hSG
    have hsubS := Finset.mem_powerset.mp (hF.1 hSF)
    have hmet : ∀ T∈J,(S∩T).Nonempty := by
      intro T hT
      have hTA := (Finset.mem_filter.mp hT).1
      obtain ⟨hTF,hno⟩ := Finset.mem_filter.mp hTA
      exact arithInter_nonempty hF hSF hTF (by intro he;exact hno (he ▸ hcS))
    have hI : ∀ T∈J,∃ u v,c<u ∧ u≤a ∧ b≤v ∧ T=Icc u v := by
      intro T hT
      obtain ⟨u,v,hu,hua,hbv,hvv,he⟩ := hintervals T hT
      exact ⟨u,v,hcu0.trans_le hu,hua,hbv,he⟩
    obtain ⟨W,hW,hWQ,hWH⟩ := secondMax_private_outside_H
      hcI hca hab hbn hcu0 hua hbv hv0n (s:=exteriorWidth n c a b) rfl hsize
      hsubS hcS hC hI hleft hright hmet hbad
    exact ⟨W,hW,hWH⟩
  · have hNI : ∀ S∈A,¬IsInterval S := by
      intro S hS hI
      exact hJne ⟨S,Finset.mem_filter.mpr ⟨hS,hI⟩⟩
    exact second_no_interval_bound hcI hF hA3 hcp hp hpair hNI


theorem eventually_dense_avoiders_at_K :
    ∀ᶠ n : ℕ in atTop,∀ F : Finset (Finset ℕ),
      Erdos272.IsArithInterSet n F → n.choose 2+1≤F.card →
      ∃ c∈Icc 1 n,∀ B∈avoiders F c,n≤B.card+n/10000 := by
  have hDense:=Erdos272Licensed.eventually_centered_crooked_dense_licensed
    (1/10000000000) (by norm_num)
  have hTail:=Szabo272.Qi (a:=7/5) (b:=2)
    (C:=16*(512:ℝ)^6*10000000000) (by norm_num)
  filter_upwards [hDense,hTail,Filter.eventually_ge_atTop (1:ℕ)]
    with n hD hpow hn F hF hsize
  have hbase : n.choose 2≤F.card := by omega
  have hbaseR : (n.choose 2:ℝ)≤F.card := by exact_mod_cast hbase
  rw [Nat.cast_choose_two] at hbaseR
  have hnear : (n:ℝ)^2/2-(n:ℝ)≤F.card := by
    nlinarith only [hbaseR,Nat.cast_nonneg (α:=ℝ) n]
  obtain ⟨c,hc,C,hCF,hCS,hsizeC⟩:=hD F hF hnear
  have herror : 16*(512:ℝ)^6*(n:ℝ)^((7:ℝ)/5)≤(n:ℝ)^2/10000000000 := by
    rw [Real.rpow_two] at hpow
    nlinarith only [hpow]
  refine ⟨c,hc,?_⟩
  intro B hB
  obtain ⟨hBF,hcB⟩:=Finset.mem_filter.mp hB
  have hsq:=Erdos272Licensed.avoider_omission_square hn hc hF hCF
    (fun S hS=>(hCS S hS).2) (fun S hS=>(hCS S hS).1) hBF hcB
  have hBcard : B.card≤n := by
    have hh:=Finset.card_le_card (Finset.mem_powerset.mp (hF.1 hBF))
    simpa using hh
  have hnB : 0≤(n:ℝ)-(B.card:ℝ) := sub_nonneg.mpr (by exact_mod_cast hBcard)
  have hbound : ((n:ℝ)-B.card)^2≤(n:ℝ)^2/100000000 := by
    nlinarith only [hsq,hsizeC,herror,sq_nonneg (n:ℝ)]
  have hdiff : (n:ℝ)-B.card≤(n:ℝ)/10000 := by
    apply (sq_le_sq₀ hnB (by positivity)).mp
    nlinarith only [hbound]
  have hdiffN : 10000*(n-B.card)≤n := by
    exact_mod_cast (show 10000*((n-B.card:ℕ):ℝ)≤n by
      rw [Nat.cast_sub hBcard];linarith)
  have hN := (Nat.le_div_iff_mul_le (by decide : 0<(10000:ℕ))).mpr
    (by simpa [Nat.mul_comm] using hdiffN : (n-B.card)*10000≤n)
  omega


theorem eventually_nonstar_bound :
    ∀ᶠ n : ℕ in atTop,∀ F : Finset (Finset ℕ),
      Erdos272.IsArithInterSet n F →
      (∀ c∈Icc 1 n,∃ S∈F,c∉S) →
      F.card≤n.choose 2+1 := by
  filter_upwards [eventually_dense_avoiders_at_K,eventually_ge_atTop (200:ℕ)]
    with n hd hn F hF hnon
  by_contra hlarge
  obtain ⟨c,hcI,hdense⟩ := hd F hF (by omega)
  let A := secondAvoiders c F
  let s := n/10000
  have hAne : A.Nonempty := by
    obtain ⟨B,hBF,hno⟩ := hnon c hcI
    exact ⟨B,Finset.mem_filter.mpr ⟨hBF,hno⟩⟩
  by_cases hA2 : A.card≤2
  · exact hlarge (second_bound_few_avoiders hcI hF hAne hA2)
  have hA3 : 3≤A.card := by omega
  have hA : Erdos272.IsArithInterSet n A := admissible_subfamily hF (Finset.filter_subset (fun S=>c∉S) F)
  have hs' : 10000*s≤n := by dsimp[s];exact Nat.mul_comm _ _ ▸ Nat.div_mul_le_self n 10000
  have hs : 800*s≤n := by omega
  have hsmall : 4*s+2<n := by omega
  have hD : ∀ B∈A,n≤B.card+s := hdense
  obtain ⟨hcentral,hIc⟩ := dense_commonCore_interval hA (by omega : 2≤A.card) hD hsmall
  have hcNot : c∉commonCore n A := by
    intro hh
    obtain ⟨B,hB⟩ := hAne
    exact (Finset.mem_filter.mp hB).2 (commonCore_sub_member hB hh)
  have hcside : c≤2*s ∨ n-2*s<c := by
    by_contra hno
    push_neg at hno
    exact hcNot (hcentral (Finset.mem_Icc.mpr ⟨by omega,hno.2⟩))
  rcases hcside with hleft|hright
  · exact hlarge (second_dense_right hF hcI hleft hn hs hA3 hD)
  · let F' := reflectFamily n F
    let c' := reflectPoint n c
    have hc' : c'∈Icc 1 n := reflectPoint_mem hcI
    have hF' := reflectFamily_admissible hF
    have hc'left : c'≤2*s := by
      -- The already exact reflection is x -> n+1-x on [n].
      change n+1-c≤2*s
      omega
    have hAeq : secondAvoiders c' F'=reflectFamily n A := by
      simpa [secondAvoiders,avoiders,F',c',A] using reflect_avoiders_eq hF hcI
    have hAcard : (secondAvoiders c' F').card=A.card := by
      rw [hAeq,reflectFamily_card (fun T hT => Finset.mem_powerset.mp (hA.1 hT))]
    have hD' : ∀ B∈secondAvoiders c' F',n≤B.card+s := by
      intro B hB
      rw [hAeq] at hB
      obtain ⟨T,hT,rfl⟩ := Finset.mem_image.mp hB
      have hsub := Finset.mem_powerset.mp (hA.1 hT)
      rw [reflectSet_card hsub]
      exact hD T hT
    have hbound := second_dense_right hF' hc' hc'left hn hs
      (by omega : 3≤(secondAvoiders c' F').card) hD'
    change (reflectFamily n F).card≤_ at hbound
    rw [reflectFamily_card (fun T hT => Finset.mem_powerset.mp (hF.1 hT))] at hbound
    exact hlarge hbound

end Erdos272Eventual
