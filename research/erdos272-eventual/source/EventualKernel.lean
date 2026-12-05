/- The actual unrestricted eventual kernel/value endpoints for Erdős #272.
   No all-N claim. All assumptions are actual FormalConjectures definitions. -/
module
public import LoneAvoider
public import LicensedDenseAvoiders

@[expose] public section
namespace Erdos272Eventual
open Finset Filter Erdos272Prior

/-- Actual center membership is preserved by reflection of the entire
    ground set, so the dense avoiding family is preserved exactly. -/
lemma reflect_center_mem_iff {n c : ℕ} {S : Finset ℕ}
    (hcI : c∈Icc 1 n) (hSsub : S⊆Icc 1 n) :
    reflectPoint n c∈reflectSet n S ↔ c∈S := by
  constructor
  · intro h
    obtain ⟨x,hx,heq⟩ := Finset.mem_image.mp h
    have hxc := reflectPoint_injOn n (hSsub hx) hcI heq
    exact hxc ▸ hx
  · intro h
    exact Finset.mem_image.mpr ⟨c,h,rfl⟩

lemma reflect_avoiders_eq {n c : ℕ} {F : Finset (Finset ℕ)}
    (hF : Erdos272.IsArithInterSet n F) (hcI : c∈Icc 1 n) :
    avoiders (reflectFamily n F) (reflectPoint n c)=reflectFamily n (avoiders F c) := by
  classical
  ext S
  constructor
  · intro hS
    obtain ⟨hS',hcS⟩ := Finset.mem_filter.mp hS
    obtain ⟨T,hT,rfl⟩ := Finset.mem_image.mp hS'
    have hCT := (reflect_center_mem_iff hcI (Finset.mem_powerset.mp (hF.1 hT))).not.mp hcS
    exact Finset.mem_image.mpr ⟨T,Finset.mem_filter.mpr ⟨hT,hCT⟩,rfl⟩
  · intro hS
    obtain ⟨T,hT,rfl⟩ := Finset.mem_image.mp hS
    obtain ⟨hTF,hcT⟩ := Finset.mem_filter.mp hT
    have hcTr := (reflect_center_mem_iff hcI (Finset.mem_powerset.mp (hF.1 hTF))).not.mpr hcT
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨T,hTF,rfl⟩,hcTr⟩

/-- Oriented finite dense-avoider bound. Every actual interval avoider is
    included, not merely a selected subset. -/
theorem dense_right_avoiders_bound :
    ∃ C : ℝ,0≤C ∧
      ∀ {n c s : ℕ} {F : Finset (Finset ℕ)},
      Erdos272.IsArithInterSet n F → c∈Icc 1 n → c≤2*s →
      200≤n → 800*s≤n → 2≤(avoiders F c).card →
      (∀ B∈avoiders F c,n≤B.card+s) →
      (F.card:ℝ)≤(n.choose 2:ℝ)+1+5*s+C := by
  classical
  obtain ⟨C,hC,hrepair⟩ := interval_core_repair
  refine ⟨C,hC,?_⟩
  intro n c s F hF hcI hcs hn hs hAcard hdense
  let A := avoiders F c
  let G := F.filter (fun S=>c∈S)
  let J := A.filter IsInterval
  let R := A.filter (fun S=>¬IsInterval S)
  have hAF : A⊆F := avoider_subset F c
  have hGF : G⊆F := Finset.filter_subset _ _
  have hJF : J⊆F := (Finset.filter_subset _ _).trans hAF
  have hRF : R⊆F := (Finset.filter_subset _ _).trans hAF
  have hG := admissible_subfamily hF hGF
  have hA := admissible_subfamily hF hAF
  have hsmall : 4*s+2<n := by omega
  obtain ⟨hcentral,hcoreInterval⟩ := dense_commonCore_interval hA hAcard hdense hsmall
  have hIne : (commonCore n A).Nonempty := ⟨2*s+1,hcentral
    (Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩)⟩
  have hIcard : n-4*s≤(commonCore n A).card := by
    have hh := Finset.card_le_card hcentral
    rw [Nat.card_Icc] at hh
    omega
  have hpair : ∀ S∈A,∀ T∈A,S≠T→IsInterval (S∩T) := by
    intro S hS T hT hne
    exact dense_pair_inter_isInterval hA hS hT hne (hdense S hS) (hdense T hT) hsmall
  have hR := noninterval_avoiders_card_le_outside hA hAcard hIne hpair
  change R.card≤n-(commonCore n A).card at hR
  have hRsmall : R.card≤4*s := by omega
  have hdef : APModels.centerDefect n c≤s := by
    unfold APModels.centerDefect
    have h1 := min_le_left (c-1) (n-c)
    have h2 := Nat.div_mul_le_self (min (c-1) (n-c)) 2
    omega
  have hpart : F.card=G.card+J.card+R.card := by
    have h1 := Finset.card_filter_add_card_filter_not (s:=F) (fun S=>c∈S)
    have h2 := Finset.card_filter_add_card_filter_not (s:=A) IsInterval
    change G.card+A.card=F.card at h1
    change J.card+R.card=A.card at h2
    omega
  have hcG : ∀ S∈G,c∈S := fun S hS=>(Finset.mem_filter.mp hS).2
  have hbase := baseline_eq (by omega : 1≤n)
  by_cases hJne : J.Nonempty
  · let X := {T // T∈J}
    have hex : ∀ T : X,∃ u v : ℕ,c<u ∧ u≤2*s+1 ∧ n-2*s≤v ∧ v≤n ∧ T.val=Icc u v := by
      intro T
      obtain ⟨hTA,hTI⟩ := Finset.mem_filter.mp T.property
      obtain ⟨u,v,hrep⟩ := hTI
      have hsubset : Icc (2*s+1) (n-2*s)⊆T.val :=
        hcentral.trans (commonCore_sub_member hTA)
      have hmid := hsubset (Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩ : 2*s+1∈Icc (2*s+1) (n-2*s))
      have hmid' := hsubset (Finset.mem_Icc.mpr ⟨by omega,le_rfl⟩ : n-2*s∈Icc (2*s+1) (n-2*s))
      rw [hrep] at hmid hmid'
      have hu := (Finset.mem_Icc.mp hmid).1
      have hv := (Finset.mem_Icc.mp hmid').2
      have hcT := (Finset.mem_filter.mp hTA).2
      have hcu : c<u := by
        by_contra hno
        exact hcT (hrep.symm ▸ Finset.mem_Icc.mpr ⟨by omega,by omega⟩)
      have hvT : v∈T.val := hrep.symm ▸ Finset.mem_Icc.mpr ⟨by omega,le_rfl⟩
      have hvn := (Finset.mem_Icc.mp (Finset.mem_powerset.mp (hF.1 (hJF T.property)) hvT)).2
      exact ⟨u,v,hcu,hu,hv,hvn,hrep⟩
    choose u v hcu hu hv hvn hrep using hex
    have hX : (Finset.univ:Finset X).Nonempty := by
      obtain ⟨T,hT⟩ := hJne
      exact ⟨⟨T,hT⟩,Finset.mem_univ _⟩
    obtain ⟨Tmax,_,hmax⟩ := Finset.exists_max_image Finset.univ u hX
    obtain ⟨Tmin,_,hmin⟩ := Finset.exists_min_image Finset.univ v hX
    let a := u Tmax
    let b := v Tmin
    have hca : c<a := hcu Tmax
    have hsa : a≤2*s+1 := hu Tmax
    have hsb : n-2*s≤b := hv Tmin
    have hab : a≤b := by omega
    have hbn : b≤n := hvn Tmin
    have hext : exteriorWidth n c a b≤4*s := by
      unfold exteriorWidth
      have hc := (Finset.mem_Icc.mp hcI).1
      omega
    have hsize : 200*max 1 (exteriorWidth n c a b)≤n := by
      by_cases h0 : exteriorWidth n c a b≤1
      · simp [max_eq_left h0,hn]
      · rw [max_eq_right (by omega : 1≤exteriorWidth n c a b)]
        omega
    have hintervals : ∀ T∈J,∃ i j : ℕ,c < i ∧ i ≤ a ∧ b ≤ j ∧ j ≤ n ∧ T=Icc i j := by
      intro T hT
      let Y : X := ⟨T,hT⟩
      exact ⟨u Y,v Y,hcu Y,hmax Y (Finset.mem_univ _),
        hmin Y (Finset.mem_univ _),hvn Y,hrep Y⟩
    have hleft : ∃ v,Icc a v∈J := ⟨v Tmax,by rw [←hrep Tmax];exact Tmax.property⟩
    have hright : ∃ u,Icc u b∈J := ⟨u Tmin,by rw [←hrep Tmin];exact Tmin.property⟩
    have hh := hrepair hF hcI hca hab hbn hsize hJF hintervals hleft hright
    have hRr : (R.card:ℝ)≤4*(s:ℝ) := by exact_mod_cast hRsmall
    have hdefR : (APModels.centerDefect n c:ℝ)≤s := by exact_mod_cast hdef
    have hpartR : (F.card:ℝ)=G.card+J.card+R.card := by exact_mod_cast hpart
    have hbaseR : (n:ℝ)+((n-1).choose 2:ℝ)=(n.choose 2:ℝ)+1 := by exact_mod_cast hbase
    change (G.card:ℝ)+J.card≤n+((n-1).choose 2:ℝ)+APModels.centerDefect n c+C at hh
    linarith only [hh,hRr,hdefR,hpartR,hbaseR]
  · have hJ0 : J.card=0 := by rw [Finset.not_nonempty_iff_eq_empty.mp hJne];simp
    have hh := centered_exact_bound hG hcI hcG
    have hcount : F.card≤n.choose 2+1+5*s := by omega
    have hhR : (F.card:ℝ)≤(n.choose 2:ℝ)+1+5*(s:ℝ) := by exact_mod_cast hcount
    linarith only [hhR,hC]

/-- Exact eventual kernel theorem for the literal [n] family in #272.
    Not a proof of the all-finite-n variant. -/
theorem eventual_kernel :
    ∀ᶠ n : ℕ in atTop,∀ F : Finset (Finset ℕ),
      Erdos272.IsArithInterSet n F → targetSize n≤F.card →
      ∃ c∈Icc 1 n,∀ S∈F,c∈S := by
  classical
  obtain ⟨C,hC,hbound⟩ := dense_right_avoiders_bound
  obtain ⟨N,hN⟩ := exists_nat_ge (8*C+16)
  filter_upwards [eventually_dense_avoiders,eventually_ge_atTop (max 200 N)]
    with n hdense hn F hF hsize
  obtain ⟨c,hc,hd⟩ := hdense F hF hsize
  let s := n/10000
  let A := avoiders F c
  have hn200 : 200≤n := (le_max_left _ _).trans hn
  have hNn : N≤n := (le_max_right _ _).trans hn
  have hNr : 8*C+16≤(n:ℝ) := hN.trans (by exact_mod_cast hNn)
  have hs' : 10000*s≤n := by dsimp [s];exact Nat.mul_comm _ _ ▸ Nat.div_mul_le_self n 10000
  have hs : 800*s≤n := by omega
  have hsmall : 4*s+2<n := by omega
  by_cases hA0 : A.card=0
  · refine ⟨c,hc,?_⟩
    intro S hS
    by_contra hno
    have hSA : S∈A := Finset.mem_filter.mpr ⟨hS,hno⟩
    have hnA := Finset.card_pos.mpr (show A.Nonempty from ⟨S,hSA⟩)
    omega
  have hA2 : 2≤A.card := by
    by_contra hno
    have h1 : A.card=1 := by omega
    have hh := lone_avoider_below_target (by omega : 5≤n) hF hc h1
    omega
  have hAF : A⊆F := avoider_subset F c
  have hA := admissible_subfamily hF hAF
  obtain ⟨hcentral,_⟩ := dense_commonCore_interval hA hA2 hd hsmall
  have hnot : c∉commonCore n A := by
    intro hcc
    obtain ⟨B,hB⟩ := Finset.card_pos.mp (by omega : 0<A.card)
    exact (Finset.mem_filter.mp hB).2 ((commonCore_mem.mp hcc).2 B hB)
  have hcside : c≤2*s ∨ n-2*s<c := by
    by_contra hno
    exact hnot (hcentral (Finset.mem_Icc.mpr ⟨by omega,by omega⟩))
  have hFr : (F.card:ℝ)≤(n.choose 2:ℝ)+1+5*(s:ℝ)+C := by
    rcases hcside with hcs|hcs
    · exact hbound hF hc hcs hn200 hs hA2 hd
    · let FR := reflectFamily n F
      let cr := reflectPoint n c
      have hFR := reflectFamily_admissible hF
      have hcr := reflectPoint_mem hc
      have hcrs : cr≤2*s := by unfold cr reflectPoint;omega
      have hsub : ∀ S∈F,S⊆Icc 1 n := fun S hS=>Finset.mem_powerset.mp (hF.1 hS)
      have hFrcard : FR.card=F.card := reflectFamily_card hsub
      have hAR : avoiders FR cr=reflectFamily n A := reflect_avoiders_eq hF hc
      have hARcard : (avoiders FR cr).card=A.card := by
        rw [hAR,reflectFamily_card (fun S hS=>hsub S (hAF hS))]
      have hdr : ∀ B∈avoiders FR cr,n≤B.card+s := by
        intro B hB
        rw [hAR] at hB
        obtain ⟨T,hT,rfl⟩ := Finset.mem_image.mp hB
        rw [reflectSet_card (hsub T (hAF hT))]
        exact hd T hT
      have hh := hbound hFR hcr hcrs hn200 hs (by rw [hARcard];exact hA2) hdr
      rwa [hFrcard] at hh
  have hsizeR : (targetSize n:ℝ)≤F.card := by exact_mod_cast hsize
  have htarget : (targetSize n:ℝ)=(n.choose 2:ℝ)+1+(((n-1)/4:ℕ):ℝ) := by
    simp [targetSize]
  rw [htarget] at hsizeR
  have hdiv := Nat.mod_add_div (n-1) 4
  have hmod := Nat.mod_lt (n-1) (by decide : 0<(4:ℕ))
  have hfloor : (n:ℝ)≤4*(((n-1)/4:ℕ):ℝ)+4 := by
    exact_mod_cast (show n≤4*((n-1)/4)+4 by omega)
  have hsR : 10000*(s:ℝ)≤n := by exact_mod_cast hs'
  linarith only [hFr,hsizeR,hfloor,hsR,hNr,Nat.cast_nonneg (α:=ℝ) n]

/-- Exact maximum cardinality for all sufficiently large ground sets. -/
theorem eventual_exact_value :
    ∀ᶠ n : ℕ in atTop,Erdos272.maxArithInterCard n=targetSize n := by
  filter_upwards [eventual_kernel,eventually_ge_atTop 1] with n hk hn
  obtain ⟨F,hF,hFcard⟩ := max_is_attained n
  have hlow := exact_lower_bound hn
  have hsize : targetSize n≤F.card := by rwa [hFcard]
  obtain ⟨c,hc,hcenter⟩ := hk F hF hsize
  have hupper := centered_exact_bound hF hc hcenter
  have hdef := centerDefect_le hc
  have hbase := baseline_eq hn
  apply le_antisymm _ hlow
  rw [←hFcard]
  unfold targetSize
  omega

/-- Written exact statement with no abbreviations in the value target. -/
theorem erdos272_eventual_exact_and_kernel :
    ∀ᶠ n : ℕ in atTop,
      Erdos272.maxArithInterCard n=n.choose 2+1+(n-1)/4 ∧
      ∀ F : Finset (Finset ℕ),Erdos272.IsArithInterSet n F →
        n.choose 2+1+(n-1)/4≤F.card →
        ∃ c∈Icc 1 n,∀ S∈F,c∈S := by
  filter_upwards [eventual_exact_value,eventual_kernel] with n hval hkernel
  exact ⟨hval,hkernel⟩

end Erdos272Eventual
