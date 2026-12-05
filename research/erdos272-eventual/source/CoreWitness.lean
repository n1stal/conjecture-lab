/- Localized private-pair proof
   for the long interval core, avoiding global-size error. -/
module
public import AvoiderCore

@[expose] public section
namespace Erdos272Eventual
open Finset Erdos272Prior

/-- If no intrinsic witness uses the first hit p of a right-hand core,
    then p is close to the start of that core. The proof uses actual AP
    covers and consecutive points, rather than a surrogate closure. -/
theorem bad_anchor_near_start {S : Finset ℕ} {c a b p : ℕ}
    (hC : IsCrooked S) (hc : c∈S) (hca : c<a) (hp : p∈S)
    (hap : a≤p) (hpb : p≤b)
    (hmin : ∀ x∈S,a≤x → x≤b → p≤x)
    (hno : ¬HasWitnessAt S c p) : p-c < 2*(a-c) := by
  by_contra hfar
  have hpC : p∈S.erase c := Finset.mem_erase.mpr ⟨by omega,hp⟩
  have hcover := allTriplesCovered_of_no_witnessAt hc hpC hno
  have hcon : ConsecutiveIn S c p := by
    refine ⟨hc,hp,by omega,?_⟩
    intro x hx hcxp
    obtain ⟨U,hUS,⟨l,hAP⟩,hTriple⟩ := hcover x hx
    have hcU : c∈U := hTriple (by simp)
    have hpU : p∈U := hTriple (by simp)
    have hxU : x∈U := hTriple (by simp)
    have hUtwo : 2≤U.card := by
      have hpairs : ({c,p}:Finset ℕ)⊆U := by simp [Finset.insert_subset_iff,hcU,hpU]
      have hh := Finset.card_le_card hpairs
      simpa [show c≠p by omega] using hh
    obtain ⟨z,d,hd,hrep⟩ := nat_ap_eq_natAP hAP hUtwo
    obtain ⟨i,hi,hci⟩ := mem_natAP.mp (hrep ▸ hcU)
    obtain ⟨j,hj,hxj⟩ := mem_natAP.mp (hrep ▸ hxU)
    obtain ⟨k,hk,hpk⟩ := mem_natAP.mp (hrep ▸ hpU)
    have hij : i<j := by
      by_contra hn
      have hjle : j ≤ i := by omega
      have hm := Nat.mul_le_mul_right d hjle
      omega
    have hjk : j<k := by
      by_contra hn
      have hkle : k ≤ j := by omega
      have hm := Nat.mul_le_mul_right d hkle
      omega
    have hk2 : i+2 ≤ k := by omega
    have hmul := Nat.mul_le_mul_right d hk2
    have h2d : c+2*d≤p := by nlinarith only [hmul,hci,hpk]
    have hprevU : z+(k-1)*d∈U := by
      rw [hrep]
      exact mem_natAP.mpr ⟨k-1,by omega,rfl⟩
    have hpred : z+(k-1)*d+d=p := by
      have hk' : (k-1)+1=k := by omega
      have hmul' := congrArg (fun t : ℕ=>t*d) hk'
      change ((k-1)+1)*d=k*d at hmul'
      rw [Nat.add_mul,one_mul] at hmul'
      omega
    have hprev : p-d∈S := by
      have heq : p-d=z+(k-1)*d := by omega
      rw [heq]
      exact hUS hprevU
    have hge : a≤p-d := by omega
    have hle : p-d≤b := by omega
    have hmin' := hmin (p-d) hprev hge hle
    omega
  obtain ⟨x,hx,hxc,hxp,hmissing⟩ := consecutive_has_missing_cover hC hcon
  exact hmissing (hcover x hx)

/-- A wide empty middle between two consecutive outside points forces an
    intrinsic private link pair through c. -/
theorem wide_gap_private_pair {S : Finset ℕ} {c u v : ℕ}
    (hc : c∈S) (hcu : c<u) (hcon : ConsecutiveIn S u v)
    (hwide : u-c<v-u) : IsWitnessPair S c {u,v} := by
  refine ⟨by simp [hcon.2.2.1.ne],?_,?_⟩
  · intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact Finset.mem_erase.mpr ⟨by omega,hcon.1⟩
    · exact Finset.mem_erase.mpr ⟨by have hh:=hcon.2.2.1;omega,hcon.2.1⟩
  · rintro ⟨U,hUS,⟨l,hAP⟩,hcover⟩
    have hcU : c∈U := hcover (by simp)
    have huU : u∈U := hcover (by simp)
    have hvU : v∈U := hcover (by simp)
    have hUtwo : 2≤U.card := by
      have hpair : ({c,u}:Finset ℕ)⊆U := by simp [Finset.insert_subset_iff,hcU,huU]
      have hh := Finset.card_le_card hpair
      simpa [hcu.ne] using hh
    obtain ⟨a,d,hd,hrep⟩ := nat_ap_eq_natAP hAP hUtwo
    have hconU := hcon.subset hUS huU hvU
    rw [hrep] at hconU
    have hdsize := natAP_step_of_consecutive hd hconU
    have hdiv := natAP_dvd_anchorDistance (hrep ▸ hcU) (hrep ▸ huU)
    have hdist : anchorDistance c u=u-c := by simp [anchorDistance,hcu.le]
    rw [hdist] at hdiv
    have hle := Nat.le_of_dvd (by omega : 0<u-c) hdiv
    omega

/-- Localized count of members whose covered trace is crooked. Only the
    anchor distance (rather than the ambient n) enters the divisor codes. -/
theorem localized_crooked_trace_card_le {n c m : ℕ} {F : Finset (Finset ℕ)}
    (hF : Erdos272.IsArithInterSet n F) (hc : ∀ S∈F,c∈S)
    (p : {S // S∈F}→ℕ)
    (hp : ∀ S,p S∈S.val ∧ c<p S)
    (hnear : ∀ S,p S-c≤m)
    (hcover : ∀ S,AllTriplesCovered S.val c (p S))
    (hcrooked : ∀ S,IsCrooked (traceAt S.val c (p S))) :
    F.card ≤ ∑ t∈Icc 1 m,t.divisors.card^2 := by
  classical
  let A := {S : Finset ℕ // S∈F}
  have hex : ∀ S : A,∃ d e : ℕ,0<d ∧ 0<e ∧
      d∣anchorDistance c (p S) ∧ e∣anchorDistance c (p S) ∧
      IncompatibleTraceCode S.val c (p S) d e := by
    intro S
    exact exists_incompatible_trace_code (hc S.val S.property) (hp S).2.ne
      (hcover S) (hcrooked S)
  choose d e hd he hdDiv heDiv hCode using hex
  let U : Finset (Σ _ : ℕ,ℕ×ℕ) := (Icc 1 m).sigma (fun t=>t.divisors.product t.divisors)
  let f : A→(Σ _ : ℕ,ℕ×ℕ) := fun S=>⟨p S-c,d S,e S⟩
  have hmaps : Set.MapsTo f (↑(Finset.univ:Finset A):Set A) (↑U:Set _) := by
    intro S hS
    have hpos : 0<p S-c := by have hh:=(hp S).2;omega
    have hdist : anchorDistance c (p S)=p S-c := by simp [anchorDistance,(hp S).2.le]
    refine Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hpos,hnear S⟩,?_⟩
    have hd' : d S∣p S-c := by rw [←hdist];exact hdDiv S
    have he' : e S∣p S-c := by rw [←hdist];exact heDiv S
    exact Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hd',hpos.ne'⟩,
      Nat.mem_divisors.mpr ⟨he',hpos.ne'⟩⟩
  have hinj : Function.Injective f := by
    intro S T heq
    have hpST' := congrArg Sigma.fst heq
    change p S-c=p T-c at hpST'
    have hpST : p S=p T := by have hs:=(hp S).2;have ht:=(hp T).2;omega
    have hdST : d S=d T := congrArg (fun q : Σ _ : ℕ,ℕ×ℕ=>q.2.1) heq
    have heST : e S=e T := congrArg (fun q : Σ _ : ℕ,ℕ×ℕ=>q.2.2) heq
    apply Subtype.ext
    exact (trace_code_private hF S.property T.property (hCode S)
      (by simpa only [hpST,hdST] using (hCode T).1)
      (by simpa only [hpST,heST] using (hCode T).2.1)).symm
  have hcard := Finset.card_le_card_of_injOn f hmaps hinj.injOn
  simpa [A,U,Finset.card_sigma,Finset.card_product,pow_two] using hcard


lemma dvd_anchorDistance_modEq {c z d : ℕ} (h : d∣anchorDistance c z) : Nat.ModEq d c z := by
  rcases le_total c z with hc | hz
  · apply (Nat.modEq_iff_dvd' hc).mpr
    simpa [anchorDistance,hc] using h
  · apply Nat.ModEq.symm
    apply (Nat.modEq_iff_dvd' hz).mpr
    simpa [anchorDistance,hz] using h

/-- Localized count for AP-trace members. Each receives a code consisting of
    a small divisor step, a side bit, and a private-pair endpoint in X. -/
theorem localized_APtrace_card_le {n c m : ℕ} {F : Finset (Finset ℕ)} {X : Finset ℕ}
    (hF : Erdos272.IsArithInterSet n F) (hc : ∀ S∈F,c∈S)
    (hcrooked : ∀ S∈F,IsCrooked S)
    (p : {S // S∈F}→ℕ) (hp : ∀ S,p S∈S.val ∧ c<p S)
    (hnear : ∀ S,p S-c≤m) (hcover : ∀ S,AllTriplesCovered S.val c (p S))
    (hAP : ∀ S,∃ l : ℕ∞,(traceAt S.val c (p S):Set ℕ).IsAPOfLength l)
    (hX : ∀ S∈F,∀ Q,IsWitnessPair S c Q → Q⊆X) :
    F.card≤2*∑ d∈Icc 1 m,(X.filter (fun z=>Nat.ModEq d c z)).card := by
  classical
  let A := {S : Finset ℕ // S∈F}
  have hex : ∀ S : A,∃ d a z : ℕ,0<d ∧ d≤m ∧
      anchorDistance c a=d ∧ IsWitnessPair S.val c {a,z} ∧
      z∈X ∧ Nat.ModEq d c z := by
    intro S
    obtain ⟨d,hd,hddiv,htrace,hgrid⟩ := allTriplesCovered_grid_of_APtrace
      (hc S.val S.property) (hp S).1 (hp S).2.ne (hcover S) (hAP S)
    obtain ⟨a,hcon,haDist⟩ := apTrace_neighbor (hp S).2.ne hd hddiv htrace
    obtain ⟨z,hW⟩ : ∃ z,IsWitnessPair S.val c {a,z} := by
      rcases hcon with hcon | hcon
      · exact witness_pair_of_right_neighbor (hcrooked S.val S.property) hcon
      · exact witness_pair_of_left_neighbor (hcrooked S.val S.property) hcon
    have hdle : d≤m := by
      have hh := Nat.le_of_dvd (anchorDistance_pos (hp S).2.ne) hddiv
      have hdist : anchorDistance c (p S)=p S-c := by simp [anchorDistance,(hp S).2.le]
      rw [hdist] at hh
      exact hh.trans (hnear S)
    have hzS : z∈S.val := Finset.mem_of_mem_erase (hW.2.1 (by simp))
    exact ⟨d,a,z,hd,hdle,haDist,hW,hX S.val S.property {a,z} hW (by simp),
      dvd_anchorDistance_modEq (hgrid z hzS)⟩
  choose d a z hd hdle haDist hW hzX hzmod using hex
  let U : Finset (Σ _ : ℕ,Bool×ℕ) := (Icc 1 m).sigma (fun d=>
    (Finset.univ:Finset Bool).product (X.filter (fun z=>Nat.ModEq d c z)))
  let f : A→(Σ _ : ℕ,Bool×ℕ) := fun S=>⟨d S,decide (c≤a S),z S⟩
  have hmaps : Set.MapsTo f (↑(Finset.univ:Finset A):Set A) (↑U:Set _) := by
    intro S hS
    exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hd S,hdle S⟩,
      Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_filter.mpr ⟨hzX S,hzmod S⟩⟩⟩
  have hinj : Function.Injective f := by
    intro S T heq
    have hdST : d S=d T := congrArg Sigma.fst heq
    have hs : decide (c≤a S)=decide (c≤a T) := congrArg (fun q : Σ _ : ℕ,Bool×ℕ=>q.2.1) heq
    have hz : z S=z T := congrArg (fun q : Σ _ : ℕ,Bool×ℕ=>q.2.2) heq
    have hdist := (haDist S).trans (hdST.trans (haDist T).symm)
    have ha := anchorDistance_inj_of_side hdist hs
    apply Subtype.ext
    exact (witness_pair_private hF S.property T.property (hc S.val S.property)
      (hc T.val T.property) (hW S) (by rw [ha,hz]; exact (hW T).2.1.trans (Finset.erase_subset _ _))).symm
  have hcard := Finset.card_le_card_of_injOn f hmaps hinj.injOn
  simpa [A,U,Finset.card_sigma,Finset.card_product,Finset.mul_sum] using hcard

/-- Exterior residue pool; the complement can include c, which only makes
    its upper bound larger. -/
noncomputable def exterior (n a b : ℕ) : Finset ℕ := Icc 1 n \ Icc a b

lemma exterior_residue_card_le {n a b c d : ℕ} (hab : a≤b) :
    ((exterior n a b).filter (fun z=>Nat.ModEq d c z)).card ≤
      (a-1)/d+(n-b)/d+2 := by
  classical
  let X := (exterior n a b).filter (fun z=>Nat.ModEq d c z)
  let L := X.filter (fun z=>z<a)
  let R := X.filter (fun z=>¬z<a)
  have hLs : L⊆Icc 1 (a-1) := by
    intro z hz
    have hx := Finset.mem_filter.mp hz
    have hzI := Finset.mem_sdiff.mp (Finset.mem_filter.mp hx.1).1
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hzI.1).1,by omega⟩
  have hRs : R⊆Icc (b+1) n := by
    intro z hz
    have hx := Finset.mem_filter.mp hz
    have hzI := Finset.mem_sdiff.mp (Finset.mem_filter.mp hx.1).1
    have hout := hzI.2
    simp only [Finset.mem_Icc] at hout
    exact Finset.mem_Icc.mpr ⟨by omega,(Finset.mem_Icc.mp hzI.1).2⟩
  have hL := residue_interval_card_le hLs (fun z hz=>(Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).2)
  have hR := residue_interval_card_le hRs (fun z hz=>(Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).2)
  have hL' : L.card≤(a-1)/d+1 := hL.trans (Nat.add_le_add_right (Nat.div_le_div_right (by omega)) 1)
  have hR' : R.card≤(n-b)/d+1 := hR.trans (Nat.add_le_add_right (Nat.div_le_div_right (by omega)) 1)
  have hpart := Finset.card_filter_add_card_filter_not (s:=X) (fun z=>z<a)
  change L.card+R.card=X.card at hpart
  change X.card≤_
  omega

/-- Real exterior residue sum, depending on the total exterior width,
    not on the ambient high endpoint. -/
theorem exterior_residue_sum_le {n a b c m : ℕ} (hab : a≤b) :
    (∑ d∈Icc 1 m,(((exterior n a b).filter (fun z=>Nat.ModEq d c z)).card:ℝ)) ≤
      ((a-1:ℕ)+(n-b:ℕ):ℝ)*reciprocalSum m+2*(m:ℝ) := by
  classical
  have hsum : (∑ d∈Icc 1 m,(((exterior n a b).filter (fun z=>Nat.ModEq d c z)).card:ℝ)) ≤
      ∑ d∈Icc 1 m,((((a-1:ℕ):ℝ)+(n-b:ℕ))/d+2) := by
    apply Finset.sum_le_sum
    intro d hd
    have hdpos := (Finset.mem_Icc.mp hd).1
    have h := exterior_residue_card_le (n:=n) (c:=c) (d:=d) hab
    have hR : (((exterior n a b).filter (fun z=>Nat.ModEq d c z)).card:ℝ) ≤
        (((a-1)/d:ℕ):ℝ)+(((n-b)/d:ℕ):ℝ)+2 := by exact_mod_cast h
    have hdiv (x : ℕ) : ((x/d:ℕ):ℝ)≤(x:ℝ)/d := by
      have hnat := Nat.div_mul_le_self x d
      have hcast : ((x/d:ℕ):ℝ)*(d:ℝ)≤x := by exact_mod_cast hnat
      exact (le_div_iff₀ (by exact_mod_cast hdpos : (0:ℝ)<d)).mpr hcast
    rw [add_div]
    linarith only [hR,hdiv (a-1),hdiv (n-b)]
  have hrewrite : (∑ d∈Icc 1 m,((((a-1:ℕ):ℝ)+(n-b:ℕ))/d+2))=
      ((a-1:ℕ)+(n-b:ℕ):ℝ)*reciprocalSum m+2*(m:ℝ) := by
    rw [Finset.sum_add_distrib]
    simp only [div_eq_mul_inv,←Finset.mul_sum,reciprocalSum,
      Finset.sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul,Nat.cast_add]
    ring
  exact hsum.trans_eq hrewrite


/-- Finite localized bound on crooked centered members meeting the core but
    lacking an intrinsic witness that meets the core. The polynomial-log
    loss depends only on the exterior size and small anchor range. -/
theorem touching_core_exception_bound {n c a b : ℕ} {F : Finset (Finset ℕ)}
    (hF : Erdos272.IsArithInterSet n F) (hca : c<a) (hab : a≤b)
    (hc : ∀ S∈F,c∈S) (hcrooked : ∀ S∈F,IsCrooked S)
    (hmet : ∀ S∈F,(S∩Icc a b).Nonempty)
    (hbad : ∀ S∈F,∀ Q,IsWitnessPair S c Q → Disjoint Q (Icc a b)) :
    (F.card:ℝ) ≤
      (2*(a-c):ℕ)*reciprocalSum (2*(a-c))^3+
      2*((((a-1:ℕ)+(n-b:ℕ):ℝ))*reciprocalSum (2*(a-c))+2*(2*(a-c):ℕ)) := by
  classical
  let m := 2*(a-c)
  let p : {S // S∈F}→ℕ := fun S=>(S.val∩Icc a b).min' (hmet S.val S.property)
  have hp : ∀ S : {S // S∈F},p S∈S.val ∧ c<p S := by
    intro S
    have hh : p S∈S.val∩Icc a b := Finset.min'_mem (S.val∩Icc a b) (hmet S.val S.property)
    exact ⟨(Finset.mem_inter.mp hh).1,hca.trans_le (Finset.mem_Icc.mp (Finset.mem_inter.mp hh).2).1⟩
  have hpCore : ∀ S : {S // S∈F},p S∈Icc a b := by
    intro S
    exact (Finset.mem_inter.mp (Finset.min'_mem (S.val∩Icc a b) (hmet S.val S.property))).2
  have hno : ∀ S : {S // S∈F}, ¬HasWitnessAt S.val c (p S) := by
    intro S hex
    obtain ⟨z,hW⟩ := hex
    exact Finset.disjoint_left.mp (hbad S.val S.property {p S,z} hW) (by simp) (hpCore S)
  have hcover : ∀ S : {S // S∈F},AllTriplesCovered S.val c (p S) := by
    intro S
    exact allTriplesCovered_of_no_witnessAt (hc S.val S.property)
      (Finset.mem_erase.mpr ⟨(hp S).2.ne',(hp S).1⟩) (hno S)
  have hnear : ∀ S : {S // S∈F},p S-c≤m := by
    intro S
    have hh := bad_anchor_near_start (hcrooked S.val S.property) (hc S.val S.property)
      hca (hp S).1 (Finset.mem_Icc.mp (hpCore S)).1 (Finset.mem_Icc.mp (hpCore S)).2
      (fun x hx hax hxb=>Finset.min'_le _ x (Finset.mem_inter.mpr ⟨hx,Finset.mem_Icc.mpr ⟨hax,hxb⟩⟩))
      (hno S)
    exact hh.le
  let C := F.filter (fun S=> ∃ h:S∈F,IsCrooked (traceAt S c (p ⟨S,h⟩)))
  let D := F.filter (fun S=> ¬∃ h:S∈F,IsCrooked (traceAt S c (p ⟨S,h⟩)))
  have hCF : C⊆F := Finset.filter_subset _ _
  have hDF : D⊆F := Finset.filter_subset _ _
  have hC := localized_crooked_trace_card_le (admissible_subfamily hF hCF)
    (fun S hS=>hc S (hCF hS)) (fun S=>p ⟨S.val,hCF S.property⟩)
    (fun S=>hp ⟨S.val,hCF S.property⟩) (fun S=>hnear ⟨S.val,hCF S.property⟩)
    (fun S=>hcover ⟨S.val,hCF S.property⟩)
    (fun S=>by obtain ⟨h,hC'⟩ := (Finset.mem_filter.mp S.property).2; exact hC')
  have hD := localized_APtrace_card_le (admissible_subfamily hF hDF)
    (fun S hS=>hc S (hDF hS)) (fun S hS=>hcrooked S (hDF hS))
    (fun S=>p ⟨S.val,hDF S.property⟩)
    (fun S=>hp ⟨S.val,hDF S.property⟩) (fun S=>hnear ⟨S.val,hDF S.property⟩)
    (fun S=>hcover ⟨S.val,hDF S.property⟩)
    (fun S=>by
      apply of_not_not
      intro hC'
      exact (Finset.mem_filter.mp S.property).2 ⟨hDF S.property,hC'⟩)
    (X:=exterior n a b)
    (fun S hS Q hQ=>by
      intro x hx
      have hxS := Finset.mem_of_mem_erase (hQ.2.1 hx)
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_powerset.mp (hF.1 (hDF hS)) hxS,
        Finset.disjoint_left.mp (hbad S (hDF hS) Q hQ) hx⟩)
  have hCR : (C.card:ℝ)≤∑ t∈Icc 1 m,(t.divisors.card:ℝ)^2 := by exact_mod_cast hC
  have hDR : (D.card:ℝ)≤2*∑ d∈Icc 1 m,(((exterior n a b).filter (fun z=>Nat.ModEq d c z)).card:ℝ) := by
    exact_mod_cast hD
  have hpart : (C.card:ℝ)+(D.card:ℝ)=F.card := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s:=F)
      (fun S=>∃ h:S∈F,IsCrooked (traceAt S c (p ⟨S,h⟩)))
  have hmoment := divisor_second_moment_le_reciprocalSum m
  have hsum := exterior_residue_sum_le (n:=n) (c:=c) (m:=m) hab
  change (F.card:ℝ)≤(m:ℝ)*reciprocalSum m^3+2*((((a-1:ℕ)+(n-b:ℕ):ℝ))*reciprocalSum m+2*(m:ℝ))
  linarith only [hCR,hDR,hpart,hmoment,hsum]

/-- When the core is very long, a centered member missing it still has a
    private transversal pair by its nearest left/right exterior points.
    All assumptions refer to actual intervals and actual intersections. -/
theorem missing_core_transversal_witness {S : Finset ℕ} {J : Finset (Finset ℕ)} {c a b : ℕ}
    (hc : c∈S) (hca : c<a) (hab : a≤b) (hwide : a-c<b-a)
    (hmiss : Disjoint S (Icc a b))
    (hintervals : ∀ T∈J,∃ u v : ℕ,c<u ∧ u≤a ∧ b≤v ∧ T=Icc u v)
    (hleft : ∃ v, Icc a v∈J) (hright : ∃ u,Icc u b∈J)
    (hmet : ∀ T∈J,(S∩T).Nonempty) :
    ∃ Q,IsWitnessPair S c Q ∧ ∀ T∈J,¬Disjoint Q T := by
  classical
  let L := S.filter (fun x=>c<x ∧ x<a)
  let R := S.filter (fun x=>b<x)
  have hLn : L.Nonempty := by
    obtain ⟨t,ht⟩ := hright
    obtain ⟨x,hx⟩ := hmet (Icc t b) ht
    obtain ⟨hxS,hxI⟩ := Finset.mem_inter.mp hx
    obtain ⟨u,v,hcu,hua,hbv,hrep⟩ := hintervals (Icc t b) ht
    have hx' : x∈Icc u v := hrep ▸ hxI
    have hxc : c<x := hcu.trans_le (Finset.mem_Icc.mp hx').1
    have hxa : x<a := by
      by_contra hn
      exact Finset.disjoint_left.mp hmiss hxS (Finset.mem_Icc.mpr ⟨by omega,(Finset.mem_Icc.mp hxI).2⟩)
    exact ⟨x,Finset.mem_filter.mpr ⟨hxS,hxc,hxa⟩⟩
  have hRn : R.Nonempty := by
    obtain ⟨t,ht⟩ := hleft
    obtain ⟨x,hx⟩ := hmet (Icc a t) ht
    obtain ⟨hxS,hxI⟩ := Finset.mem_inter.mp hx
    have hxb : b<x := by
      by_contra hn
      exact Finset.disjoint_left.mp hmiss hxS (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hxI).1,by omega⟩)
    exact ⟨x,Finset.mem_filter.mpr ⟨hxS,hxb⟩⟩
  let u := L.max' hLn
  let v := R.min' hRn
  have huL : u∈L := Finset.max'_mem L hLn
  have hvR : v∈R := Finset.min'_mem R hRn
  obtain ⟨huS,hcu,hua⟩ := Finset.mem_filter.mp huL
  obtain ⟨hvS,hbv⟩ := Finset.mem_filter.mp hvR
  have hcon : ConsecutiveIn S u v := by
    refine ⟨huS,hvS,by omega,?_⟩
    intro x hx huxv
    by_cases hxa : x<a
    · have hxL : x∈L := Finset.mem_filter.mpr ⟨hx,by omega,hxa⟩
      have := Finset.le_max' L x hxL
      omega
    by_cases hxb : x≤b
    · exact Finset.disjoint_left.mp hmiss hx (Finset.mem_Icc.mpr ⟨by omega,hxb⟩)
    · have hxR : x∈R := Finset.mem_filter.mpr ⟨hx,by omega⟩
      have := Finset.min'_le R x hxR
      omega
  have hprivate := wide_gap_private_pair hc hcu hcon (by omega : u-c<v-u)
  refine ⟨{u,v},hprivate,?_⟩
  intro T hT hdis
  obtain ⟨x,y,hcx,hxa,hby,hrep⟩ := hintervals T hT
  have huNo : u∉Icc x y := by
    intro hu
    exact Finset.disjoint_left.mp hdis (by simp) (hrep.symm ▸ hu)
  have hvNo : v∉Icc x y := by
    intro hv
    exact Finset.disjoint_left.mp hdis (by simp) (hrep.symm ▸ hv)
  have hux : u<x := by
    by_contra hn
    exact huNo (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)
  have hyv : y<v := by
    by_contra hn
    exact hvNo (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)
  obtain ⟨w,hw⟩ := hmet T hT
  obtain ⟨hwS,hwT⟩ := Finset.mem_inter.mp hw
  rw [hrep] at hwT
  exact hcon.2.2.2 w hwS ⟨hux.trans_le (Finset.mem_Icc.mp hwT).1,
    (Finset.mem_Icc.mp hwT).2.trans_lt hyv⟩

end Erdos272Eventual
