/-
# Independent intrinsic trace witnesses

Finite arithmetic arguments for the local forms of Szabó's witness lemma.
The actual `HasAPCover` refers to literal FC arithmetic progressions.  No
uncleared earlier proof source is imported. Source-only alternate draft.
-/
module
public import LicensedPriorTraceGeometry

@[expose] public section
namespace Erdos272Prior
open Finset
open scoped Classical

/-- If a point has no intrinsic unspanned link through the center, every
triple involving the two anchors is covered by an AP. -/
theorem allTriplesCovered_of_no_witnessAt {S : Finset ℕ} {c p : ℕ}
    (hc : c∈S) (hp : p∈S.erase c) (hno : ¬HasWitnessAt S c p) :
    AllTriplesCovered S c p := by
  intro x hx
  obtain ⟨hpc,hpS⟩:=Finset.mem_erase.mp hp
  by_cases hrep : x=c ∨ x=p
  · exact trace_cover_repeated hc hpS hrep
  · by_contra hn
    have hxc : x≠c := fun he=>hrep (Or.inl he)
    have hxp : x≠p := fun he=>hrep (Or.inr he)
    apply hno
    refine ⟨x,?_,?_,?_⟩
    · simp [hxp.symm]
    · intro y hy
      simp only [Finset.mem_insert,Finset.mem_singleton] at hy
      rcases hy with rfl|rfl
      · exact hp
      · exact Finset.mem_erase.mpr ⟨hxc,hx⟩
    · exact hn

/-- Any AP covering a genuinely consecutive pair has exactly its gap as step. -/
private lemma cover_consecutive_rep {S A : Finset ℕ} {u v : ℕ}
    (hcon : ConsecutiveIn S u v) (hAS : A⊆S)
    (hu : u∈A) (hv : v∈A) (hAP : ∃l:ℕ∞,(A:Set ℕ).IsAPOfLength l) :
    ∃ a : ℕ,A=natAP a (v-u) A.card := by
  obtain ⟨l,hl⟩:=hAP
  have hcA:=hcon.subset hAS hu hv
  obtain ⟨a,d,hd,hrep⟩:=nat_ap_eq_natAP hl hcA.card_ge_two
  have hcNat : ConsecutiveIn (natAP a d A.card) u v := by
    exact (congrArg (fun T : Finset ℕ=>ConsecutiveIn T u v) hrep).mp hcA
  have heq:=natAP_step_of_consecutive hd hcNat
  exact ⟨a,by simpa only [heq] using hrep⟩

/-- A family all of whose consecutive-anchor triples are AP-covered is itself
an AP. Congruence follows from each cover, and the covers of the two extreme
points fill the whole grid. -/
private lemma consecutive_all_cover_AP {S : Finset ℕ} {u v : ℕ}
    (hcon : ConsecutiveIn S u v) (hcover : AllTriplesCovered S u v) :
    ∃l:ℕ∞,(S:Set ℕ).IsAPOfLength l := by
  let d := v-u
  have hd : 0<d := by unfold d;have h:=hcon.2.2.1;omega
  have hn : S.Nonempty := ⟨u,hcon.1⟩
  let a := S.min' hn
  let b := S.max' hn
  have ha : a∈S := Finset.min'_mem _ _
  have hb : b∈S := Finset.max'_mem _ _
  have halow : ∀x∈S,a≤x := fun x hx=>Finset.min'_le _ _ hx
  have hbhigh : ∀x∈S,x≤b := fun x hx=>Finset.le_max' _ _ hx
  have hab : a≤b := halow b hb
  have hcong : ∀x∈S,Nat.ModEq d u x := by
    intro x hx
    obtain ⟨A,hAS,hA,htriple⟩:=hcover x hx
    have huA : u∈A := htriple (by simp)
    have hvA : v∈A := htriple (by simp)
    have hxA : x∈A := htriple (by simp)
    obtain ⟨z,hrep⟩:=cover_consecutive_rep hcon hAS huA hvA hA
    have huN : u∈natAP z d A.card := (trace_mem_transport hrep).mp huA
    have hxN : x∈natAP z d A.card := (trace_mem_transport hrep).mp hxA
    exact trace_modEq_of_anchor (natAP_dvd_anchorDistance huN hxN)
  obtain ⟨L,hLS,hLAP,hLtriple⟩:=hcover a ha
  obtain ⟨R,hRS,hRAP,hRtriple⟩:=hcover b hb
  have huL : u∈L := hLtriple (by simp)
  have hvL : v∈L := hLtriple (by simp)
  have haL : a∈L := hLtriple (by simp)
  have huR : u∈R := hRtriple (by simp)
  have hvR : v∈R := hRtriple (by simp)
  have hbR : b∈R := hRtriple (by simp)
  obtain ⟨zL,hLrep⟩:=cover_consecutive_rep hcon hLS huL hvL hLAP
  obtain ⟨zR,hRrep⟩:=cover_consecutive_rep hcon hRS huR hvR hRAP
  have hS : S=apTrace a b d := by
    ext x
    rw [mem_apTrace hd,min_eq_left hab,max_eq_right hab]
    constructor
    · intro hx
      have hlo:=halow x hx
      have hhi:=hbhigh x hx
      have hm : Nat.ModEq d a x := (hcong a ha).symm.trans (hcong x hx)
      exact ⟨hlo,hhi,(Nat.modEq_iff_dvd' hlo).mp hm⟩
    · rintro ⟨hlo,hhi,hdiv⟩
      by_cases hxu : x≤u
      · have haN : a∈natAP zL d L.card := (trace_mem_transport hLrep).mp haL
        have huN : u∈natAP zL d L.card := (trace_mem_transport hLrep).mp huL
        exact hLS ((trace_mem_transport hLrep).mpr (natAP_between hd haN huN hlo hxu hdiv))
      · have hux : u≤x := by omega
        have hm : Nat.ModEq d u x := (hcong a ha).trans ((Nat.modEq_iff_dvd' hlo).mpr hdiv)
        have hd2 := (Nat.modEq_iff_dvd' hux).mp hm
        have huN : u∈natAP zR d R.card := (trace_mem_transport hRrep).mp huR
        have hbN : b∈natAP zR d R.card := (trace_mem_transport hRrep).mp hbR
        exact hRS ((trace_mem_transport hRrep).mpr (natAP_between hd huN hbN hux hhi hd2))
  rw [hS]
  exact apTrace_isAP hd

theorem consecutive_has_missing_cover {S : Finset ℕ} {u v : ℕ}
    (hcrooked : IsCrooked S) (hcon : ConsecutiveIn S u v) :
    ∃ b∈S,b≠u ∧ b≠v ∧ ¬HasAPCover S {u,v,b} := by
  classical
  by_contra hn
  have hcover : AllTriplesCovered S u v := by
    intro x hx
    by_cases h : x=u ∨ x=v
    · exact trace_cover_repeated hcon.1 hcon.2.1 h
    · by_contra hno
      exact hn ⟨x,hx,fun he=>h (Or.inl he),fun he=>h (Or.inr he),hno⟩
  exact hcrooked (consecutive_all_cover_AP hcon hcover)

theorem witness_pair_of_right_neighbor {S : Finset ℕ} {c a : ℕ}
    (hcrooked : IsCrooked S) (hcon : ConsecutiveIn S c a) :
    ∃ b,IsWitnessPair S c {a,b} := by
  obtain ⟨b,hb,hbc,hba,hno⟩:=consecutive_has_missing_cover hcrooked hcon
  refine ⟨b,?_,?_,?_⟩
  · simp [hba.symm]
  · intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact Finset.mem_erase.mpr ⟨hcon.2.2.1.ne',hcon.2.1⟩
    · exact Finset.mem_erase.mpr ⟨hbc,hb⟩
  · exact hno

theorem witness_pair_of_left_neighbor {S : Finset ℕ} {c a : ℕ}
    (hcrooked : IsCrooked S) (hcon : ConsecutiveIn S a c) :
    ∃ b,IsWitnessPair S c {a,b} := by
  obtain ⟨b,hb,hba,hbc,hno⟩:=consecutive_has_missing_cover hcrooked hcon
  refine ⟨b,?_,?_,?_⟩
  · simp [hba.symm]
  · intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact Finset.mem_erase.mpr ⟨hcon.2.2.1.ne,hcon.1⟩
    · exact Finset.mem_erase.mpr ⟨hbc,hb⟩
  · intro h
    apply hno
    have he : ({a,c,b}:Finset ℕ)={c,a,b} := by
      ext x
      simp only [Finset.mem_insert,Finset.mem_singleton]
      tauto
    rw [he]
    exact h

/-- If all anchor triples are covered and the trace itself is an AP, then
its step divides the distance from the center to every actual set member. -/
theorem allTriplesCovered_grid_of_APtrace {S : Finset ℕ} {c p : ℕ}
    (hc : c∈S) (hp : p∈S) (hcp : c≠p) (hcover : AllTriplesCovered S c p)
    (hTAP : ∃l:ℕ∞,(traceAt S c p:Set ℕ).IsAPOfLength l) :
    ∃d:ℕ,0<d ∧ d∣anchorDistance c p ∧ traceAt S c p=apTrace c p d ∧
      ∀x∈S,d∣anchorDistance c x := by
  obtain ⟨d,hd,hdiv,hclip,_hgrid⟩:=actual_AP_clip (traceAt_left hc) (traceAt_right hp) hcp hTAP
  have htrace : traceAt S c p=apTrace c p d := (traceAt_idem S c p).symm.trans hclip
  refine ⟨d,hd,hdiv,htrace,?_⟩
  intro x hx
  obtain ⟨A,hAS,hAP,htriple⟩:=hcover x hx
  have hcA : c∈A := htriple (by simp)
  have hpA : p∈A := htriple (by simp)
  have hxA : x∈A := htriple (by simp)
  obtain ⟨e,he,hediv,heq,hgridA⟩:=actual_AP_clip hcA hpA hcp hAP
  have hsub := traceAt_mono hAS c p
  rw [heq,htrace] at hsub
  exact (apTrace_step_divides hcp hd he hediv hsub).trans (hgridA x hxA)

/-- The first trace point after or before the center is an actual consecutive
neighbor, not merely a point of an auxiliary arithmetic progression. -/
theorem apTrace_neighbor {S : Finset ℕ} {c p d : ℕ} (hcp : c≠p)
    (hd : 0<d) (hdiv : d∣anchorDistance c p)
    (htrace : traceAt S c p=apTrace c p d) :
    ∃a:ℕ,(ConsecutiveIn S c a ∨ ConsecutiveIn S a c) ∧ anchorDistance c a=d := by
  have hdle := Nat.le_of_dvd (anchorDistance_pos hcp) hdiv
  have hcT : c∈traceAt S c p := (trace_mem_transport htrace).mpr (apTrace_c_mem hd hdiv)
  have hcS := traceAt_subset hcT
  rcases lt_or_gt_of_ne hcp with hcp'|hpc
  · have hdistle : d≤p-c := by simpa [anchorDistance,hcp'.le] using hdle
    have hdle' : c+d≤p := by omega
    have haG : c+d∈apTrace c p d := by
      simpa [min_eq_left hcp'.le] using apTrace_lower_step hcp hd hdiv
    have haT : c+d∈traceAt S c p := (trace_mem_transport htrace).mpr haG
    refine ⟨c+d,Or.inl ⟨hcS,traceAt_subset haT,by omega,?_⟩,?_⟩
    · intro x hxS hxbetween
      have hxT : x∈traceAt S c p := Finset.mem_inter.mpr ⟨hxS,
        Finset.mem_Icc.mpr ⟨by rw [min_eq_left hcp'.le];omega,by rw [max_eq_right hcp'.le];omega⟩⟩
      have hdivx := (mem_apTrace hd).mp ((trace_mem_transport htrace).mp hxT)
      have hdiv' : d∣x-c := by simpa [min_eq_left hcp'.le] using hdivx.2.2
      have hlow := Nat.le_of_dvd (show 0<x-c by omega) hdiv'
      omega
    · simp [anchorDistance,show c≤c+d by omega]
  · have hdle' : d≤c-p := by simpa [anchorDistance,hpc.le] using hdle
    let a := c-d
    have hpa : p≤a := by dsimp [a];omega
    have hac : a<c := by dsimp [a];omega
    have hcd : c-a=d := by dsimp [a];omega
    have hpcdiv : d∣c-p := by simpa [anchorDistance,hpc.le] using hdiv
    have hpcmod := (Nat.modEq_iff_dvd' hpc.le).mpr hpcdiv
    have hacmod : Nat.ModEq d a c := (Nat.modEq_iff_dvd' hac.le).mpr (by simp [hcd])
    have hpadiv := (Nat.modEq_iff_dvd' hpa).mp (hpcmod.trans hacmod.symm)
    have haG : a∈apTrace c p d := (mem_apTrace hd).mpr (by
      simpa [min_eq_right hpc.le,max_eq_left hpc.le] using And.intro hpa (And.intro hac.le hpadiv))
    have haT : a∈traceAt S c p := (trace_mem_transport htrace).mpr haG
    refine ⟨a,Or.inr ⟨traceAt_subset haT,hcS,hac,?_⟩,?_⟩
    · intro x hxS hxbetween
      have hpx : p≤x := by omega
      have hxT : x∈traceAt S c p := Finset.mem_inter.mpr ⟨hxS,
        Finset.mem_Icc.mpr ⟨by rwa [min_eq_right hpc.le],by rw [max_eq_left hpc.le];omega⟩⟩
      have hdivx := (mem_apTrace hd).mp ((trace_mem_transport htrace).mp hxT)
      have hdiv' : d∣x-p := by simpa [min_eq_right hpc.le] using hdivx.2.2
      have hpxmod := (Nat.modEq_iff_dvd' hpx).mpr hdiv'
      have hxcdiv := (Nat.modEq_iff_dvd' (show x≤c by omega)).mp (hpxmod.symm.trans hpcmod)
      have hlow := Nat.le_of_dvd (show 0<c-x by omega) hxcdiv
      omega
    · simpa [anchorDistance,hac.le] using hcd

def IncompatibleTraceCode (S : Finset ℕ) (c p d e : ℕ) : Prop :=
  apTrace c p d⊆S ∧ apTrace c p e⊆S ∧ ¬HasAPCover S (apTrace c p d∪apTrace c p e)

/-- A crooked trace has an intrinsic bad triple. Cover the two links to the
anchor separately; their clipped AP grids cannot have a common AP cover. -/
theorem exists_incompatible_trace_code {S : Finset ℕ} {c p : ℕ}
    (hc : c∈S) (hcp : c≠p) (hcover : AllTriplesCovered S c p)
    (hcrooked : IsCrooked (traceAt S c p)) :
    ∃d e:ℕ,0<d ∧ 0<e ∧ d∣anchorDistance c p ∧ e∣anchorDistance c p ∧
      IncompatibleTraceCode S c p d e := by
  have hcT : c∈traceAt S c p := traceAt_left hc
  obtain ⟨Q,hQ⟩:=exists_witness_pair hcrooked hcT
  obtain ⟨x,y,_hxy,hQeq⟩:=Finset.card_eq_two.mp hQ.1
  rw [hQeq] at hQ
  have hxT : x∈traceAt S c p := Finset.mem_of_mem_erase (hQ.2.1 (by simp))
  have hyT : y∈traceAt S c p := Finset.mem_of_mem_erase (hQ.2.1 (by simp))
  have hxS := traceAt_subset hxT
  have hyS := traceAt_subset hyT
  obtain ⟨A,hAS,hAAP,hA⟩:=hcover x hxS
  obtain ⟨B,hBS,hBAP,hB⟩:=hcover y hyS
  have hcA : c∈A := hA (by simp)
  have hpA : p∈A := hA (by simp)
  have hxA : x∈A := hA (by simp)
  have hcB : c∈B := hB (by simp)
  have hpB : p∈B := hB (by simp)
  have hyB : y∈B := hB (by simp)
  obtain ⟨d,hd,hdd,hAd,_hAdgrid⟩:=actual_AP_clip hcA hpA hcp hAAP
  obtain ⟨e,he,hed,hBe,_hBegrid⟩:=actual_AP_clip hcB hpB hcp hBAP
  have hxD : x∈apTrace c p d := (trace_mem_transport hAd).mp
    (Finset.mem_inter.mpr ⟨hxA,(Finset.mem_inter.mp hxT).2⟩)
  have hyE : y∈apTrace c p e := (trace_mem_transport hBe).mp
    (Finset.mem_inter.mpr ⟨hyB,(Finset.mem_inter.mp hyT).2⟩)
  refine ⟨d,e,hd,he,hdd,hed,?_,?_,?_⟩
  · rw [←hAd]
    exact traceAt_subset.trans hAS
  · rw [←hBe]
    exact traceAt_subset.trans hBS
  · rintro ⟨U,hUS,hUAP,hunion⟩
    have hcU : c∈U := hunion (Finset.mem_union_left _ (apTrace_c_mem hd hdd))
    have hpU : p∈U := hunion (Finset.mem_union_left _ (apTrace_p_mem hd hdd))
    have hxU := hunion (Finset.mem_union_left _ hxD)
    have hyU := hunion (Finset.mem_union_right _ hyE)
    obtain ⟨f,hf,hfd,hUf,_hUfgrid⟩:=actual_AP_clip hcU hpU hcp hUAP
    have htraceUAP : ∃l:ℕ∞,(traceAt U c p:Set ℕ).IsAPOfLength l := by
      rw [hUf]
      exact apTrace_isAP hf
    apply hQ.2.2
    refine ⟨traceAt U c p,traceAt_mono hUS c p,htraceUAP,?_⟩
    intro z hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl|rfl
    · exact traceAt_left hcU
    · exact Finset.mem_inter.mpr ⟨hxU,(Finset.mem_inter.mp hxT).2⟩
    · exact Finset.mem_inter.mpr ⟨hyU,(Finset.mem_inter.mp hyT).2⟩

/-- The incompatible trace code identifies one member of the actual family. -/
theorem trace_code_private {N c p d e : ℕ} {F : Finset (Finset ℕ)} {S T : Finset ℕ}
    (hF : Erdos272.IsArithInterSet N F) (hS : S∈F) (hT : T∈F)
    (hcode : IncompatibleTraceCode S c p d e)
    (hTd : apTrace c p d⊆T) (hTe : apTrace c p e⊆T) : T=S := by
  by_contra hne
  obtain ⟨l,hl,hAP⟩:=hF.2 hS hT (fun h=>hne h.symm)
  apply hcode.2.2
  refine ⟨S∩T,Finset.inter_subset_left,⟨l,hAP⟩,?_⟩
  intro x hx
  rcases Finset.mem_union.mp hx with h|h
  · exact Finset.mem_inter.mpr ⟨hcode.1 h,hTd h⟩
  · exact Finset.mem_inter.mpr ⟨hcode.2.1 h,hTe h⟩

end Erdos272Prior
