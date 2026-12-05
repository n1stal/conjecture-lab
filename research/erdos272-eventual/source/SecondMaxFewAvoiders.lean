/- Actual finite one/two-avoider exclusion; the positive
   defect lemma uses a direct thin-cell injection, not classification. -/
module
public import SecondMaxLedger
public import LoneAvoider
public import LicensedPriorTraceGeometry

@[expose] public section
namespace Erdos272Eventual
open Finset Erdos272Prior
open scoped Classical

lemma primitive_thin_cells {C : Finset ProgressionCell} {L R : ℕ}
    (hb : ∀ p∈C,p.val.1≤L ∧ p.val.2≤R)
    (hthin : ∀ p∈C,p.val.1≤1 ∨ p.val.2≤1) :
    C.card≤(primitivePool C L R).card := by
  classical
  let f : ProgressionCell→ℤ×ℤ := fun p=>
    if p.val.1=0 then (1,(p.val.2:ℤ))
    else if p.val.2=0 then (-(p.val.1:ℤ),-1)
    else (-(p.val.1:ℤ),(p.val.2:ℤ))
  apply Finset.card_le_card_of_injOn f
  · intro p hp
    apply (primitivePool_mem_iff hb).mpr
    refine ⟨p,hp,?_⟩
    by_cases hl : p.val.1=0
    · have hr3 : 3≤p.val.2 := by have := p.property;omega
      have hax : (1,p.val.2)∈axisPairs p.val.2 :=
        mem_axisPairs.mpr ⟨by decide,by omega,hr3,le_rfl,by simp⟩
      simpa [f,hl] using primitiveBadPair_positive hax
    · by_cases hr : p.val.2=0
      · have hl3 : 3≤p.val.1 := by have := p.property;omega
        have hax : (1,p.val.1)∈axisPairs p.val.1 :=
          mem_axisPairs.mpr ⟨by decide,by omega,hl3,le_rfl,by simp⟩
        simpa [f,hl,hr] using primitiveBadPair_negative hax
      · have hcop : p.val.1.Coprime p.val.2 := by
          rcases hthin p hp with h|h
          · have he : p.val.1=1 := by omega
            simp [he]
          · have he : p.val.2=1 := by omega
            simp [he]
        simpa [f,hl,hr] using primitiveBadPair_mixed hcop
  · intro p hp q hq he
    have h1 := congrArg Prod.fst he
    have h2 := congrArg Prod.snd he
    apply Subtype.ext
    by_cases hl : p.val.1=0 <;> by_cases hl' : q.val.1=0
    · simp [f,hl,hl'] at h2
      exact Prod.ext (hl.trans hl'.symm) (by omega)
    · by_cases hr' : q.val.2=0
      · simp [f,hl,hl',hr'] at h1
        omega
      · simp [f,hl,hl',hr'] at h1
        omega
    · by_cases hr : p.val.2=0
      · simp [f,hl,hl',hr] at h1
        omega
      · simp [f,hl,hl',hr] at h1
        omega
    · by_cases hr : p.val.2=0 <;> by_cases hr' : q.val.2=0
      · simp [f,hl,hl',hr,hr'] at h1
        exact Prod.ext (by omega) (hr.trans hr'.symm)
      · simp [f,hl,hl',hr,hr'] at h2
      · simp [f,hl,hl',hr,hr'] at h2
      · simp [f,hl,hl',hr,hr'] at h1 h2
        exact Prod.ext (by omega) (by omega)

def fourGrid (c d : ℕ) : Finset ℕ := {c-2*d,c-d,c+d,c+2*d}

namespace APModels
variable {n c : ℕ} {A : Finset (Finset ℕ)} (M : APModels n c A)

lemma positive_line_actual_wide {d : ℕ} (hd : d∈M.positiveLines) :
    ∃ S : {S // S∈A}, M.step S=d ∧ 2≤(M.cell S).val.1 ∧ 2≤(M.cell S).val.2 := by
  by_contra hno
  push_neg at hno
  have hthin : ∀ p∈M.cells d,p.val.1≤1 ∨ p.val.2≤1 := by
    intro p hp
    obtain ⟨S,hs,he⟩ := M.mem_cells_iff.mp hp
    have hh := hno S hs
    rw [he] at hh
    omega
  have hh := primitive_thin_cells (M.cell_bounds d) hthin
  change (M.cells d).card≤(M.pool d).card at hh
  rw [M.cells_card d,←M.linePairs_card d] at hh
  exact (not_lt_of_ge hh) (Finset.mem_filter.mp hd).2

lemma fourGrid_bounds (hsub : ∀ S∈A,S⊆Icc 1 n) {d : ℕ}
    (hd : d∈M.positiveLines) : 0<d ∧ 2*d≤c-1 ∧ 2*d≤n-c := by
  have h := M.positive_line_extents hd
  exact ⟨h.1,M.ticket_distance_bound hsub hd,
    (Nat.le_div_iff_mul_le h.1).mp (h.2.2.trans (M.maxima_sharp hsub h.1).2)⟩

lemma fourGrid_subset_actual {d : ℕ} (hd : d∈M.positiveLines)
    (hsub : ∀ S∈A,S⊆Icc 1 n) :
    ∃ S∈A,fourGrid c d⊆S := by
  obtain ⟨T,ht,hL,hR⟩ := M.positive_line_actual_wide hd
  obtain ⟨hd0,hld,hrd⟩ := M.fourGrid_bounds hsub hd
  have hm : IsCenteredModel c d (M.cell T) T.val := by simpa only [ht] using M.model T
  have hpoint (z : ℤ) (hz : -((M.cell T).val.1:ℤ)≤z ∧ z≤((M.cell T).val.2:ℤ)) :=
    centered_point_mem hm (Finset.mem_Icc.mpr hz)
  refine ⟨T.val,T.property,?_⟩
  intro x hx
  simp only [fourGrid,Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · have hh := hpoint (-2) (by omega)
    have he : ((c:ℤ)+(d:ℤ)*(-2)).toNat=c-2*d := by omega
    simpa only [he] using hh.1
  · have hh := hpoint (-1) (by omega)
    have he : ((c:ℤ)+(d:ℤ)*(-1)).toNat=c-d := by omega
    simpa only [he] using hh.1
  · have hh := hpoint 1 (by omega)
    have he : ((c:ℤ)+(d:ℤ)*1).toNat=c+d := by omega
    simpa only [he] using hh.1
  · have hh := hpoint 2 (by omega)
    have he : ((c:ℤ)+(d:ℤ)*2).toNat=c+2*d := by omega
    simpa only [he] using hh.1

/-- A positive line requires two omitted grid points in each actual avoider. -/
lemma positive_line_two_omissions {F : Finset (Finset ℕ)} {B : Finset ℕ}
    (hF : Erdos272.IsArithInterSet n F) (hAF : A⊆F) (hc : ∀ S∈A,c∈S)
    (hsub : ∀ S∈A,S⊆Icc 1 n) (hcI : c∈Icc 1 n) (hB : B∈F) (hcB : c∉B)
    {d : ℕ} (hd : d∈M.positiveLines) :
    2≤(fourGrid c d\B).card := by
  classical
  obtain ⟨S,hS,hgrid⟩ := M.fourGrid_subset_actual hd hsub
  obtain ⟨hd0,hld,hrd⟩ := M.fourGrid_bounds hsub hd
  let L := c-2*d
  let l := c-d
  let r := c+d
  let R := c+2*d
  have horder : L<l ∧ l<c ∧ c<r ∧ r<R := by dsimp [L,l,r,R];omega
  have hLS : L∈S := hgrid (by simp [fourGrid,L])
  have hlS : l∈S := hgrid (by simp [fourGrid,l])
  have hrS : r∈S := hgrid (by simp [fourGrid,r])
  have hRS : R∈S := hgrid (by simp [fourGrid,R])
  let O := fourGrid c d\B
  have hO (x : ℕ) (hx : x∈fourGrid c d) (hnot : x∉B) : x∈O :=
    Finset.mem_sdiff.mpr ⟨hx,hnot⟩
  by_contra hlt
  change ¬2≤O.card at hlt
  have hone : O.card≤1 := by omega
  have htwo (x y : ℕ) (hx : x∈O) (hy : y∈O) : x=y := by
    by_contra hne
    have hs : ({x,y}:Finset ℕ)⊆O := Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy)
    have hcard := Finset.card_le_card hs
    rw [Finset.card_insert_of_notMem (by simpa using hne),Finset.card_singleton] at hcard
    omega
  have hleft : L∈B ∨ l∈B := by
    by_contra hh
    push_neg at hh
    exact horder.1.ne (htwo L l (hO L (by simp [fourGrid,L]) hh.1)
      (hO l (by simp [fourGrid,l]) hh.2))
  have hright : r∈B ∨ R∈B := by
    by_contra hh
    push_neg at hh
    exact horder.2.2.2.ne (htwo r R (hO r (by simp [fourGrid,r]) hh.1)
      (hO R (by simp [fourGrid,R]) hh.2))
  have hconsec : (L∈B ∧ l∈B) ∨ (r∈B ∧ R∈B) := by
    by_contra hh
    push_neg at hh
    obtain ⟨x,hxO,hxlow⟩ : ∃ x,x∈O ∧ (x=L ∨ x=l) := by
      by_cases hLB : L∈B
      · exact ⟨l,hO l (by simp [fourGrid,l]) (hh.1 hLB),Or.inr rfl⟩
      · exact ⟨L,hO L (by simp [fourGrid,L]) hLB,Or.inl rfl⟩
    obtain ⟨y,hyO,hyhigh⟩ : ∃ y,y∈O ∧ (y=r ∨ y=R) := by
      by_cases hrB : r∈B
      · exact ⟨R,hO R (by simp [fourGrid,R]) (hh.2 hrB),Or.inr rfl⟩
      · exact ⟨r,hO r (by simp [fourGrid,r]) hrB,Or.inl rfl⟩
    have he := htwo x y hxO hyO
    rcases hxlow with rfl|rfl <;> rcases hyhigh with rfl|rfl <;> omega
  have hne : S≠B := by intro he;exact hcB (he ▸ hc S hS)
  obtain ⟨k,hkp,hAP⟩ := hF.2 (hAF hS) hB hne
  let T := S∩B
  obtain ⟨x,hxT⟩ : ∃ x, (x∈T ∧ x<c ∧ c-x=d) ∨ (x∈T ∧ x<c ∧ c-x=2*d) := by
    rcases hleft with hL|hl
    · exact ⟨L,Or.inr ⟨Finset.mem_inter.mpr ⟨hLS,hL⟩,by omega,by dsimp[L];omega⟩⟩
    · exact ⟨l,Or.inl ⟨Finset.mem_inter.mpr ⟨hlS,hl⟩,by omega,by dsimp[l];omega⟩⟩
  -- A negative and a positive point are enough for the AP representation;
  -- the consecutive pair gives its step dividing d.
  obtain ⟨y,hyT,hygt⟩ : ∃ y,y∈T ∧ c<y := by
    rcases hright with hr|hR
    · exact ⟨r,Finset.mem_inter.mpr ⟨hrS,hr⟩,horder.2.2.1⟩
    · exact ⟨R,Finset.mem_inter.mpr ⟨hRS,hR⟩,by omega⟩
  have hxT' : x∈T := by rcases hxT with h|h <;> tauto
  have hxc : x<c := by rcases hxT with h|h <;> tauto
  have hcard : 2≤T.card := trace_anchor_card hxT' hyT (by omega)
  obtain ⟨a,e,hepos,hrep⟩ := nat_ap_eq_natAP hAP hcard
  change T=natAP a e T.card at hrep
  have hed : e∣d := by
    rcases hconsec with ⟨hLB,hlB⟩|⟨hrB,hRB⟩
    · have h1 : L∈T := Finset.mem_inter.mpr ⟨hLS,hLB⟩
      have h2 : l∈T := Finset.mem_inter.mpr ⟨hlS,hlB⟩
      have hh := natAP_dvd_anchorDistance (hrep ▸ h1) (hrep ▸ h2)
      have hdist : anchorDistance L l=d := by unfold anchorDistance;dsimp [L,l];omega
      simpa [hdist] using hh
    · have h1 : r∈T := Finset.mem_inter.mpr ⟨hrS,hrB⟩
      have h2 : R∈T := Finset.mem_inter.mpr ⟨hRS,hRB⟩
      have hh := natAP_dvd_anchorDistance (hrep ▸ h1) (hrep ▸ h2)
      have hdist : anchorDistance r R=d := by unfold anchorDistance;dsimp [r,R];omega
      simpa [hdist] using hh
  have hecx : e∣c-x := by
    rcases hxT with h|h
    · simpa [h.2.2] using hed
    · rw [h.2.2];exact dvd_mul_of_dvd_right hed 2
  have hcT : c∈T := hrep.symm ▸ natAP_between hepos
    (hrep ▸ hxT') (hrep ▸ hyT) hxc.le hygt.le hecx
  exact hcB (Finset.mem_inter.mp hcT).2


/-- Each omitted point can pay at most two line incidences. -/
lemma positive_defects_le_omissions {F : Finset (Finset ℕ)} {B : Finset ℕ}
    (hcI : c∈Icc 1 n) (hF : Erdos272.IsArithInterSet n F)
    (hAF : A⊆F) (hc : ∀ S∈A,c∈S)
    (hsub : ∀ S∈A,S⊆Icc 1 n) (hB : B∈F) (hcB : c∉B) :
    M.positiveLines.card≤n-1-B.card := by
  classical
  let O := ((Icc 1 n).erase c)\B
  let Z := M.positiveLines.sigma (fun d=>fourGrid c d\B)
  have hZlower : 2*M.positiveLines.card≤Z.card := by
    unfold Z
    rw [Finset.card_sigma]
    calc
      _ = ∑ _d∈M.positiveLines,2 := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum (fun d hd=>M.positive_line_two_omissions
        hF hAF hc hsub hcI hB hcB hd)
  have hdist (p : Σ _ : ℕ,ℕ) (hp : p∈Z) :
      p.2∈O ∧ (anchorDistance c p.2=p.1 ∨ anchorDistance c p.2=2*p.1) := by
    obtain ⟨hpd,hpx⟩ := Finset.mem_sigma.mp hp
    obtain ⟨hd0,hL,hR⟩ := M.fourGrid_bounds hsub hpd
    obtain ⟨hx,hxB⟩ := Finset.mem_sdiff.mp hpx
    have hcN := Finset.mem_Icc.mp hcI
    have hxnot : p.2≠c := by
      simp only [fourGrid,Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with h|h|h|h <;> omega
    have hxrange : p.2∈Icc 1 n := by
      apply Finset.mem_Icc.mpr
      simp only [fourGrid,Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with h|h|h|h <;> omega
    refine ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hxnot,hxrange⟩,hxB⟩,?_⟩
    unfold anchorDistance
    simp only [fourGrid,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with h|h|h|h <;> omega
  let f : (Σ _ : ℕ,ℕ)→ℕ×Bool :=
    fun p=>(p.2,if anchorDistance c p.2=p.1 then true else false)
  have hZupper : Z.card≤(O ×ˢ (Finset.univ:Finset Bool)).card := by
    apply Finset.card_le_card_of_injOn f
    · intro p hp
      exact Finset.mem_product.mpr ⟨(hdist p hp).1,Finset.mem_univ _⟩
    · intro p hp t ht he
      rcases p with ⟨d,x⟩
      rcases t with ⟨e,y⟩
      have hxy : x=y := congrArg Prod.fst he
      subst y
      have hd := (hdist ⟨d,x⟩ hp).2
      have he' := (hdist ⟨e,x⟩ ht).2
      have hb := congrArg Prod.snd he
      change anchorDistance c x=d ∨ anchorDistance c x=2*d at hd
      change anchorDistance c x=e ∨ anchorDistance c x=2*e at he'
      change (if anchorDistance c x=d then true else false)=
        (if anchorDistance c x=e then true else false) at hb
      have hde : d=e := by
        by_cases h1 : anchorDistance c x=d <;> by_cases h2 : anchorDistance c x=e
        · omega
        · rw [if_pos h1,if_neg h2] at hb
          contradiction
        · rw [if_neg h1,if_pos h2] at hb
          contradiction
        · omega
      exact congrArg (fun z:ℕ=>(⟨z,x⟩:Σ _ : ℕ,ℕ)) hde
  have hBsub : B⊆(Icc 1 n).erase c := by
    intro x hx
    exact Finset.mem_erase.mpr ⟨by intro he;exact hcB (he ▸ hx),
      Finset.mem_powerset.mp (hF.1 hB) hx⟩
  have hO : O.card+B.card=n-1 := by
    have hh := Finset.card_sdiff_add_card_eq_card hBsub
    simpa [O,Finset.card_erase_of_mem hcI] using hh
  rw [Finset.card_product] at hZupper
  norm_num at hZupper
  omega

end APModels

theorem second_bound_few_avoiders {n c : ℕ} {F : Finset (Finset ℕ)}
    (hcI : c∈Icc 1 n) (hF : Erdos272.IsArithInterSet n F)
    (hne : (secondAvoiders c F).Nonempty) (hfew : (secondAvoiders c F).card≤2) :
    F.card≤n.choose 2+1 := by
  classical
  let G := secondCentered c F
  let A := secondAvoiders c F
  let U := commonCore n A
  change A.card≤2 at hfew
  have hcap := second_small_cap hF hne
  obtain ⟨M,hbudget⟩ := second_centered_ledger hcI hF hcap
    (Finset.empty_subset (linkPairs n c)) (by simp)
  have hbad : secondBad c G (∅:Finset (Finset ℕ))=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro S hS
    obtain ⟨hSG,hlg,hC,hw⟩ := Finset.mem_filter.mp hS
    obtain ⟨W,hW⟩ := exists_witness_pair hC (Finset.mem_filter.mp hSG).2
    exact Finset.notMem_empty W (hw W hW)
  have hAPsub : secondAP G⊆F :=
    (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have hcAP : ∀ S∈secondAP G,c∈S := fun S hS=>
    (Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).2
  have hsubAP : ∀ S∈secondAP G,S⊆Icc 1 n :=
    fun S hS=>Finset.mem_powerset.mp (hF.1 (hAPsub hS))
  have hdef := M.positive_total_defect_le
  change (secondAP G).card≤M.totalPairs.card+M.positiveLines.card at hdef
  have hpart := second_partition c F
  have hcorele : ∀ B∈A,U.card≤B.card :=
    fun B hB=>Finset.card_le_card (commonCore_sub_member hB)
  have hpos : ∀ B∈A,M.positiveLines.card≤n-1-B.card := by
    intro B hB
    obtain ⟨hBF,hcB⟩ := Finset.mem_filter.mp hB
    exact M.positive_defects_le_omissions hcI hF hAPsub hcAP hsubAP hBF hcB
  have hBbound : ∀ B∈A,B.card≤n-1 := by
    intro B hB
    obtain ⟨hBF,hcB⟩ := Finset.mem_filter.mp hB
    have hh : B⊆(Icc 1 n).erase c := by
      intro x hx
      exact Finset.mem_erase.mpr ⟨by intro he;exact hcB (he ▸ hx),
        Finset.mem_powerset.mp (hF.1 hBF) hx⟩
    simpa [Finset.card_erase_of_mem hcI] using Finset.card_le_card hh
  have hex : ∃ B∈A,U.card+A.card≤B.card+1 := by
    by_cases hA1 : A.card≤1
    · obtain ⟨B,hB⟩ := hne
      exact ⟨B,hB,by have := hcorele B hB;omega⟩
    · have hA2 : 2≤A.card := by omega
      obtain ⟨B,hB⟩ := hne
      obtain ⟨T,hT,hneBT⟩ := another_member_of_two hA2 hB
      have hBsub : U⊆B := commonCore_sub_member hB
      have hTsub : U⊆T := commonCore_sub_member hT
      by_cases hBU : B=U
      · have hTU : U≠T := by intro he;exact hneBT (he.symm.trans hBU.symm)
        have hh := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hTsub,hTU⟩)
        exact ⟨T,hT,by omega⟩
      · have hh := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hBsub,Ne.symm hBU⟩)
        exact ⟨B,hB,by omega⟩
  obtain ⟨B,hB,hBC⟩ := hex
  have hb := hpos B hB
  have hbsize := hBbound B hB
  have hn : 1≤n := (Finset.mem_Icc.mp hcI).1.trans (Finset.mem_Icc.mp hcI).2
  have hbase := baseline_eq hn
  change G.card+A.card=F.card at hpart
  change G.card+(M.totalPairs∪(∅:Finset (Finset ℕ))).card≤
    U.card+(n-1).choose 2+(secondAP G).card+(secondBad c G ∅).card at hbudget
  simp only [Finset.union_empty,hbad,Finset.card_empty,add_zero] at hbudget
  omega

end Erdos272Eventual
