/- The sole-avoider branch needs exact one- and two-unit losses. -/
module
public import CoreRepair
public import NearMaxAdapters

@[expose] public section
namespace Erdos272Eventual
open Finset Erdos272Prior

lemma small_members_missing_cap {n c : ℕ} {G : Finset (Finset ℕ)} {E : Finset ℕ}
    (hG : Erdos272.IsArithInterSet n G) (hc : ∀ S∈G,c∈S)
    (hE : E⊆Icc 1 n) (hmissing : ∀ x∈E,({c,x}:Finset ℕ)∉G) :
    (G.filter (fun S=>S.card≤2)).card≤n-E.card := by
  classical
  let A := G.filter (fun S=>S.card≤2)
  let U := Icc 1 n\E
  have hcover : A⊆U.image (fun x=>({c,x}:Finset ℕ)) := by
    intro S hS
    obtain ⟨hSG,hcard⟩ := Finset.mem_filter.mp hS
    have hcS := hc S hSG
    have hSsub := Finset.mem_powerset.mp (hG.1 hSG)
    have hsmall : (S.erase c).card≤1 := by
      rw [Finset.card_erase_of_mem hcS];omega
    rcases (S.erase c).eq_empty_or_nonempty with he|hne
    · have hS' : S={c} := by rw [←Finset.insert_erase hcS,he];rfl
      have hce : c∉E := by
        intro h
        apply hmissing c h
        have heq : ({c,c}:Finset ℕ)=S := by rw [hS'];simp
        rwa [heq]
      refine Finset.mem_image.mpr ⟨c,Finset.mem_sdiff.mpr ⟨hSsub hcS,hce⟩,?_⟩
      simp [hS']
    · have hc1 : (S.erase c).card=1 := by have := Finset.card_pos.mpr hne;omega
      obtain ⟨x,hx⟩ := Finset.card_eq_one.mp hc1
      have hS' : S={c,x} := by rw [←Finset.insert_erase hcS,hx]
      have hxS : x∈S := by rw [hS'];simp
      have hxe : x∉E := by
        intro h
        exact hmissing x h (hS' ▸ hSG)
      exact Finset.mem_image.mpr ⟨x,Finset.mem_sdiff.mpr ⟨hSsub hxS,hxe⟩,hS'.symm⟩
  have hh := (Finset.card_le_card hcover).trans (Finset.card_image_le)
  rw [Finset.card_sdiff_of_subset hE] at hh
  simpa [A] using hh

/-- The exact centered accounting with an explicit small-set cap. -/
theorem centered_bound_with_cap {n c cap : ℕ} {G : Finset (Finset ℕ)}
    (hG : Erdos272.IsArithInterSet n G) (hcI : c∈Icc 1 n)
    (hc : ∀ S∈G,c∈S) (hcap : (G.filter (fun S=>S.card≤2)).card≤cap) :
    G.card≤cap+(n-1).choose 2+APModels.centerDefect n c := by
  classical
  let A := G.filter (fun S=>4≤S.card ∧ ¬IsCrooked S)
  let C := G.filter (fun S=>4≤S.card ∧ IsCrooked S)
  have hAG : A⊆G := Finset.filter_subset _ _
  have hCG : C⊆G := Finset.filter_subset _ _
  have hsub : ∀ S∈A,S⊆Icc 1 n := fun S hS=>Finset.mem_powerset.mp (hG.1 (hAG hS))
  have hAP : ∀ S∈A,¬IsCrooked S := fun S hS=>(Finset.mem_filter.mp hS).2.2
  have hlarge : ∀ S∈A,4≤S.card := fun S hS=>(Finset.mem_filter.mp hS).2.1
  let M := makeAPModels hsub (fun S hS=>of_not_not (hAP S hS)) hlarge
    (fun S hS=>hc S (hAG hS))
  have hforbid := M.totalPairs_forbid hG hAG (fun S hS=>hc S (hAG hS)) hlarge
  have hCL : C⊆G.filter (fun S=>4≤S.card) := by
    intro S hS
    exact Finset.mem_filter.mpr ⟨hCG hS,(Finset.mem_filter.mp hS).2.1⟩
  have hw : ∀ S∈C,∃ Q,IsWitnessPair S c Q ∧ Q∉M.totalPairs := by
    intro S hS
    have hcrooked := (Finset.mem_filter.mp hS).2.2
    obtain ⟨Q,hQ⟩ := exists_witness_pair hcrooked (hc S (hCG hS))
    exact ⟨Q,hQ,M.witness_outside_AP_pool hG hAG (fun T hT=>hc T (hAG hT))
      hAP (hCG hS) (hc S (hCG hS)) hcrooked hQ⟩
  have hbudget := centered_forbidden_budget_cap hG hcI hc hcap hCL
    (M.totalPairs_sub hsub) hforbid hw
  have hrest : (G.filter (fun S=>4≤S.card))\C=A := by
    ext S
    simp only [A,C,Finset.mem_sdiff,Finset.mem_filter]
    tauto
  rw [hrest] at hbudget
  have hdef := M.total_defect_bound hsub
  omega

/-- Every one-sided large AP cell pays an individual primitive axis token;
    the positive and negative lists are disjoint even when both occur. -/
lemma one_sided_cell_payment {C : Finset ProgressionCell} {L R : ℕ}
    (hb : ∀ p∈C,p.val.1≤L ∧ p.val.2≤R)
    (hside : ∀ p∈C,p.val.1=0 ∨ p.val.2=0) :
    C.card≤(primitivePool C L R).card := by
  classical
  let f (p : ProgressionCell) : ℤ×ℤ :=
    if p.val.1=0 then ((p.val.2:ℤ)-1,(p.val.2:ℤ))
    else (-(p.val.1:ℤ),1-(p.val.1:ℤ))
  apply Finset.card_le_card_of_injOn f
  · intro p hp
    apply (primitivePool_mem_iff hb).mpr
    refine ⟨p,hp,?_⟩
    rcases hside p hp with hl|hr
    · have hR : 3≤p.val.2 := by have := p.property;omega
      have haxis : (p.val.2-1,p.val.2)∈axisPairs p.val.2 := by
        apply mem_axisPairs.mpr
        refine ⟨by omega,by omega,hR,le_rfl,?_⟩
        have hh : Nat.Coprime (p.val.2-1) ((p.val.2-1)+1) := Nat.coprime_self_add_right.mpr (by simp)
        simpa only [Nat.sub_add_cancel (by omega : 1≤p.val.2)] using hh
      have hh := primitiveBadPair_positive (p:=p) haxis
      simpa [f,hl,Nat.cast_sub (by omega : 1≤p.val.2)] using hh
    · have hL : 3≤p.val.1 := by have := p.property;omega
      have haxis : (p.val.1-1,p.val.1)∈axisPairs p.val.1 := by
        apply mem_axisPairs.mpr
        refine ⟨by omega,by omega,hL,le_rfl,?_⟩
        have hh : Nat.Coprime (p.val.1-1) ((p.val.1-1)+1) := Nat.coprime_self_add_right.mpr (by simp)
        simpa only [Nat.sub_add_cancel (by omega : 1≤p.val.1)] using hh
      have hh := primitiveBadPair_negative (p:=p) haxis
      have hleft : p.val.1≠0 := by omega
      simpa [f,hleft,Nat.cast_sub (by omega : 1≤p.val.1)] using hh
  · intro p hp q hq heq
    apply Subtype.ext
    rcases hside p hp with hl|hr <;> rcases hside q hq with hl'|hr'
    · have he := congrArg Prod.snd heq
      simp [f,hl,hl'] at he
      exact Prod.ext (hl.trans hl'.symm) (by omega)
    · have hqL : 3≤q.val.1 := by have := q.property;omega
      have he := congrArg Prod.snd heq
      simp [f,hl,show q.val.1≠0 by omega] at he
      omega
    · have hpL : 3≤p.val.1 := by have := p.property;omega
      have he := congrArg Prod.snd heq
      simp [f,hl',show p.val.1≠0 by omega] at he
      omega
    · have hpL : 3≤p.val.1 := by have := p.property;omega
      have hqL : 3≤q.val.1 := by have := q.property;omega
      have he := congrArg Prod.fst heq
      simp [f,show p.val.1≠0 by omega,show q.val.1≠0 by omega] at he
      exact Prod.ext (by omega) (hr.trans hr'.symm)

lemma APModels.total_one_sided_payment {n c : ℕ} {A : Finset (Finset ℕ)}
    (M : APModels n c A)
    (hside : ∀ S : {S // S∈A},(M.cell S).val.1=0 ∨ (M.cell S).val.2=0) :
    A.card≤M.totalPairs.card := by
  have hh : ∑ d∈Icc 1 n,(M.lineMembers d).card≤
      ∑ d∈Icc 1 n,(M.linePairs d).card := by
    apply Finset.sum_le_sum
    intro d hd
    rw [←M.cells_card d,M.linePairs_card d]
    apply one_sided_cell_payment (M.cell_bounds d)
    intro p hp
    obtain ⟨S,_,heq⟩ := M.mem_cells_iff.mp hp
    simpa only [heq] using hside S
  rwa [M.lineMembers_sum_card,←M.totalPairs_card] at hh

/-- All intermediate lattice points between consecutive relative indices
    are absent; after deleting index zero, −1 and +1 also are consecutive. -/
lemma erased_center_consecutive {S : Finset ℕ} {c d : ℕ} {p : ProgressionCell}
    (hd : 0<d) (hm : IsCenteredModel c d p S)
    {z w : ℤ}
    (hz : z∈Icc (-(p.val.1:ℤ)) (p.val.2:ℤ))
    (hw : w∈Icc (-(p.val.1:ℤ)) (p.val.2:ℤ))
    (hz0 : z≠0) (hw0 : w≠0) (hlt : z<w)
    (hgap : w=z+1 ∨ z= -1 ∧ w=1) :
    ConsecutiveIn (S.erase c)
      (((c:ℤ)+(d:ℤ)*z).toNat) (((c:ℤ)+(d:ℤ)*w).toNat) := by
  obtain ⟨hzS,hzcast⟩ := centered_point_mem hm hz
  obtain ⟨hwS,hwcast⟩ := centered_point_mem hm hw
  have hdR : (0:ℤ)<d := by exact_mod_cast hd
  have hzN : ((c:ℤ)+(d:ℤ)*z).toNat≠c := by
    intro h
    rw [h] at hzcast
    have hh : (d:ℤ)*z=0 := by linarith
    exact hz0 ((mul_eq_zero.mp hh).resolve_left hdR.ne')
  have hwN : ((c:ℤ)+(d:ℤ)*w).toNat≠c := by
    intro h
    rw [h] at hwcast
    have hh : (d:ℤ)*w=0 := by linarith
    exact hw0 ((mul_eq_zero.mp hh).resolve_left hdR.ne')
  have hltN : ((c:ℤ)+(d:ℤ)*z).toNat<((c:ℤ)+(d:ℤ)*w).toNat := by
    exact_mod_cast (show (((c:ℤ)+(d:ℤ)*z).toNat:ℤ)<(((c:ℤ)+(d:ℤ)*w).toNat:ℤ) by
      rw [hzcast,hwcast]
      linarith only [mul_lt_mul_of_pos_left hlt hdR])
  refine ⟨Finset.mem_erase.mpr ⟨hzN,hzS⟩,Finset.mem_erase.mpr ⟨hwN,hwS⟩,hltN,?_⟩
  intro x hx hbetween
  obtain ⟨hxc,hxS⟩ := Finset.mem_erase.mp hx
  have hxi : (x:ℤ)∈S.image (fun y : ℕ=>(y:ℤ)) := Finset.mem_image.mpr ⟨x,hxS,rfl⟩
  rw [hm] at hxi
  obtain ⟨t,ht,htx⟩ := Finset.mem_image.mp hxi
  have hlow : ((c:ℤ)+(d:ℤ)*z)<x := by rw [←hzcast];exact_mod_cast hbetween.1
  have hhigh : (x:ℤ)<(c:ℤ)+(d:ℤ)*w := by rw [←hwcast];exact_mod_cast hbetween.2
  have hzt : z<t := by
    by_contra hn
    have hh := mul_le_mul_of_nonneg_left (show t≤z by omega) hdR.le
    linarith
  have htw : t<w := by
    by_contra hn
    have hh := mul_le_mul_of_nonneg_left (show w≤t by omega) hdR.le
    linarith
  have ht0 : t≠0 := by
    intro he
    simp [he] at htx
    exact hxc (by exact_mod_cast htx.symm)
  rcases hgap with he|⟨he,he'⟩ <;> omega

/-- Removing an interior point of a progression with at least four terms
    cannot leave a progression. -/
theorem erased_center_not_AP {S : Finset ℕ} {c d : ℕ} {p : ProgressionCell}
    (hd : 0<d) (hm : IsCenteredModel c d p S)
    (hl : 0<p.val.1) (hr : 0<p.val.2) :
    IsCrooked (S.erase c) := by
  intro hAP
  obtain ⟨l,hlAP⟩ := hAP
  have hPm : (-1:ℤ)∈Icc (-(p.val.1:ℤ)) (p.val.2:ℤ) := Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  have hPp : (1:ℤ)∈Icc (-(p.val.1:ℤ)) (p.val.2:ℤ) := Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  have hgap := erased_center_consecutive hd hm hPm hPp (by decide) (by decide) (by decide)
    (Or.inr ⟨rfl,rfl⟩)
  obtain ⟨a,e,he,hrep⟩ := nat_ap_eq_natAP hlAP hgap.card_ge_two
  have heq := natAP_step_of_consecutive he (hrep ▸ hgap)
  have hmC := (centered_point_mem hm hPm).2
  have hpC := (centered_point_mem hm hPp).2
  simp only [Int.mul_neg,Int.mul_one] at hmC hpC
  have he2 : e=2*d := by omega
  by_cases hr2 : 2≤p.val.2
  · have hP2 : (2:ℤ)∈Icc (-(p.val.1:ℤ)) (p.val.2:ℤ) :=
      Finset.mem_Icc.mpr ⟨by omega,by omega⟩
    have hnear := erased_center_consecutive hd hm hPp hP2 (by decide) (by decide)
      (by decide) (Or.inl (by decide))
    have heq' := natAP_step_of_consecutive he (hrep ▸ hnear)
    have h2C := (centered_point_mem hm hP2).2
    have he1 : e=d := by omega
    omega
  · have hl2 : 2≤p.val.1 := by have := p.property;omega
    have hP2 : (-2:ℤ)∈Icc (-(p.val.1:ℤ)) (p.val.2:ℤ) :=
      Finset.mem_Icc.mpr ⟨by omega,by omega⟩
    have hnear := erased_center_consecutive hd hm hP2 hPm (by decide) (by decide)
      (by decide) (Or.inl (by decide))
    have heq' := natAP_step_of_consecutive he (hrep ▸ hnear)
    have h2C := (centered_point_mem hm hP2).2
    have he1 : e=d := by omega
    omega

/-- A centered family with an avoiding complement cannot have any two-sided
    large AP member. Its total AP payment therefore has zero defect. -/
theorem complement_avoider_centered_bound {n c cap : ℕ} {F G : Finset (Finset ℕ)}
    (hF : Erdos272.IsArithInterSet n F) (hcI : c∈Icc 1 n)
    (hGF : G⊆F) (hc : ∀ S∈G,c∈S)
    (hB : (Icc 1 n).erase c∈F)
    (hcap : (G.filter (fun S=>S.card≤2)).card≤cap) :
    G.card≤cap+(n-1).choose 2 := by
  classical
  let A := G.filter (fun S=>4≤S.card ∧ ¬IsCrooked S)
  let C := G.filter (fun S=>4≤S.card ∧ IsCrooked S)
  have hG := admissible_subfamily hF hGF
  have hAG : A⊆G := Finset.filter_subset _ _
  have hCG : C⊆G := Finset.filter_subset _ _
  have hsub : ∀ S∈A,S⊆Icc 1 n := fun S hS=>Finset.mem_powerset.mp (hG.1 (hAG hS))
  have hAP : ∀ S∈A,¬IsCrooked S := fun S hS=>(Finset.mem_filter.mp hS).2.2
  have hlarge : ∀ S∈A,4≤S.card := fun S hS=>(Finset.mem_filter.mp hS).2.1
  let M := makeAPModels hsub (fun S hS=>of_not_not (hAP S hS)) hlarge
    (fun S hS=>hc S (hAG hS))
  have hside : ∀ S : {S // S∈A},(M.cell S).val.1=0 ∨ (M.cell S).val.2=0 := by
    intro S
    by_contra hno
    have hl : 0<(M.cell S).val.1 := by omega
    have hr : 0<(M.cell S).val.2 := by omega
    have hnot := erased_center_not_AP (M.step_pos S) (M.model S) hl hr
    have hne : S.val≠(Icc 1 n).erase c := by
      intro heq
      have hcS := hc S.val (hAG S.property)
      rw [heq] at hcS
      simpa using hcS
    obtain ⟨l,hl,hAP'⟩ := hF.2 (hGF (hAG S.property)) hB hne
    have heq : S.val∩(Icc 1 n).erase c=S.val.erase c := by
      ext x
      simp only [Finset.mem_inter,Finset.mem_erase]
      exact ⟨fun h=>⟨h.2.1,h.1⟩,fun h=>⟨h.2,h.1,hsub S.val S.property h.2⟩⟩
    rw [heq] at hAP'
    exact hnot ⟨l,hAP'⟩
  have hforbid := M.totalPairs_forbid hG hAG (fun S hS=>hc S (hAG hS)) hlarge
  have hCL : C⊆G.filter (fun S=>4≤S.card) := by
    intro S hS
    exact Finset.mem_filter.mpr ⟨hCG hS,(Finset.mem_filter.mp hS).2.1⟩
  have hw : ∀ S∈C,∃ Q,IsWitnessPair S c Q ∧ Q∉M.totalPairs := by
    intro S hS
    have hcrooked := (Finset.mem_filter.mp hS).2.2
    obtain ⟨Q,hQ⟩ := exists_witness_pair hcrooked (hc S (hCG hS))
    exact ⟨Q,hQ,M.witness_outside_AP_pool hG hAG (fun T hT=>hc T (hAG hT))
      hAP (hCG hS) (hc S (hCG hS)) hcrooked hQ⟩
  have hbudget := centered_forbidden_budget_cap hG hcI hc hcap hCL
    (M.totalPairs_sub hsub) hforbid hw
  have hrest : (G.filter (fun S=>4≤S.card))\C=A := by
    ext S
    simp only [A,C,Finset.mem_sdiff,Finset.mem_filter]
    tauto
  rw [hrest] at hbudget
  have hpay := M.total_one_sided_payment hside
  omega

lemma baseline_eq {n : ℕ} (hn : 1≤n) : n+(n-1).choose 2=n.choose 2+1 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
  simp only [Nat.add_one_sub_one]
  rw [Nat.choose_succ_succ]
  simp
  omega

lemma centerDefect_le {n c : ℕ} (hc : c∈Icc 1 n) :
    APModels.centerDefect n c≤(n-1)/4 := by
  unfold APModels.centerDefect
  have hh := Nat.div_mul_le_self (min (c-1) (n-c)) 2
  have hh1 : min (c-1) (n-c)≤c-1 := min_le_left _ _
  have hh2 : min (c-1) (n-c)≤n-c := min_le_right _ _
  have hc' := Finset.mem_Icc.mp hc
  omega

theorem lone_avoider_below_target {n c : ℕ} {F : Finset (Finset ℕ)}
    (hn : 5≤n) (hF : Erdos272.IsArithInterSet n F) (hcI : c∈Icc 1 n)
    (hA : (F.filter (fun S=>c∉S)).card=1) : F.card<targetSize n := by
  classical
  let G := F.filter (fun S=>c∈S)
  let A := F.filter (fun S=>c∉S)
  have hGF : G⊆F := Finset.filter_subset _ _
  have hG := admissible_subfamily hF hGF
  have hc : ∀ S∈G,c∈S := fun S hS=>(Finset.mem_filter.mp hS).2
  obtain ⟨B,hB⟩ := Finset.card_eq_one.mp hA
  have hBA : B∈A := by
    change B∈F.filter (fun S=>c∉S)
    rw [hB]
    simp
  obtain ⟨hBF,hcB⟩ := Finset.mem_filter.mp hBA
  have hsing : ({c}:Finset ℕ)∉F := by
    intro hs
    have hne : ({c}:Finset ℕ)≠B := by
      intro heq;exact hcB (heq ▸ by simp)
    obtain ⟨x,hx⟩ := arithInter_nonempty hF hs hBF hne
    have hxc : x=c := by simpa using (Finset.mem_inter.mp hx).1
    exact hcB (hxc ▸ (Finset.mem_inter.mp hx).2)
  have hpart : F.card=G.card+1 := by
    have hh := Finset.card_filter_add_card_filter_not (s:=F) (fun S=>c∈S)
    change G.card+(F.filter (fun S=>c∉S)).card=F.card at hh
    rw [hA] at hh
    exact hh.symm
  have hbase := baseline_eq (by omega : 1≤n)
  have hdef := centerDefect_le hcI
  by_cases hmissing : ∃ x∈(Icc 1 n).erase c,({c,x}:Finset ℕ)∉F
  · obtain ⟨x,hx,hm⟩ := hmissing
    have hx' := Finset.mem_erase.mp hx
    let E : Finset ℕ := {c,x}
    have hE : E⊆Icc 1 n := Finset.insert_subset hcI (Finset.singleton_subset_iff.mpr hx'.2)
    have hmE : ∀ y∈E,({c,y}:Finset ℕ)∉G := by
      intro y hy hyG
      simp only [E,Finset.mem_insert,Finset.mem_singleton] at hy
      rcases hy with rfl|rfl
      · exact hsing (by simpa using hGF hyG)
      · exact hm (hGF hyG)
    have hcap := small_members_missing_cap hG hc hE hmE
    have hcap' : (G.filter (fun S=>S.card≤2)).card≤n-2 := by
      have hEc : E.card=2 := by simp [E,hx'.1.symm]
      rwa [hEc] at hcap
    have hh := centered_bound_with_cap hG hcI hc hcap'
    unfold targetSize
    omega
  · have hBeq : B=(Icc 1 n).erase c := by
      apply Finset.Subset.antisymm
      · intro x hx
        exact Finset.mem_erase.mpr ⟨by intro heq;exact hcB (heq ▸ hx),
          Finset.mem_powerset.mp (hF.1 hBF) hx⟩
      · intro x hx
        have hcx : ({c,x}:Finset ℕ)∈F := by
          by_contra h;exact hmissing ⟨x,hx,h⟩
        have hne : ({c,x}:Finset ℕ)≠B := by
          intro heq;exact hcB (heq ▸ by simp)
        obtain ⟨y,hy⟩ := arithInter_nonempty hF hcx hBF hne
        have hyc : y=c ∨ y=x := by simpa using (Finset.mem_inter.mp hy).1
        rcases hyc with rfl|rfl
        · exact False.elim (hcB (Finset.mem_inter.mp hy).2)
        · exact (Finset.mem_inter.mp hy).2
    have hcomp : (Icc 1 n).erase c∈F := hBeq ▸ hBF
    have hm : ∀ x∈({c}:Finset ℕ),({c,x}:Finset ℕ)∉G := by
      intro x hx hxG
      have he : x=c := Finset.mem_singleton.mp hx
      subst x
      exact hsing (by simpa using hGF hxG)
    have hcap := small_members_missing_cap hG hc (E:={c})
      (Finset.singleton_subset_iff.mpr hcI) hm
    have hcap' : (G.filter (fun S=>S.card≤2)).card≤n-1 := by simpa using hcap
    have hh := complement_avoider_centered_bound hF hcI hGF hc hcomp hcap'
    unfold targetSize
    omega

end Erdos272Eventual
