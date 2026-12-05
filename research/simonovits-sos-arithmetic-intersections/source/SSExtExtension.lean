module
public import SSExtBase

@[expose] public section

namespace SimonovitsSos
open Finset Erdos272Prior
open scoped Classical

lemma hasStep_adjacent_exists {P : Finset ℕ} {d : ℕ} (h : HasStep P d) :
    ∃ y,y∈P ∧ y+d∈P := by
  obtain ⟨hd,hcard,r,b,hr,he⟩:=h
  refine ⟨r+d*b,?_,?_⟩
  · rw [he]
    exact native_start_mem (by omega)
  · rw [he]
    refine mem_nativeAP.mpr ⟨b+1,by omega,by omega,?_⟩
    rw [Nat.mul_succ,Nat.add_assoc]

lemma hasStep_dvd_diff {P : Finset ℕ} {d x y : ℕ} (h : HasStep P d)
    (hx : x∈P) (hy : y∈P) (hxy : x≤y) : d∣y-x := by
  obtain ⟨hd,_,r,b,hr,he⟩:=h
  rw [he] at hx hy
  exact native_dvd_diff hx hy hxy

lemma hasStep_gap {P : Finset ℕ} {d y z : ℕ} (h : HasStep P d)
    (hy : y∈P) (hz : z∈P) (hlo : y<z) (hhi : z<y+d) : False := by
  have hd := Nat.le_of_dvd (show 0<z-y by omega) (hasStep_dvd_diff h hy hz hlo.le)
  omega

lemma hasStep_between {P : Finset ℕ} {d x y z : ℕ} (h : HasStep P d)
    (hx : x∈P) (hz : z∈P) (hxy : x≤y) (hyz : y≤z) (hdiv : d∣y-x) :
    y∈P := by
  obtain ⟨hd,_,r,b,hr,he⟩:=h
  rw [he] at hx hz ⊢
  exact native_between hd hx hz hxy hyz hdiv

lemma hasStep_union {P Q : Finset ℕ} {d : ℕ} (hP : HasStep P d)
    (hQ : HasStep Q d) (hne : (P∩Q).Nonempty) :
    HasStep (P∪Q) d := by
  obtain ⟨hd,hpc,r,b,hr,hp⟩:=hP
  obtain ⟨_,hqc,t,c,ht,hq⟩:=hQ
  obtain ⟨x,hx⟩:=hne
  have hxb := (mem_inter.mp hx).1
  have hxc := (mem_inter.mp hx).2
  rw [hp] at hxb
  rw [hq] at hxc
  have hi := native_index hd hr hxb
  have hj := native_index hd ht hxc
  have hrt : r=t := hi.1.symm.trans hj.1
  subst t
  let u:=min b c
  let l:=max (b+P.card) (c+Q.card)-u
  have hu : P∪Q=nativeAP d r u l := by
    ext z
    rw [mem_union,hp,hq,native_mem_index hd hr,native_mem_index hd hr,native_mem_index hd hr]
    change (_ ∨ _) ↔ z%d=r ∧ min b c≤z/d ∧ z/d<min b c+(max (b+P.card) (c+Q.card)-min b c)
    omega
  have hcard : (P∪Q).card=l := by rw [hu,native_card hd]
  have hbig := hpc.trans (card_le_card (subset_union_left : P⊆P∪Q))
  exact ⟨hd,hbig,r,u,hr,by rw [hcard];exact hu⟩

/-- Maximum extension on the *same* step, not necessarily a globally longest
progression. The all-extremizer argument is valid for this exact property. -/
structure NativeExtension (S P0 : Finset ℕ) where
  P : Finset ℕ
  d : ℕ
  step0 : HasStep P0 d
  stepP : HasStep P d
  contains0 : P0⊆P
  subS : P⊆S
  maximal : ∀ Q : Finset ℕ, P0⊆Q → Q⊆S → HasStep Q d → Q.card≤P.card

theorem nativeExtension_exists {S P0 : Finset ℕ} {d : ℕ}
    (h0 : HasStep P0 d) (hsub : P0⊆S) : Nonempty (NativeExtension S P0) := by
  classical
  let B:=S.powerset.filter (fun Q=>P0⊆Q ∧ HasStep Q d)
  have hB : B.Nonempty := ⟨P0,mem_filter.mpr ⟨mem_powerset.mpr hsub,Subset.rfl,h0⟩⟩
  obtain ⟨P,hP,hmax⟩:=B.exists_max_image Finset.card hB
  exact ⟨⟨P,d,h0,(mem_filter.mp hP).2.2,(mem_filter.mp hP).2.1,
    mem_powerset.mp (mem_filter.mp hP).1,
    fun Q h0Q hQS hQ=>hmax Q (mem_filter.mpr ⟨mem_powerset.mpr hQS,h0Q,hQ⟩)⟩⟩

namespace NativeExtension

variable {S P0 : Finset ℕ} (E : NativeExtension S P0)

lemma contains_sameStep {Q : Finset ℕ} (hQ : HasStep Q E.d)
    (hsub : Q⊆S) (hne : (E.P∩Q).Nonempty) : Q⊆E.P := by
  have hu := hasStep_union E.stepP hQ hne
  have hsize := E.maximal (E.P∪Q) (E.contains0.trans subset_union_left)
    (union_subset E.subS hsub) hu
  have he : E.P=E.P∪Q := eq_of_subset_of_card_le subset_union_left hsize
  exact subset_union_right.trans (by rw [←he])

lemma contains_ap_from_gap {Q : Finset ℕ} {y : ℕ} (hQ : IsProg Q) (hsub : Q⊆S)
    (hy : y∈E.P) (hyQ : y∈Q) (hy'Q : y+E.d∈Q)
    (hgap : ∀ z∈S,y<z → z<y+E.d → False) : Q⊆E.P := by
  have hd := E.stepP.1
  have hcard : 2≤Q.card := by
    have hh := Finset.one_lt_card.mpr ⟨y,hyQ,y+E.d,hy'Q,by omega⟩
    omega
  obtain ⟨e,he⟩:=hasStep_of_prog hQ hcard
  have hediv := hasStep_dvd_diff he hyQ hy'Q (by omega)
  simp only [Nat.add_sub_cancel_left] at hediv
  have hele := Nat.le_of_dvd hd hediv
  have heeq : e=E.d := by
    by_contra hn
    have hlt : e<E.d := by omega
    have hmem : y+e∈Q := hasStep_between he hyQ hy'Q (by omega) (by omega)
      (by simp)
    exact hgap (y+e) (hsub hmem) (by have := he.1; omega) (by omega)
  subst e
  exact E.contains_sameStep he hsub ⟨y,mem_inter.mpr ⟨hy,hyQ⟩⟩

end NativeExtension

abbrev RowExtensions (F : Finset (Finset ℕ)) (U : Finset ℕ) :=
  ∀ S : Finset ℕ, S∈croatPart F → NativeExtension S (S∩U)

theorem rowExtensions_exists {k n : ℕ} {F : Finset (Finset ℕ)} {U : Finset ℕ}
    (hF : AdmissibleK k n F) (hk : 2≤k) (hU : U∈F) (hUp : IsProg U) :
    Nonempty (RowExtensions F U) := by
  classical
  have hex : ∀ S∈croatPart F, Nonempty (NativeExtension S (S∩U)) := by
    intro S hS
    have hSf := (mem_filter.mp hS).1
    have hnot := (mem_filter.mp hS).2
    have hne : S≠U := fun he => hnot (by rw [he]; exact hUp)
    obtain ⟨l,_,hl⟩:=hF.1.2 hSf hU hne
    obtain ⟨d,hd⟩:=hasStep_of_prog ⟨l,hl⟩ (hk.trans (hF.2 S hSf U hU hne))
    exact nativeExtension_exists hd inter_subset_left
  exact ⟨fun S hS=>Classical.choice (hex S hS)⟩

lemma anomaly_nonempty {F : Finset (Finset ℕ)} {U S : Finset ℕ}
    {hS : S∈croatPart F} (E : NativeExtension S (S∩U)) :
    (S\E.P).Nonempty := by
  by_contra hn
  have he : S=E.P := le_antisymm
    (sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp hn)) E.subS
  exact (mem_filter.mp hS).2 (by rw [he]; exact hasStep_prog E.stepP)

/-- Any larger interval containing U and an anomaly cannot be an actual
member of the ambient family. -/
theorem anomaly_forbids_interval {k n : ℕ} {F : Finset (Finset ℕ)}
    {U S : Finset ℕ} (hF : AdmissibleK k n F) (hk : 2≤k)
    (hS : S∈croatPart F) (E : NativeExtension S (S∩U))
    {x a b : ℕ} (hx : x∈S\E.P) (hU : U⊆Icc a b)
    (hUinterval : ∃ u v,U=Icc u v)
    (hxi : x∈Icc a b) (hab : a<b) : Icc a b∉F := by
  intro hI
  have hne : S≠Icc a b := fun he => (mem_filter.mp hS).2 (by rw [he]; exact hasStep_prog (interval_hasStep hab))
  obtain ⟨l,_,hl⟩:=hF.1.2 (mem_filter.mp hS).1 hI hne
  obtain ⟨y,hy,hy'⟩:=hasStep_adjacent_exists E.step0
  have hyS := (mem_inter.mp hy).1
  have hyU := (mem_inter.mp hy).2
  have hy'S := (mem_inter.mp hy').1
  have hy'U := (mem_inter.mp hy').2
  have hgap : ∀ z∈S,y<z→z<y+E.d→False := by
    intro z hz hlo hhi
    obtain ⟨u,v,he⟩:=hUinterval
    have hyUi : y∈Icc u v := Eq.mp (congrArg (fun A : Finset ℕ=>y∈A) he) hyU
    have hy'Ui : y+E.d∈Icc u v := Eq.mp (congrArg (fun A : Finset ℕ=>y+E.d∈A) he) hy'U
    have hzUi : z∈Icc u v := mem_Icc.mpr ⟨(mem_Icc.mp hyUi).1.trans hlo.le,
      hhi.le.trans (mem_Icc.mp hy'Ui).2⟩
    have hzU : z∈U := Eq.mpr (congrArg (fun A : Finset ℕ=>z∈A) he) hzUi
    exact hasStep_gap E.step0 hy (mem_inter.mpr ⟨hz,hzU⟩) hlo hhi
  have hsub := E.contains_ap_from_gap (Q:=S∩Icc a b) ⟨l,hl⟩ inter_subset_left
    (E.contains0 hy) (mem_inter.mpr ⟨hyS,hU hyU⟩) (mem_inter.mpr ⟨hy'S,hU hy'U⟩) hgap
  exact (mem_sdiff.mp hx).2 (hsub (mem_inter.mpr ⟨(mem_sdiff.mp hx).1,hxi⟩))

end SimonovitsSos
