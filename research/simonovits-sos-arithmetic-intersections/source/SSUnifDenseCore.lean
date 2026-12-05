module
public import SSExtBase

@[expose] public section

namespace SimonovitsSos
open Finset Erdos272Prior
open scoped Classical

/-- A progression through at least k sites must have unit step if twice k
exceeds n+1. -/
theorem dense_long_interval {n k : ℕ} {A : Finset ℕ}
    (hk : 2 ≤ k) (hdense : n+1 < 2*k)
    (hground : A ⊆ Icc 1 n) (hP : IsProg A) (hcard : k ≤ A.card) :
    ∃ a b : ℕ, 1≤a ∧ a≤b ∧ b≤n ∧ k≤b-a+1 ∧ A=Icc a b := by
  obtain ⟨d,r,j,hd,hr,hA⟩ := prog_native_rep hP (hk.trans hcard)
  have hstart : r+d*j∈A := by
    rw [hA]
    exact native_start_mem (k:=A.card) (by omega)
  have hend : r+d*(j+(A.card-1))∈A := by
    have hm : r+d*(j+(A.card-1))∈nativeAP d r j A.card :=
      mem_nativeAP.mpr ⟨j+(A.card-1),by omega,by omega,rfl⟩
    exact Eq.mpr (congrArg (fun V : Finset ℕ=>r+d*(j+(A.card-1))∈V) hA) hm
  have hfirst := (mem_Icc.mp (hground hstart)).1
  have hlast := (mem_Icc.mp (hground hend)).2
  have hd1 : d=1 := by
    by_contra hne
    have h2 : 2≤d := by omega
    have hx : 2*(k-1)≤d*(A.card-1) :=
      Nat.mul_le_mul h2 (by omega)
    rw [Nat.mul_add] at hlast
    omega
  subst d
  obtain ⟨a,b,hab,he⟩:=hasStep_one_interval (show HasStep A 1 from
    ⟨by decide,hk.trans hcard,r,j,hr,hA⟩)
  have ha : a ∈ A := by rw [he]; exact mem_Icc.mpr ⟨le_rfl,hab.le⟩
  have hb : b ∈ A := by rw [he]; exact mem_Icc.mpr ⟨hab.le,le_rfl⟩
  have hs : A.card=b-a+1 := by rw [he,Nat.card_Icc]; omega
  exact ⟨a,b,(mem_Icc.mp (hground ha)).1,hab.le,(mem_Icc.mp (hground hb)).2,
    hs ▸ hcard,he⟩

theorem dense_pair_interval {k n : ℕ} {F : Finset (Finset ℕ)}
    (hF : AdmissibleK k n F) (hk : 2≤k) (hdense : n+1<2*k)
    {S T : Finset ℕ} (hS : S∈F) (hT : T∈F) (hne : S≠T) :
    ∃ a b : ℕ, 1≤a ∧ a≤b ∧ b≤n ∧ k≤b-a+1 ∧ S∩T=Icc a b := by
  have hP : IsProg (S∩T) := by
    obtain ⟨l,_,hl⟩:=hF.1.2 hS hT hne
    exact ⟨l,hl⟩
  exact dense_long_interval hk hdense (inter_subset_left.trans (ext_row_ground hF hS))
    hP (hF.2 S hS T hT hne)

theorem dense_interval_mid {a b k n : ℕ} (ha : 1≤a) (hab : a≤b) (hb : b≤n)
    (hcard : k≤b-a+1) (hdense : n+1<2*k) :
    n/2+1∈Icc a b :=
  mem_Icc.mpr ⟨by omega,by omega⟩

/-- The sites connected to the central site by an ordinary unit interval
entirely in S. This is the actual interval component, not its convex hull. -/
def denseRun (S : Finset ℕ) (c : ℕ) : Finset ℕ :=
  S.filter fun x => Icc (min x c) (max x c) ⊆ S

theorem denseRun_subset (S : Finset ℕ) (c : ℕ) : denseRun S c ⊆ S :=
  filter_subset _ _

theorem denseRun_center {S : Finset ℕ} {c : ℕ} (hc : c∈S) : c∈denseRun S c := by
  refine mem_filter.mpr ⟨hc,?_⟩
  intro x hx
  simp only [min_self,max_self,mem_Icc] at hx
  have he : x=c := by omega
  rw [he]
  exact hc

theorem denseRun_of_interval {S : Finset ℕ} {a b c : ℕ}
    (hsub : Icc a b⊆S) (hac : a≤c) (hcb : c≤b) :
    Icc a b ⊆ denseRun S c := by
  intro x hx
  refine mem_filter.mpr ⟨hsub hx,?_⟩
  intro y hy
  have hxc := mem_Icc.mp hx
  have hyc := mem_Icc.mp hy
  apply hsub
  apply mem_Icc.mpr
  exact ⟨(le_min hxc.1 hac).trans hyc.1,hyc.2.trans (max_le hxc.2 hcb)⟩

theorem denseRun_is_interval {S : Finset ℕ} {c : ℕ} (hc : c∈S) :
    ∃ a b : ℕ, a≤c ∧ c≤b ∧ denseRun S c=Icc a b := by
  let R := denseRun S c
  have hce : c∈R := denseRun_center hc
  have hn : R.Nonempty := ⟨c,hce⟩
  let a := R.min' hn
  let b := R.max' hn
  have ha : a∈R := min'_mem _ _
  have hb : b∈R := max'_mem _ _
  have hac : a≤c := min'_le _ _ hce
  have hcb : c≤b := le_max' _ _ hce
  have haI : Icc a c ⊆ S := by
    have hh := (mem_filter.mp (show a∈denseRun S c from ha)).2
    simpa only [min_eq_left hac,max_eq_right hac] using hh
  have hbI : Icc c b ⊆ S := by
    have hh := (mem_filter.mp (show b∈denseRun S c from hb)).2
    simpa only [min_eq_right hcb,max_eq_left hcb] using hh
  have habI : Icc a b⊆S := by
    intro x hx
    have h := mem_Icc.mp hx
    by_cases hxc : x≤c
    · exact haI (mem_Icc.mpr ⟨h.1,hxc⟩)
    · exact hbI (mem_Icc.mpr ⟨by omega,h.2⟩)
  refine ⟨a,b,hac,hcb,Finset.Subset.antisymm ?_ (denseRun_of_interval habI hac hcb)⟩
  intro x hx
  exact mem_Icc.mpr ⟨min'_le _ _ hx,le_max' _ _ hx⟩

/-- Large pair intersections give an actual common k-site interval in the
whole family. No assumption that the rows are themselves progressions. -/
theorem dense_common_core {k n : ℕ} {F : Finset (Finset ℕ)}
    (hF : AdmissibleK k n F) (hk : 2≤k) (hdense : n+1<2*k)
    (hbig : 2≤F.card) :
    ∃ u : ℕ, 1≤u ∧ u+k-1≤n ∧ ∀ S∈F,Icc u (u+k-1)⊆S := by
  classical
  let c := n/2+1
  have hpairs {S T : Finset ℕ} (hS : S∈F) (hT : T∈F) (hne : S≠T) :
      S∩T ⊆ denseRun S c ∧ S∩T ⊆ denseRun T c := by
    obtain ⟨a,b,ha,hab,hb,hsize,hI⟩:=dense_pair_interval hF hk hdense hS hT hne
    have hcc : c∈Icc a b := dense_interval_mid ha hab hb hsize hdense
    rw [hI]
    refine ⟨denseRun_of_interval ?_ (mem_Icc.mp hcc).1 (mem_Icc.mp hcc).2,
      denseRun_of_interval ?_ (mem_Icc.mp hcc).1 (mem_Icc.mp hcc).2⟩
    · rw [←hI]
      exact inter_subset_left
    · rw [←hI]
      exact inter_subset_right
  have hcentral : ∀ S∈F,c∈S := by
    intro S hS
    obtain ⟨T,hT,hne⟩:=Finset.exists_mem_ne (by omega : 1<F.card) S
    obtain ⟨a,b,ha,hab,hb,hsize,hI⟩:=dense_pair_interval hF hk hdense hS hT hne.symm
    have hc : c∈S∩T := by rw [hI]; exact dense_interval_mid ha hab hb hsize hdense
    exact (mem_inter.mp hc).1
  have hruns : ∀ S∈F,∃ a b : ℕ,a≤c ∧ c≤b ∧ denseRun S c=Icc a b :=
    fun S hS=>denseRun_is_interval (hcentral S hS)
  choose lo hi hLo hHi hRep using hruns
  let L : Finset ℕ→ℕ := fun S=>if hS:S∈F then lo S hS else 0
  let R : Finset ℕ→ℕ := fun S=>if hS:S∈F then hi S hS else 0
  have hLR : ∀ S∈F,L S≤c ∧ c≤R S ∧ denseRun S c=Icc (L S) (R S) := by
    intro S hS
    simp only [L,R,dite_eq_left hS]
    exact ⟨hLo S hS,hHi S hS,hRep S hS⟩
  have hdom : ∀ S∈F,1≤L S ∧ R S≤n := by
    intro S hS
    obtain ⟨hl,hr,he⟩:=hLR S hS
    have ha : L S∈denseRun S c := by rw [he]; exact mem_Icc.mpr ⟨le_rfl,hl.trans hr⟩
    have hb : R S∈denseRun S c := by rw [he]; exact mem_Icc.mpr ⟨hl.trans hr,le_rfl⟩
    exact ⟨(mem_Icc.mp (ext_row_ground hF hS (denseRun_subset _ _ ha))).1,
      (mem_Icc.mp (ext_row_ground hF hS (denseRun_subset _ _ hb))).2⟩
  have hne : F.Nonempty:=card_pos.mp (by omega)
  obtain ⟨S,hS,hSmax⟩:=F.exists_max_image L hne
  obtain ⟨T,hT,hTmin⟩:=F.exists_min_image R hne
  have hsubset : ∃ A : Finset ℕ,k≤A.card ∧ A⊆Icc (L S) (R T) := by
    by_cases hST : S=T
    · subst T
      obtain ⟨V,hV,hVS⟩:=Finset.exists_mem_ne (by omega : 1<F.card) S
      refine ⟨S∩V,hF.2 S hS V hV hVS.symm,?_⟩
      rw [←(hLR S hS).2.2]
      exact (hpairs hS hV hVS.symm).1
    · refine ⟨S∩T,hF.2 S hS T hT hST,?_⟩
      intro x hx
      obtain ⟨hsl,htr⟩:=hpairs hS hT hST
      have h1:=hsl hx
      have h2:=htr hx
      rw [(hLR S hS).2.2] at h1
      rw [(hLR T hT).2.2] at h2
      exact mem_Icc.mpr ⟨(mem_Icc.mp h1).1,(mem_Icc.mp h2).2⟩
  obtain ⟨A,hAc,hA⟩:=hsubset
  have hcard := hAc.trans (card_le_card hA)
  rw [Nat.card_Icc] at hcard
  have hu : 1≤L S := (hdom S hS).1
  have hv : R T≤n := (hdom T hT).2
  refine ⟨L S,hu,by omega,?_⟩
  intro Q hQ
  refine (show Icc (L S) (L S+k-1)⊆denseRun Q c from ?_).trans (denseRun_subset _ _)
  rw [(hLR Q hQ).2.2]
  intro x hx
  exact mem_Icc.mpr ⟨(hSmax Q hQ).trans (mem_Icc.mp hx).1,
    (mem_Icc.mp hx).2.trans ((show L S+k-1≤R T by omega).trans (hTmin Q hQ))⟩

end SimonovitsSos

#print axioms SimonovitsSos.dense_common_core
