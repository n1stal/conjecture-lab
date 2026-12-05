module
public import SSUnifDenseCore
public import SSUnifMiddleLower

@[expose] public section

namespace SimonovitsSos
open Finset Erdos272Prior
open scoped Classical

def denseRect (n u v : ℕ) : Finset (ℕ×ℕ) :=
  (Icc 1 u).product (Icc v n)

def denseFamily (n u v : ℕ) : Finset (Finset ℕ) :=
  (denseRect n u v).image fun p=>Icc p.1 p.2

theorem denseRect_mem {n u v : ℕ} {p : ℕ×ℕ} :
    p∈denseRect n u v ↔ 1≤p.1 ∧ p.1≤u ∧ v≤p.2 ∧ p.2≤n := by
  constructor
  · intro hp
    obtain ⟨ha,hb⟩:=Finset.mem_product.mp (show p∈(Icc 1 u).product (Icc v n) from hp)
    exact ⟨(mem_Icc.mp ha).1,(mem_Icc.mp ha).2,(mem_Icc.mp hb).1,(mem_Icc.mp hb).2⟩
  · rintro ⟨ha,hau,hvb,hb⟩
    exact Finset.mem_product.mpr ⟨mem_Icc.mpr ⟨ha,hau⟩,mem_Icc.mpr ⟨hvb,hb⟩⟩

theorem denseRect_card {n u v : ℕ} (hv : v≤n) :
    (denseRect n u v).card=u*(n-v+1) := by
  calc
    (denseRect n u v).card = (Icc 1 u).card*(Icc v n).card := Finset.card_product _ _
    _ = u*(n-v+1) := by
      rw [Nat.card_Icc,Nat.card_Icc]
      congr 1 <;> omega

theorem denseFamily_card {n u v : ℕ} (huv : u≤v) :
    (denseFamily n u v).card=(denseRect n u v).card := by
  apply card_image_of_injOn
  apply icc_map_inj
  intro p hp
  obtain ⟨_,hpu,hvp,_⟩:=denseRect_mem.mp hp
  exact hpu.trans (huv.trans hvp)

theorem denseFamily_ok {k n u : ℕ} (hk : 2≤k) (hu : 1≤u)
    (_hv : u+k-1≤n) : AdmissibleK k n (denseFamily n u (u+k-1)) := by
  let v:=u+k-1
  let G:=denseFamily n u v
  have hs : ∀ S∈G,S⊆Icc 1 n ∧ Icc u v⊆S ∧ IsProg S := by
    intro S hS
    obtain ⟨p,hp,rfl⟩:=mem_image.mp hS
    obtain ⟨hl,hlu,hvr,hr⟩:=denseRect_mem.mp hp
    exact ⟨leftRight_interval_sub hl hr,leftRight_interval_sub hlu hvr,
      hasStep_prog (interval_hasStep (by dsimp [v] at hvr; omega))⟩
  have hU : k≤(Icc u v).card := by rw [Nat.card_Icc]; dsimp [v]; omega
  have hi : ∀ S∈G,∀ T∈G,k≤(S∩T).card :=
    fun S hS T hT=>hU.trans (card_le_card (subset_inter (hs S hS).2.1 (hs T hT).2.1))
  exact ⟨⟨fun S hS=>mem_powerset.mpr (hs S hS).1,
    fun S hS T hT _=>ap_inter_positive (hs S hS).2.2 (hs T hT).2.2 (hk.trans (hi S hS T hT))⟩,
    fun S hS T hT _=>hi S hS T hT⟩

/-- An actual site of S separated from its common core by a missing site. -/
def denseBad (S : Finset ℕ) (u v z : ℕ) : Prop :=
  z∈S ∧ ¬Icc (min z u) (max z v)⊆S

theorem denseBad_outside {S : Finset ℕ} {u v z : ℕ} (hU : Icc u v⊆S)
    (hz : denseBad S u v z) : z<u ∨ v<z := by
  by_contra h
  have h1 : u≤z := by omega
  have h2 : z≤v := by omega
  apply hz.2
  simpa only [min_eq_right h1,max_eq_right h2] using hU

theorem dense_has_bad {S : Finset ℕ} {u v : ℕ} (huv : u<v) (hU : Icc u v⊆S)
    (hS : ¬IsProg S) : ∃ z : ℕ,denseBad S u v z := by
  classical
  have hu : u∈S := hU (mem_Icc.mpr ⟨le_rfl,huv.le⟩)
  have hv : v∈S := hU (mem_Icc.mpr ⟨huv.le,le_rfl⟩)
  have hn : S.Nonempty:=⟨u,hu⟩
  let a := S.min' hn
  let b := S.max' hn
  have ha : a∈S := min'_mem _ _
  have hb : b∈S := max'_mem _ _
  have hau : a≤u := min'_le _ _ hu
  have hvb : v≤b := le_max' _ _ hv
  by_contra h
  have hfull : ∀ z∈S,Icc (min z u) (max z v)⊆S := by
    intro z hz
    by_contra hh
    exact h ⟨z,hz,hh⟩
  have hav : Icc a v⊆S := by
    simpa only [min_eq_left hau,max_eq_right (hau.trans huv.le)] using hfull a ha
  have hub : Icc u b⊆S := by
    simpa only [min_eq_right (huv.le.trans hvb),max_eq_left hvb] using hfull b hb
  have hSrep : S=Icc a b := by
    apply Finset.Subset.antisymm
    · intro x hx
      exact mem_Icc.mpr ⟨min'_le _ _ hx,le_max' _ _ hx⟩
    · intro x hx
      have hx' := mem_Icc.mp hx
      by_cases hxu : x≤u
      · exact hav (mem_Icc.mpr ⟨hx'.1,hxu.trans huv.le⟩)
      · exact hub (mem_Icc.mpr ⟨by omega,hx'.2⟩)
  apply hS
  rw [hSrep]
  exact hasStep_prog (interval_hasStep (hau.trans_lt (huv.trans_le hvb)))

/-- A bad site is private to its row, as all pair intersections are intervals
containing the common core. -/
theorem dense_bad_private {k n u v : ℕ} {F : Finset (Finset ℕ)}
    (hk : 2≤k) (hdense : n+1<2*k) (hF : AdmissibleK k n F)
    (huv : u≤v) (hcore : ∀ S∈F,Icc u v⊆S)
    {S T : Finset ℕ} (hS : S∈F) (hT : T∈F) (hne : S≠T)
    {z : ℕ} (hz : denseBad S u v z) : z∉T := by
  intro hzt
  obtain ⟨a,b,_,_,_,_,he⟩:=dense_pair_interval hF hk hdense hS hT hne
  have hu : u∈S∩T := mem_inter.mpr
    ⟨hcore S hS (mem_Icc.mpr ⟨le_rfl,huv⟩),hcore T hT (mem_Icc.mpr ⟨le_rfl,huv⟩)⟩
  have hv : v∈S∩T := mem_inter.mpr
    ⟨hcore S hS (mem_Icc.mpr ⟨huv,le_rfl⟩),hcore T hT (mem_Icc.mpr ⟨huv,le_rfl⟩)⟩
  have hzi : z∈S∩T := mem_inter.mpr ⟨hz.1,hzt⟩
  rw [he] at hu hv hzi
  apply hz.2
  refine (leftRight_interval_sub (le_min (mem_Icc.mp hzi).1 (mem_Icc.mp hu).1)
    (max_le (mem_Icc.mp hzi).2 (mem_Icc.mp hv).2)).trans ?_
  rw [←he]
  exact inter_subset_left

/-- Any interval superseting the core and containing a bad site is absent
from the whole admissible family. -/
theorem dense_bad_interval_missing {k n u v : ℕ} {F : Finset (Finset ℕ)}
    (hk : 2≤k) (hdense : n+1<2*k) (hF : AdmissibleK k n F)
    (huv : u<v) (hcore : ∀ S∈F,Icc u v⊆S)
    {S : Finset ℕ} (hS : S∈F) (hbad : ¬IsProg S)
    {z : ℕ} (hz : denseBad S u v z)
    {p : ℕ×ℕ} (hrect : p∈denseRect n u v)
    (hzI : z∈Icc p.1 p.2) : Icc p.1 p.2∉F := by
  intro hI
  obtain ⟨_,hl,hr,_⟩:=denseRect_mem.mp hrect
  have hp : IsProg (Icc p.1 p.2) :=
    hasStep_prog (interval_hasStep (hl.trans_lt (huv.trans_le hr)))
  have hne : S≠Icc p.1 p.2 := by intro h; exact hbad (h.symm ▸ hp)
  exact (dense_bad_private hk hdense hF huv.le hcore hS hI hne hz) hzI

/-- Canonical edge cell of a bad site. Left and right cells are disjoint
and determine their private bad site. -/
def denseMark (u v z : ℕ) : ℕ×ℕ :=
  if z<u then (z,v) else (u,z)

theorem denseMark_hits {n u v z : ℕ} (hu : 1≤u) (huv : u≤v) (hv : v≤n)
    (hz : z∈Icc 1 n) (hout : z<u ∨ v<z) :
    denseMark u v z∈denseRect n u v ∧ z∈Icc (denseMark u v z).1 (denseMark u v z).2 := by
  obtain ⟨hza,hzb⟩:=mem_Icc.mp hz
  rcases hout with hl|hr
  · simp only [denseMark,ite_eq_left hl,denseRect_mem,mem_Icc]
    exact ⟨⟨hza,hl.le,le_rfl,hv⟩,le_rfl,hl.le.trans huv⟩
  · have h : ¬z<u := by omega
    simp only [denseMark,ite_eq_right h,denseRect_mem,mem_Icc]
    exact ⟨⟨hu,le_rfl,hr.le,hzb⟩,huv.trans hr.le,le_rfl⟩

theorem denseMark_inj {u v z w : ℕ} (huv : u≤v)
    (hz : z<u ∨ v<z) (hw : w<u ∨ v<w)
    (he : denseMark u v z=denseMark u v w) : z=w := by
  rcases hz with hzl|hzr <;> rcases hw with hwl|hwr
  · simpa only [denseMark,ite_eq_left hzl,ite_eq_left hwl] using congrArg Prod.fst he
  · have h : ¬w<u := by omega
    simp only [denseMark,ite_eq_left hzl,ite_eq_right h,Prod.mk.injEq] at he
    omega
  · have h : ¬z<u := by omega
    simp only [denseMark,ite_eq_right h,ite_eq_left hwl,Prod.mk.injEq] at he
    omega
  · have h : ¬z<u := by omega
    have h' : ¬w<u := by omega
    simpa only [denseMark,ite_eq_right h,ite_eq_right h'] using congrArg Prod.snd he

def denseCodeSpec (F : Finset (Finset ℕ)) (S : Finset ℕ) (n u v : ℕ)
    (p : ℕ×ℕ) : Prop :=
  p∈denseRect n u v ∧
    ((IsProg S ∧ S=Icc p.1 p.2) ∨
      (¬IsProg S ∧ ∃ z : ℕ,denseBad S u v z ∧ p=denseMark u v z ∧ Icc p.1 p.2∉F))

theorem dense_code_exists {k n u : ℕ} {F : Finset (Finset ℕ)}
    (hk : 2≤k) (hdense : n+1<2*k) (hF : AdmissibleK k n F)
    (hu : 1≤u) (hv : u+k-1≤n) (hcore : ∀ S∈F,Icc u (u+k-1)⊆S)
    {S : Finset ℕ} (hS : S∈F) :
    ∃ p : ℕ×ℕ,denseCodeSpec F S n u (u+k-1) p := by
  classical
  let v := u+k-1
  have huv : u<v := by dsimp [v]; omega
  have huS : u∈S := hcore S hS (mem_Icc.mpr ⟨le_rfl,huv.le⟩)
  have hvS : v∈S := hcore S hS (mem_Icc.mpr ⟨huv.le,le_rfl⟩)
  have hc : k≤S.card := by
    have hh := card_le_card (hcore S hS)
    rw [Nat.card_Icc] at hh
    omega
  by_cases hP : IsProg S
  · obtain ⟨a,b,ha,hab,hb,_,hrep⟩:=dense_long_interval hk hdense (ext_row_ground hF hS) hP hc
    rw [hrep] at huS hvS
    exact ⟨(a,b),denseRect_mem.mpr ⟨ha,(mem_Icc.mp huS).1,(mem_Icc.mp hvS).2,hb⟩,
      Or.inl ⟨hP,hrep⟩⟩
  · obtain ⟨z,hz⟩:=dense_has_bad huv (hcore S hS) hP
    have hout := denseBad_outside (hcore S hS) hz
    have hh:=denseMark_hits hu huv.le hv (ext_row_ground hF hS hz.1) hout
    refine ⟨denseMark u v z,hh.1,Or.inr ⟨hP,z,hz,rfl,?_⟩⟩
    exact dense_bad_interval_missing hk hdense hF huv hcore hS hP hz hh.1 hh.2

theorem dense_code_inj {k n u v : ℕ} {F : Finset (Finset ℕ)}
    (hk : 2≤k) (hdense : n+1<2*k) (hF : AdmissibleK k n F)
    (huv : u≤v) (hcore : ∀ S∈F,Icc u v⊆S)
    {S T : Finset ℕ} (hS : S∈F) (hT : T∈F)
    {p : ℕ×ℕ} (hp : denseCodeSpec F S n u v p) (hq : denseCodeSpec F T n u v p) :
    S=T := by
  rcases hp.2 with ⟨_,hs⟩|⟨_,z,hz,hzp,hm⟩
  · rcases hq.2 with ⟨_,ht⟩|⟨_,w,hw,hwp,hm'⟩
    · exact hs.trans ht.symm
    · exact False.elim (hm' (hs ▸ hS))
  · rcases hq.2 with ⟨_,ht⟩|⟨_,w,hw,hwp,hm'⟩
    · exact False.elim (hm (ht ▸ hT))
    · have hzw : z=w:=denseMark_inj huv
        (denseBad_outside (hcore S hS) hz) (denseBad_outside (hcore T hT) hw)
        (hzp.symm.trans hwp)
      subst w
      by_contra hne
      exact (dense_bad_private hk hdense hF huv hcore hS hT hne hz) hw.1

end SimonovitsSos

#print axioms SimonovitsSos.dense_code_exists
#print axioms SimonovitsSos.dense_code_inj
