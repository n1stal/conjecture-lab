module
public import SSFinal

@[expose] public section

namespace SimonovitsSos
open Finset Erdos272Prior
open scoped Classical

/-- Actual arithmetic-intersection families with minimum intersection k. -/
def AdmissibleK (k n : ℕ) (F : Finset (Finset ℕ)) : Prop :=
  Erdos272.IsArithInterSet n F ∧
    (∀ S ∈ F, ∀ T ∈ F, S ≠ T → k ≤ (S ∩ T).card)

def IsExtremalK (k n : ℕ) (F : Finset (Finset ℕ)) : Prop :=
  AdmissibleK k n F ∧ (∀ G : Finset (Finset ℕ), AdmissibleK k n G → G.card ≤ F.card)

noncomputable def apPart (F : Finset (Finset ℕ)) : Finset (Finset ℕ) := F.filter IsProg

noncomputable def croatPart (F : Finset (Finset ℕ)) : Finset (Finset ℕ) := F.filter fun S => ¬IsProg S

def HasStep (S : Finset ℕ) (d : ℕ) : Prop :=
  0<d ∧ 2≤S.card ∧ ∃ r b : ℕ, r<d ∧ S=nativeAP d r b S.card

noncomputable def apDir (F : Finset (Finset ℕ)) (d : ℕ) : Finset (Finset ℕ) :=
  F.filter fun S => HasStep S d

/-- Integer upper for one exact-step class; harmless rounding slack. -/
def upperCell (n d : ℕ) : ℕ := (n/d+3)^2/4

/-- Total one-direction losses relative to the independent interval bound. -/
noncomputable def deficit (n : ℕ) (F : Finset (Finset ℕ)) : ℕ :=
  ∑ d ∈ Icc 1 n, (upperCell n d - (apDir F d).card)

/-- All candidate native steps constrained by the actual dense direction band. -/
noncomputable def allowedSteps (n : ℕ) (E : Finset ℕ) : Finset ℕ :=
  (Icc 1 n).filter fun d => ∀ e∈E, d*e ≤ n*Nat.gcd d e

/-- Number of possible tickets per residue in the central band. -/
def ticketWeight (n H d : ℕ) : ℕ := 2+(2*H*(n.sqrt+1))/d

theorem admissibleK_sub {k n : ℕ} {F G : Finset (Finset ℕ)}
    (hF : AdmissibleK k n F) (hG : G⊆F) : AdmissibleK k n G :=
  ⟨Erdos272Prior.admissible_subfamily hF.1 hG,
    fun S hS T hT hne => hF.2 S (hG hS) T (hG hT) hne⟩

theorem ext_row_ground {k n : ℕ} {F : Finset (Finset ℕ)}
    (hF : AdmissibleK k n F) {S : Finset ℕ} (hS : S∈F) : S⊆Icc 1 n :=
  mem_powerset.mp (hF.1.1 hS)

theorem ext_row_card {k n : ℕ} {F : Finset (Finset ℕ)}
    (hF : AdmissibleK k n F) (hbig : 2≤F.card) {S : Finset ℕ} (hS : S∈F) :
    k≤S.card := by
  obtain ⟨T,hT,hne⟩:=Finset.exists_mem_ne (by omega : 1<F.card) S
  exact (hF.2 S hS T hT hne.symm).trans (Finset.card_le_card Finset.inter_subset_left)

theorem hasStep_of_prog {S : Finset ℕ} (hP : IsProg S) (hcard : 2≤S.card) :
    ∃ d, HasStep S d := by
  obtain ⟨d,r,b,hd,hr,he⟩:=prog_native_rep hP hcard
  exact ⟨d,hd,hcard,r,b,hr,he⟩

theorem hasStep_prog {S : Finset ℕ} {d : ℕ} (h : HasStep S d) : IsProg S := by
  rcases h with ⟨hd,_,r,b,_,he⟩
  rw [he]
  exact native_prog hd

theorem hasStep_unique {S : Finset ℕ} {d e : ℕ}
    (h : HasStep S d) (h' : HasStep S e) : d=e := by
  rcases h with ⟨hd,hcard,r,b,hr,hrep⟩
  rcases h' with ⟨he,_,t,c,ht,hrep'⟩
  have hxd : r+d*b∈S := by
    rw [hrep]
    exact native_start_mem (k:=S.card) (by omega)
  have hyd : r+d*(b+1)∈S := by
    rw [hrep]
    exact mem_nativeAP.mpr ⟨b+1,by omega,by omega,rfl⟩
  have hxe : t+e*c∈S := by
    rw [hrep']
    exact native_start_mem (k:=S.card) (by omega)
  have hye : t+e*(c+1)∈S := by
    rw [hrep']
    exact mem_nativeAP.mpr ⟨c+1,by omega,by omega,rfl⟩
  have hdiv1 := native_dvd_diff (d:=e) (r:=t) (b:=c) (k:=S.card)
    (x:=r+d*b) (y:=r+d*(b+1)) (by rwa [←hrep']) (by rwa [←hrep'])
    (by rw [Nat.mul_succ]; omega)
  have hdiv2 := native_dvd_diff (d:=d) (r:=r) (b:=b) (k:=S.card)
    (x:=t+e*c) (y:=t+e*(c+1)) (by rwa [←hrep]) (by rwa [←hrep])
    (by rw [Nat.mul_succ]; omega)
  simp only [Nat.mul_succ,←Nat.add_assoc,Nat.add_sub_cancel_left] at hdiv1 hdiv2
  exact Nat.dvd_antisymm hdiv2 hdiv1

theorem hasStep_le_n {k n : ℕ} {F : Finset (Finset ℕ)} {S : Finset ℕ} {d : ℕ}
    (hF : AdmissibleK k n F) (hS : S∈F) (hd : HasStep S d) : d≤n := by
  obtain ⟨hpos,hcard,r,b,hr,he⟩:=hd
  have hx : r+d*b∈S := by
    rw [he]
    exact native_start_mem (k:=S.card) (by omega)
  have hy : r+d*(b+1)∈S := by
    rw [he]
    exact mem_nativeAP.mpr ⟨b+1,by omega,by omega,rfl⟩
  have hxy := (mem_Icc.mp (ext_row_ground hF hS hy)).2
  rw [Nat.mul_succ] at hxy
  omega

theorem croat_bound : ∃ C : ℕ, ∀ k n F, 2≤k → AdmissibleK k n F →
    (croatPart F).card ≤ C*(n+1)*(n.sqrt+1) := by
  obtain ⟨C,hC⟩:=crooked_progression_intersections_three_halves
  refine ⟨C,?_⟩
  intro k n F hk hF
  have hsub : croatPart F⊆F := filter_subset _ _
  have hK := admissibleK_sub hF hsub
  apply hC n (croatPart F)
  exact ⟨hK.1,fun S hS=>(mem_filter.mp hS).2,
    fun S hS T hT hne => hk.trans (hK.2 S hS T hT hne)⟩

/-- Native unit progressions are ordinary closed integer intervals. -/
theorem interval_eq_native {a b : ℕ} (hab : a≤b) :
    Icc a b = nativeAP 1 0 a (b-a+1) := by
  ext x
  rw [mem_Icc,mem_nativeAP]
  simp only [one_mul,zero_add]
  constructor
  · intro hx
    exact ⟨x,hx.1,by omega,rfl⟩
  · rintro ⟨i,hi,hj,rfl⟩
    omega

theorem interval_hasStep {a b : ℕ} (hab : a<b) : HasStep (Icc a b) 1 := by
  have hcard : (Icc a b).card=b-a+1 := by simp [Nat.card_Icc]; omega
  exact ⟨by decide,by omega,0,a,by decide,by rw [hcard]; exact interval_eq_native (by omega)⟩

theorem hasStep_one_interval {S : Finset ℕ} (h : HasStep S 1) :
    ∃ a b : ℕ,a<b ∧ S=Icc a b := by
  obtain ⟨_,hcard,r,a,hr,he⟩:=h
  have hr0 : r=0 := by omega
  subst r
  refine ⟨a,a+S.card-1,by omega,?_⟩
  have hnat : (a+S.card-1)-a+1=S.card := by omega
  rw [interval_eq_native (by omega),hnat]
  exact he

/-- The intersection of two actual native progressions is the native lcm-grid
between its extreme common points, provided it contains at least two points. -/
theorem ap_inter_positive {S T : Finset ℕ}
    (hS : IsProg S) (hT : IsProg T) (hcard : 2≤(S∩T).card) :
    ∃ l>0,((S∩T : Finset ℕ):Set ℕ).IsAPOfLength l := by
  have hSc : 2≤S.card := hcard.trans (card_le_card inter_subset_left)
  have hTc : 2≤T.card := hcard.trans (card_le_card inter_subset_right)
  obtain ⟨d,r,i,hd,hr,hs⟩:=prog_native_rep hS hSc
  obtain ⟨e,t,j,he,ht,ht'⟩:=prog_native_rep hT hTc
  have hn : (S∩T).Nonempty := card_pos.mp (by omega)
  let a := (S∩T).min' hn
  let b := (S∩T).max' hn
  have ha : a∈S∩T := Finset.min'_mem _ _
  have hb : b∈S∩T := Finset.max'_mem _ _
  have hab : a≤b := Finset.min'_le _ _ hb
  let L := Nat.lcm d e
  have hL : 0<L := Nat.lcm_pos hd he
  have hdiv {x : ℕ} (hx : x∈S∩T) : L∣x-a := by
    have hax : a≤x := Finset.min'_le _ _ hx
    have hsa : a∈nativeAP d r i S.card := by rw [←hs]; exact (mem_inter.mp ha).1
    have hsx : x∈nativeAP d r i S.card := by rw [←hs]; exact (mem_inter.mp hx).1
    have hta : a∈nativeAP e t j T.card := by rw [←ht']; exact (mem_inter.mp ha).2
    have htx : x∈nativeAP e t j T.card := by rw [←ht']; exact (mem_inter.mp hx).2
    exact Nat.lcm_dvd (native_dvd_diff hsa hsx hax) (native_dvd_diff hta htx hax)
  have hrep : S∩T=natAP a L ((b-a)/L+1) := by
    ext x
    rw [mem_natAP]
    constructor
    · intro hx
      have hax : a≤x := Finset.min'_le _ _ hx
      have hxb : x≤b := Finset.le_max' _ _ hx
      have hmul : ((x-a)/L)*L=x-a := Nat.div_mul_cancel (hdiv hx)
      refine ⟨(x-a)/L,by have hh : (x-a)/L≤(b-a)/L := Nat.div_le_div_right (by omega); omega,?_⟩
      omega
    · rintro ⟨q,hq,heq⟩
      have hax : a≤x := by omega
      have hqb : q≤(b-a)/L := by omega
      have hqmul:=Nat.mul_le_mul_right L hqb
      have hdivb := Nat.div_mul_le_self (b-a) L
      have hxb : x≤b := by omega
      have hLx : L∣x-a := ⟨q,by rw [←heq,Nat.add_sub_cancel_left,Nat.mul_comm]⟩
      have hsa : a∈nativeAP d r i S.card := by rw [←hs]; exact (mem_inter.mp ha).1
      have hsb : b∈nativeAP d r i S.card := by rw [←hs]; exact (mem_inter.mp hb).1
      have hta : a∈nativeAP e t j T.card := by rw [←ht']; exact (mem_inter.mp ha).2
      have htb : b∈nativeAP e t j T.card := by rw [←ht']; exact (mem_inter.mp hb).2
      refine mem_inter.mpr ⟨?_,?_⟩
      · rw [hs]
        exact native_between hd hsa hsb hax hxb (dvd_trans (Nat.dvd_lcm_left _ _) hLx)
      · rw [ht']
        exact native_between he hta htb hax hxb (dvd_trans (Nat.dvd_lcm_right _ _) hLx)
  let l : ℕ := (b-a)/L+1
  have hlpos : 0<l := Nat.succ_pos _
  refine ⟨(l:ℕ∞),by exact_mod_cast hlpos,?_⟩
  rw [hrep]
  exact natAP_isAP hL

end SimonovitsSos
