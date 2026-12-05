/- Szabó's exact lower construction,
   explicitly credited. All family members are actual Finsets of naturals. -/
module
public import NearMaxAdapters

@[expose] public section
namespace Erdos272Eventual
open Finset Erdos272Prior

abbrev APPositive (S : Finset ℕ) : Prop := ∃ l>0,(S:Set ℕ).IsAPOfLength l

def smallStar (n c : ℕ) : Finset (Finset ℕ) :=
  insert {c} (((Icc 1 n).powersetCard 2).image (insert c))

lemma smallStar_card (n c : ℕ) : (smallStar n c).card=n.choose 2+1 := by
  have hinj : Set.InjOn (insert c) (((Icc 1 n).powersetCard 2):Set (Finset ℕ)) := by
    intro S hS T hT heq
    exact insert_injective_fixed_card ((Finset.mem_powersetCard.mp hS).2.trans
      (Finset.mem_powersetCard.mp hT).2.symm) heq
  have hnot : {c}∉(((Icc 1 n).powersetCard 2).image (insert c)) := by
    intro h
    obtain ⟨S,hS,heq⟩ := Finset.mem_image.mp h
    have hh := Finset.card_le_card (Finset.subset_insert c S)
    rw [heq,(Finset.mem_powersetCard.mp hS).2,Finset.card_singleton] at hh
    omega
  rw [smallStar,Finset.card_insert_of_notMem hnot,Finset.card_image_of_injOn hinj,Finset.card_powersetCard]
  simp

lemma smallStar_specs {n c : ℕ} (hc : c∈Icc 1 n) {S : Finset ℕ} (hS : S∈smallStar n c) :
    S⊆Icc 1 n ∧ c∈S ∧ S.card≤3 := by
  rcases Finset.mem_insert.mp hS with rfl|hS
  · simp [hc]
  · obtain ⟨T,hT,rfl⟩ := Finset.mem_image.mp hS
    exact ⟨Finset.insert_subset hc (Finset.mem_powersetCard.mp hT).1,by simp,
      (Finset.card_insert_le _ _).trans (by rw [(Finset.mem_powersetCard.mp hT).2])⟩

def grid (c d : ℕ) : Finset ℕ := {c-2*d,c-d,c,c+d,c+2*d}

def window (c d : ℕ) (t : Fin 3) : Finset ℕ :=
  if t=0 then grid c d else if t=1 then {c-2*d,c-d,c,c+d} else {c-d,c,c+d,c+2*d}

def blocked (c d : ℕ) (t : Bool) : Finset ℕ :=
  if t then {c-d,c,c+2*d} else {c-2*d,c,c+d}

lemma window_subset_grid (c d : ℕ) (t : Fin 3) : window c d t⊆grid c d := by
  fin_cases t <;> simp [window,grid,Finset.insert_subset_iff]

lemma window_center (c d : ℕ) (t : Fin 3) : c∈window c d t := by
  fin_cases t <;> simp [window,grid]
lemma window_right_neighbor (c d : ℕ) (t : Fin 3) : c+d∈window c d t := by
  fin_cases t <;> simp [window,grid]
lemma window_left_neighbor (c d : ℕ) (t : Fin 3) : c-d∈window c d t := by
  fin_cases t <;> simp [window,grid]

lemma grid_AP_model {c d : ℕ} (h : 2*d≤c) : grid c d=natAP (c-2*d) d 5 := by
  ext x
  simp only [grid,Finset.mem_insert,Finset.mem_singleton,mem_natAP]
  constructor
  · intro hx
    rcases hx with rfl|rfl|rfl|rfl|rfl
    · exact ⟨0,by decide,by omega⟩
    · exact ⟨1,by decide,by omega⟩
    · exact ⟨2,by decide,by omega⟩
    · exact ⟨3,by decide,by omega⟩
    · exact ⟨4,by decide,by omega⟩
  · rintro ⟨i,hi,heq⟩
    interval_cases i <;> omega

lemma low_window_model {c d : ℕ} (h : 2*d≤c) :
    ({c-2*d,c-d,c,c+d}:Finset ℕ)=natAP (c-2*d) d 4 := by
  ext x
  simp only [Finset.mem_insert,Finset.mem_singleton,mem_natAP]
  constructor
  · intro hx
    rcases hx with rfl|rfl|rfl|rfl
    · exact ⟨0,by decide,by omega⟩
    · exact ⟨1,by decide,by omega⟩
    · exact ⟨2,by decide,by omega⟩
    · exact ⟨3,by decide,by omega⟩
  · rintro ⟨i,hi,heq⟩
    interval_cases i <;> omega
lemma high_window_model {c d : ℕ} (h : d≤c) :
    ({c-d,c,c+d,c+2*d}:Finset ℕ)=natAP (c-d) d 4 := by
  ext x
  simp only [Finset.mem_insert,Finset.mem_singleton,mem_natAP]
  constructor
  · intro hx
    rcases hx with rfl|rfl|rfl|rfl
    · exact ⟨0,by decide,by omega⟩
    · exact ⟨1,by decide,by omega⟩
    · exact ⟨2,by decide,by omega⟩
    · exact ⟨3,by decide,by omega⟩
  · rintro ⟨i,hi,heq⟩
    interval_cases i <;> omega

lemma window_AP {c d : ℕ} (hd : 0<d) (hc : 2*d≤c) (t : Fin 3) : APPositive (window c d t) := by
  fin_cases t
  · simp only [window,Fin.isValue,if_pos rfl]
    rw [grid_AP_model hc]
    exact ⟨5,by norm_num,natAP_isAP hd⟩
  · simp [window,low_window_model hc]
    exact ⟨4,by norm_num,natAP_isAP hd⟩
  · simp [window,high_window_model (by omega : d≤c)]
    exact ⟨4,by norm_num,natAP_isAP hd⟩

lemma window_card_ge_four {c d : ℕ} (hd : 0<d) (hc : 2*d≤c) (t : Fin 3) :
    4≤(window c d t).card := by
  fin_cases t <;> simp [window,grid_AP_model hc,low_window_model hc,
    high_window_model (by omega : d≤c),card_natAP hd]

lemma AP_of_arithmetic_triple {x y z : ℕ} (hxy : x<y) (hyz : y<z) (harith : x+z=2*y) :
    APPositive ({x,y,z}:Finset ℕ) := by
  have hrep : ({x,y,z}:Finset ℕ)=natAP x (y-x) 3 := by
    ext w
    simp only [Finset.mem_insert,Finset.mem_singleton,mem_natAP]
    constructor
    · intro hw
      rcases hw with rfl|rfl|rfl
      · exact ⟨0,by decide,by omega⟩
      · exact ⟨1,by decide,by omega⟩
      · exact ⟨2,by decide,by omega⟩
    · rintro ⟨i,hi,heq⟩
      interval_cases i <;> omega
  rw [hrep]
  exact ⟨3,by norm_num,natAP_isAP (by omega : 0<y-x)⟩

lemma grid_inter_small_ratio {c d e : ℕ} (hd : 0<d) (he : 0<e)
    (hc : 2*d≤c) (hc' : 2*e≤c) (h : d=2*e) :
    grid c d∩grid c e⊆({c-d,c,c+d}:Finset ℕ) := by
  intro x hx
  obtain ⟨hx1,hx2⟩ := Finset.mem_inter.mp hx
  simp only [grid,Finset.mem_insert,Finset.mem_singleton] at hx1 hx2 ⊢
  rcases hx1 with rfl|rfl|rfl|rfl|rfl <;>
    rcases hx2 with hx2|hx2|hx2|hx2|hx2 <;> omega

lemma grid_inter_distinct_ratio {c d e : ℕ} (hd : 0<d) (he : 0<e)
    (hc : 2*d≤c) (hc' : 2*e≤c) (hne : d≠e) (hde : d≠2*e) (hed : e≠2*d) :
    grid c d∩grid c e⊆({c}:Finset ℕ) := by
  intro x hx
  obtain ⟨hx1,hx2⟩ := Finset.mem_inter.mp hx
  simp only [grid,Finset.mem_insert,Finset.mem_singleton] at hx1 hx2 ⊢
  rcases hx1 with rfl|rfl|rfl|rfl|rfl <;>
    rcases hx2 with hx2|hx2|hx2|hx2|hx2 <;> omega

lemma subset_center_triple_AP {S : Finset ℕ} {c d : ℕ}
    (hd : 0<d) (hc : d≤c) (hsub : S⊆({c-d,c,c+d}:Finset ℕ)) (hcS : c∈S) : APPositive S := by
  by_cases hsmall : S.card≤2
  · exact nonempty_small_isAP ⟨c,hcS⟩ hsmall
  have hT : ({c-d,c,c+d}:Finset ℕ).card=3 := by
    have h1 : c-d∉({c,c+d}:Finset ℕ) := by
      simp only [Finset.mem_insert,Finset.mem_singleton]
      omega
    have h2 : c∉({c+d}:Finset ℕ) := by
      simp only [Finset.mem_singleton]
      omega
    rw [Finset.card_insert_of_notMem h1,Finset.card_insert_of_notMem h2,Finset.card_singleton]
  have heq := Finset.eq_of_subset_of_card_le hsub (by omega : ({c-d,c,c+d}:Finset ℕ).card≤S.card)
  rw [heq]
  exact AP_of_arithmetic_triple (by omega) (by omega) (by omega)

lemma two_windows_inter_AP {c d e : ℕ} (hd : 0<d) (he : 0<e)
    (hc : 2*d≤c) (hc' : 2*e≤c) (i j : Fin 3) :
    APPositive (window c d i∩window c e j) := by
  have hcenter : c∈window c d i∩window c e j := Finset.mem_inter.mpr
    ⟨window_center _ _ _,window_center _ _ _⟩
  have hsub : window c d i∩window c e j⊆grid c d∩grid c e := Finset.inter_subset_inter
    (window_subset_grid _ _ _) (window_subset_grid _ _ _)
  by_cases hsame : d=e
  · subst e
    have h01 : window c d 0∩window c d 1=window c d 1 := by
      change grid c d∩window c d 1=window c d 1
      exact Finset.inter_eq_right.mpr (window_subset_grid c d 1)
    have h02 : window c d 0∩window c d 2=window c d 2 := by
      change grid c d∩window c d 2=window c d 2
      exact Finset.inter_eq_right.mpr (window_subset_grid c d 2)
    have h12 : window c d 1∩window c d 2=({c-d,c,c+d}:Finset ℕ) := by
      ext x
      simp [window]
      omega
    have h10 : window c d 1∩window c d 0=window c d 1 := by
      rw [Finset.inter_comm,h01]
    have h20 : window c d 2∩window c d 0=window c d 2 := by
      rw [Finset.inter_comm,h02]
    have h21 : window c d 2∩window c d 1=({c-d,c,c+d}:Finset ℕ) := by
      rw [Finset.inter_comm,h12]
    fin_cases i <;> fin_cases j
    · change APPositive (window c d 0∩window c d 0)
      rw [Finset.inter_self]
      exact window_AP hd hc 0
    · change APPositive (window c d 0∩window c d 1)
      rw [h01]
      exact window_AP hd hc 1
    · change APPositive (window c d 0∩window c d 2)
      rw [h02]
      exact window_AP hd hc 2
    · change APPositive (window c d 1∩window c d 0)
      rw [h10]
      exact window_AP hd hc 1
    · change APPositive (window c d 1∩window c d 1)
      rw [Finset.inter_self]
      exact window_AP hd hc 1
    · change APPositive (window c d 1∩window c d 2)
      rw [h12]
      exact AP_of_arithmetic_triple (by omega) (by omega) (by omega)
    · change APPositive (window c d 2∩window c d 0)
      rw [h20]
      exact window_AP hd hc 2
    · change APPositive (window c d 2∩window c d 1)
      rw [h21]
      exact AP_of_arithmetic_triple (by omega) (by omega) (by omega)
    · change APPositive (window c d 2∩window c d 2)
      rw [Finset.inter_self]
      exact window_AP hd hc 2
  · by_cases hde : d=2*e
    · exact subset_center_triple_AP hd (by omega) (hsub.trans (grid_inter_small_ratio hd he hc hc' hde)) hcenter
    by_cases hed : e=2*d
    · have hh : window c d i∩window c e j⊆grid c e∩grid c d := by
        rwa [Finset.inter_comm (grid c e) (grid c d)]
      exact subset_center_triple_AP he (by omega) (hh.trans (grid_inter_small_ratio he hd hc' hc hed)) hcenter
    · have hh := Finset.card_le_card (hsub.trans (grid_inter_distinct_ratio hd he hc hc' hsame hde hed))
      simp only [Finset.card_singleton] at hh
      exact nonempty_small_isAP ⟨c,hcenter⟩ (by omega)

/-- The six link patterns in a five-point grid are either AP triples or
    precisely one of the two removed triples. -/
lemma grid_triple_AP_or_blocked {c d x y : ℕ} (hd : 0<d) (hc : 2*d≤c)
    (hx : x∈grid c d) (hy : y∈grid c d) (hxc : x≠c) (hyc : y≠c) (hxy : x≠y) :
    ({c,x,y}:Finset ℕ)=blocked c d false ∨
    ({c,x,y}:Finset ℕ)=blocked c d true ∨ APPositive ({c,x,y}:Finset ℕ) := by
  have h1 := AP_of_arithmetic_triple (x:=c-2*d) (y:=c-d) (z:=c)
    (by omega) (by omega) (by omega)
  have h2 := AP_of_arithmetic_triple (x:=c-2*d) (y:=c) (z:=c+2*d)
    (by omega) (by omega) (by omega)
  have h3 := AP_of_arithmetic_triple (x:=c-d) (y:=c) (z:=c+d)
    (by omega) (by omega) (by omega)
  have h4 := AP_of_arithmetic_triple (x:=c) (y:=c+d) (z:=c+2*d)
    (by omega) (by omega) (by omega)
  simp only [grid,Finset.mem_insert,Finset.mem_singleton] at hx hy
  rcases hx with rfl|rfl|rfl|rfl|rfl <;>
    rcases hy with rfl|rfl|rfl|rfl|rfl
  all_goals first
    | exfalso;omega
    | left;ext w;simp [blocked] <;> tauto
    | right;left;ext w;simp [blocked] <;> tauto
    | right;right;convert h1 using 1 <;> ext w <;> simp <;> tauto
    | right;right;convert h2 using 1 <;> ext w <;> simp <;> tauto
    | right;right;convert h3 using 1 <;> ext w <;> simp <;> tauto
    | right;right;convert h4 using 1 <;> ext w <;> simp <;> tauto


lemma blocked_inj {c d e : ℕ} {i j : Bool} (hd : 0<d) (he : 0<e)
    (hc : 2*d≤c) (hc' : 2*e≤c) (hEq : blocked c d i=blocked c e j) : d=e ∧ i=j := by
  cases i <;> cases j
  · have hm : c+d∈blocked c e false := hEq ▸ (by simp [blocked] : c+d∈blocked c d false)
    simp only [blocked,Bool.false_eq_true,if_false,Finset.mem_insert,Finset.mem_singleton] at hm
    exact ⟨by omega,rfl⟩
  · have hm : c+d∈blocked c e true := hEq ▸ (by simp [blocked] : c+d∈blocked c d false)
    have hl : c-2*d∈blocked c e true := hEq ▸ (by simp [blocked] : c-2*d∈blocked c d false)
    simp [blocked] at hm hl
    omega
  · have hm : c+2*d∈blocked c e false := hEq ▸ (by simp [blocked] : c+2*d∈blocked c d true)
    have hl : c-d∈blocked c e false := hEq ▸ (by simp [blocked] : c-d∈blocked c d true)
    simp [blocked] at hm hl
    omega
  · have hm : c+2*d∈blocked c e true := hEq ▸ (by simp [blocked] : c+2*d∈blocked c d true)
    simp [blocked] at hm
    exact ⟨by omega,rfl⟩

lemma window_extreme_left {c d : ℕ} (hd : 0<d) (hc : 2*d≤c) (t : Fin 3) :
    c-2*d∈window c d t ↔ t≠2 := by
  fin_cases t <;> simp [window,grid] <;> omega
lemma window_extreme_right {c d : ℕ} (hd : 0<d) (hc : 2*d≤c) (t : Fin 3) :
    c+2*d∈window c d t ↔ t≠1 := by
  fin_cases t <;> simp [window,grid] <;> omega

lemma window_inj {c d e : ℕ} {i j : Fin 3} (hd : 0<d) (he : 0<e)
    (hc : 2*d≤c) (hc' : 2*e≤c) (hEq : window c d i=window c e j) : d=e ∧ i=j := by
  have hm : c+d∈grid c e := window_subset_grid _ _ _ (hEq ▸ window_right_neighbor c d i)
  have hn : c+e∈grid c d := window_subset_grid _ _ _ (hEq.symm ▸ window_right_neighbor c e j)
  simp only [grid,Finset.mem_insert,Finset.mem_singleton] at hm hn
  have deq : d=e := by omega
  subst e
  refine ⟨rfl,?_⟩
  have hleft := window_extreme_left hd hc i
  have hleft' := window_extreme_left hd hc j
  have hright := window_extreme_right hd hc i
  have hright' := window_extreme_right hd hc j
  rw [hEq] at hleft hright
  fin_cases i <;> fin_cases j <;> simp_all

noncomputable def removedTriples (c k : ℕ) : Finset (Finset ℕ) :=
  ((Icc 1 k).product (Finset.univ:Finset Bool)).image (fun q=>blocked c q.1 q.2)
noncomputable def addedWindows (c k : ℕ) : Finset (Finset ℕ) :=
  ((Icc 1 k).product (Finset.univ:Finset (Fin 3))).image (fun q=>window c q.1 q.2)

lemma removed_card {c k : ℕ} (hc : 2*k≤c) : (removedTriples c k).card=2*k := by
  classical
  unfold removedTriples
  rw [Finset.card_image_of_injOn]
  · simp [Finset.card_product,Nat.mul_comm]
  · intro a ha b hb heq
    have haI := Finset.mem_Icc.mp (Finset.mem_product.mp ha).1
    have hbI := Finset.mem_Icc.mp (Finset.mem_product.mp hb).1
    have hi := blocked_inj haI.1 hbI.1 (by omega) (by omega) heq
    exact Prod.ext hi.1 hi.2
lemma added_card {c k : ℕ} (hc : 2*k≤c) : (addedWindows c k).card=3*k := by
  classical
  unfold addedWindows
  rw [Finset.card_image_of_injOn]
  · simp [Finset.card_product,Nat.mul_comm]
  · intro a ha b hb heq
    have haI := Finset.mem_Icc.mp (Finset.mem_product.mp ha).1
    have hbI := Finset.mem_Icc.mp (Finset.mem_product.mp hb).1
    have hi := window_inj haI.1 hbI.1 (by omega) (by omega) heq
    exact Prod.ext hi.1 hi.2

lemma grid_in_universe {n c d : ℕ} (hd : 0<d) (hL : 2*d<c) (hR : c+2*d≤n) :
    grid c d⊆Icc 1 n := by
  intro x hx
  simp only [grid,Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl <;> exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩

lemma removed_subset_smallStar {n c k : ℕ} (hc : c∈Icc 1 n)
    (hL : 2*k<c) (hR : c+2*k≤n) : removedTriples c k⊆smallStar n c := by
  classical
  intro S hS
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hS
  obtain ⟨hd,hdk⟩ := Finset.mem_Icc.mp (Finset.mem_product.mp hq).1
  have hgrid := grid_in_universe hd (by omega : 2*q.1<c) (by omega : c+2*q.1≤n)
  cases ht : q.2
  · apply Finset.mem_insert.mpr
    right
    refine Finset.mem_image.mpr ⟨{c-2*q.1,c+q.1},Finset.mem_powersetCard.mpr ⟨?_,?_⟩,?_⟩
    · intro x hx
      apply hgrid
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl <;> simp [grid]
    · simp [show c-2*q.1≠c+q.1 by omega]
    · ext x; simp [blocked,ht];tauto
  · apply Finset.mem_insert.mpr
    right
    refine Finset.mem_image.mpr ⟨{c-q.1,c+2*q.1},Finset.mem_powersetCard.mpr ⟨?_,?_⟩,?_⟩
    · intro x hx
      apply hgrid
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl <;> simp [grid]
    · simp [show c-q.1≠c+2*q.1 by omega]
    · ext x;simp [blocked,ht];tauto

noncomputable def exactLowerFamily (n : ℕ) : Finset (Finset ℕ) :=
  let c := (n+1)/2
  let k := (n-1)/4
  (smallStar n c\removedTriples c k)∪addedWindows c k

lemma exactLowerFamily_card {n : ℕ} (hn : 1≤n) : (exactLowerFamily n).card=targetSize n := by
  classical
  let c := (n+1)/2
  let k := (n-1)/4
  have hc : c∈Icc 1 n := by dsimp [c];exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  have hL : 2*k<c := by dsimp [c,k];omega
  have hR : c+2*k≤n := by dsimp [c,k];omega
  have hsub := removed_subset_smallStar hc hL hR
  have hDis : Disjoint (smallStar n c\removedTriples c k) (addedWindows c k) := by
    rw [Finset.disjoint_left]
    intro S hS hT
    have hs := (smallStar_specs hc (Finset.mem_sdiff.mp hS).1).2.2
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hT
    obtain ⟨hd,hdk⟩ := Finset.mem_Icc.mp (Finset.mem_product.mp hq).1
    have ht := window_card_ge_four hd (by omega : 2*q.1≤c) q.2
    omega
  have hSmall := smallStar_card n c
  have hRem := removed_card (le_of_lt hL)
  have hAdd := added_card (le_of_lt hL)
  have hRemLe := Finset.card_le_card hsub
  change ((smallStar n c\removedTriples c k)∪addedWindows c k).card=n.choose 2+1+k
  rw [Finset.card_union_of_disjoint hDis,Finset.card_sdiff_of_subset hsub,hSmall,hRem,hAdd]
  omega

lemma small_window_inter_AP {n c k d : ℕ} {S : Finset ℕ} {t : Fin 3}
    (hc : c∈Icc 1 n) (hd : 0<d) (hdk : d≤k) (hL : 2*k<c)
    (hS : S∈smallStar n c\removedTriples c k) : APPositive (S∩window c d t) := by
  classical
  have hspec := smallStar_specs hc (Finset.mem_sdiff.mp hS).1
  have hcenter : c∈S∩window c d t := Finset.mem_inter.mpr ⟨hspec.2.1,window_center _ _ _⟩
  by_cases hsmall : (S∩window c d t).card≤2
  · exact nonempty_small_isAP ⟨c,hcenter⟩ hsmall
  have h3 : S.card=3 := by
    have hle := Finset.card_le_card (Finset.inter_subset_left : S∩window c d t⊆S)
    omega
  have hEq : S∩window c d t=S := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
  rw [hEq]
  have hsub : S⊆grid c d := by
    intro x hx
    have hxI : x∈S∩window c d t := hEq.symm ▸ hx
    exact window_subset_grid _ _ _ (Finset.mem_inter.mp hxI).2
  have hp : (S.erase c).card=2 := by rw [Finset.card_erase_of_mem hspec.2.1,h3]
  obtain ⟨x,y,hxy,heq⟩ := Finset.card_eq_two.mp hp
  have hxE : x∈S.erase c := by rw [heq];simp
  have hyE : y∈S.erase c := by rw [heq];simp
  have hSrep : S={c,x,y} := by rw [←Finset.insert_erase hspec.2.1,heq]
  obtain hbad | hbad | hgood := grid_triple_AP_or_blocked hd (by omega : 2*d≤c)
    (hsub (Finset.mem_erase.mp hxE).2) (hsub (Finset.mem_erase.mp hyE).2)
    (Finset.mem_erase.mp hxE).1 (Finset.mem_erase.mp hyE).1 hxy
  · exfalso
    apply (Finset.mem_sdiff.mp hS).2
    rw [hSrep,hbad]
    exact Finset.mem_image.mpr ⟨(d,false),Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hd,hdk⟩,by simp⟩,rfl⟩
  · exfalso
    apply (Finset.mem_sdiff.mp hS).2
    rw [hSrep,hbad]
    exact Finset.mem_image.mpr ⟨(d,true),Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hd,hdk⟩,by simp⟩,rfl⟩
  · exact hSrep.symm ▸ hgood

/-- Actual admissibility of Szabó's exact construction. -/
theorem exactLowerFamily_admissible {n : ℕ} (hn : 1≤n) :
    Erdos272.IsArithInterSet n (exactLowerFamily n) := by
  classical
  let c := (n+1)/2
  let k := (n-1)/4
  have hc : c∈Icc 1 n := by dsimp [c];exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  have hL : 2*k<c := by dsimp [c,k];omega
  have hR : c+2*k≤n := by dsimp [c,k];omega
  let Sm := smallStar n c\removedTriples c k
  let W := addedWindows c k
  have hSmAd : Erdos272.IsArithInterSet n Sm := by
    apply small_star_admissible (c:=c)
    · intro S hS
      exact Finset.mem_powerset.mpr (smallStar_specs hc (Finset.mem_sdiff.mp hS).1).1
    · intro S hS;exact (smallStar_specs hc (Finset.mem_sdiff.mp hS).1).2.1
    · intro S hS;exact (smallStar_specs hc (Finset.mem_sdiff.mp hS).1).2.2
  change Erdos272.IsArithInterSet n (Sm∪W)
  refine ⟨?_,?_⟩
  · intro S hS
    rcases Finset.mem_union.mp hS with hS|hS
    · exact hSmAd.1 hS
    · obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hS
      obtain ⟨hd,hdk⟩ := Finset.mem_Icc.mp (Finset.mem_product.mp hq).1
      exact Finset.mem_powerset.mpr ((window_subset_grid _ _ _).trans
        (grid_in_universe hd (by omega : 2*q.1<c) (by omega : c+2*q.1≤n)))
  · intro S hS T hT hne
    rcases Finset.mem_union.mp hS with hS|hS <;> rcases Finset.mem_union.mp hT with hT|hT
    · exact hSmAd.2 hS hT hne
    · obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hT
      obtain ⟨hd,hdk⟩ := Finset.mem_Icc.mp (Finset.mem_product.mp hq).1
      exact small_window_inter_AP hc hd hdk hL hS
    · obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hS
      obtain ⟨hd,hdk⟩ := Finset.mem_Icc.mp (Finset.mem_product.mp hq).1
      rw [Finset.inter_comm]
      exact small_window_inter_AP hc hd hdk hL hT
    · obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hS
      obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hT
      obtain ⟨hd,hdk⟩ := Finset.mem_Icc.mp (Finset.mem_product.mp hq).1
      obtain ⟨he,hek⟩ := Finset.mem_Icc.mp (Finset.mem_product.mp hr).1
      exact two_windows_inter_AP hd he (by omega) (by omega) q.2 r.2

theorem exact_lower_bound {n : ℕ} (hn : 1≤n) : targetSize n≤Erdos272.maxArithInterCard n := by
  rw [←exactLowerFamily_card hn]
  exact card_le_max (exactLowerFamily_admissible hn)

end Erdos272Eventual
