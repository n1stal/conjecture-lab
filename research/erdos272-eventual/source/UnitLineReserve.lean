/- The unit line has a quadratic surplus in the three exterior widths. -/
module
public import UnitLineGeometry

@[expose] public section
namespace Erdos272Eventual
open Finset Filter Erdos272Prior

/-- A sorted encoding of a two-point natural set, useful for ruling out
    collisions by endpoints. -/
lemma pair_sorted_of_card_two {P : Finset ℕ} (hcard : P.card=2) :
    ∃ u v : ℕ,u<v ∧ P={u,v} := by
  classical
  obtain ⟨x,y,hne,rfl⟩ := Finset.card_eq_two.mp hcard
  rcases lt_or_gt_of_ne hne with hlt|hgt
  · exact ⟨x,y,hlt,rfl⟩
  · exact ⟨y,x,hgt,by rw [Finset.pair_comm]⟩

lemma pair_class_disjoint {U V : Finset (Finset ℕ)} {p q : ℕ→ℕ→Prop}
    (hp : ∀ P∈U,∃ u v,u<v ∧ P={u,v} ∧ p u v)
    (hq : ∀ P∈V,∃ u v,u<v ∧ P={u,v} ∧ q u v)
    (hdis : ∀ u v,u<v→p u v→q u v→False) : Disjoint U V := by
  rw [Finset.disjoint_left]
  intro P hPU hPV
  obtain ⟨u,v,huv,heq,hpr⟩ := hp P hPU
  obtain ⟨x,y,hxy,heq',hqr⟩ := hq P hPV
  have hs := sorted_pair_finset_injective huv hxy (heq.symm.trans heq')
  have h1 := congrArg Prod.fst hs
  have h2 := congrArg Prod.snd hs
  change u=x at h1
  change v=y at h2
  rw [←h1,←h2] at hqr
  exact hdis u v huv hpr hqr

lemma cross_class {n c a b d : ℕ} {J : Finset (Finset ℕ)} (hab : a≤b)
    {P : Finset ℕ} (hP : P∈pairLayer c d (crossMissingPairs n c a b J)) :
    ∃ u v : ℕ,u<v ∧ P={u,v} ∧ (c<u ∧ u<a ∧ b<v) := by
  classical
  obtain ⟨hP',_⟩ := Finset.mem_filter.mp hP
  obtain ⟨_,u,v,hcu,hua,hbv,hvn,heq⟩ := Finset.mem_filter.mp hP'
  exact ⟨u,v,by omega,heq,hcu,hua,hbv⟩

lemma negative_class {c : ℕ} {P : Finset ℕ} (hP : P∈negativeBandLift c) :
    ∃ u v : ℕ,u<v ∧ P={u,v} ∧ v<c := by
  obtain ⟨hcard,hsub,_⟩ := negativeBandLift_spec hP
  obtain ⟨u,v,huv,rfl⟩ := pair_sorted_of_card_two hcard
  have hh := Finset.mem_Icc.mp (hsub (by simp : v∈({u,v}:Finset ℕ)))
  exact ⟨u,v,huv,rfl,by omega⟩

lemma positive_band_class {c a w : ℕ} (ha : 0<a) {P : Finset ℕ}
    (hP : P∈positiveBandLift c a w) :
    ∃ u v : ℕ,u<v ∧ P={u,v} ∧ (c+a≤u ∧ v<c+a+w) := by
  obtain ⟨hcard,hsub,_⟩ := positiveBandLift_spec ha hP
  obtain ⟨u,v,huv,rfl⟩ := pair_sorted_of_card_two hcard
  exact ⟨u,v,huv,rfl,(Finset.mem_Ico.mp (hsub (by simp : u∈({u,v}:Finset ℕ)))).1,
    (Finset.mem_Ico.mp (hsub (by simp : v∈({u,v}:Finset ℕ)))).2⟩

namespace APModels
variable {n c : ℕ} {F : Finset (Finset ℕ)} (M : APModels n c F)

lemma positive_axis_class {d : ℕ} (hd : 0<d) {P : Finset ℕ} (hP : P∈M.positiveAxisLift d) :
    ∃ u v : ℕ,u<v ∧ P={u,v} ∧ (c<u ∧ v≤c+d*M.rightMax d) := by
  obtain ⟨hcard,hsub⟩ := M.positiveAxis_spec hd hP
  obtain ⟨u,v,huv,rfl⟩ := pair_sorted_of_card_two hcard
  have hu := (Finset.mem_Icc.mp (hsub (by simp : u∈({u,v}:Finset ℕ)))).1
  have hv := (Finset.mem_Icc.mp (hsub (by simp : v∈({u,v}:Finset ℕ)))).2
  exact ⟨u,v,huv,rfl,by omega,hv⟩

/-- If there are no unit-step members, all three independent tail pools
    and the cross-charge pool can be reserved simultaneously. -/
lemma empty_unit_line_pools {a b : ℕ} {J : Finset (Finset ℕ)}
    (hc : c∈Icc 1 n) (hca : c<a) (hab : a≤b) (hbn : b≤n)
    (hJL : ∃ T∈J,T⊆Icc a n) (hJR : ∃ T∈J,T⊆Icc (c+1) b) :
    ((pairLayer c 1 (crossMissingPairs n c a b J)).card:ℝ)+
      (goodBandPairs 1 (c-1)).card+
      (goodBandPairs 1 (a-c-1)).card+
      (goodBandPairs (b+1-c) (n-b)).card≤
      (M.linePairs 1∪pairLayer c 1 (missingPairs n c J)).card := by
  classical
  let H := pairLayer c 1 (crossMissingPairs n c a b J)
  let Q := pairLayer c 1 (missingPairs n c J)
  let L := negativeBandLift c
  let U := positiveBandLift c 1 (a-c-1)
  let V := positiveBandLift c (b+1-c) (n-b)
  have hH : H⊆Q := pairLayer_mono crossMissing_subset
  have hJL' : ∃ T∈J,T⊆Icc (c+1) n := by
    obtain ⟨T,hT,hsub⟩ := hJL
    refine ⟨T,hT,?_⟩
    intro x hx
    have hh := Finset.mem_Icc.mp (hsub hx)
    exact Finset.mem_Icc.mpr ⟨by omega,hh.2⟩
  have hL : L⊆Q := low_negative_missing (b:=b) hc hca hJL'
  have hU : U⊆Q := low_positive_missing hca hab hbn hJL
  have hV : V⊆Q := high_positive_missing hca hab hbn hJR
  have hclH : ∀ P∈H,∃ u v,u<v ∧ P={u,v} ∧ (c<u ∧ u<a ∧ b<v) :=
    fun P hP=>cross_class hab hP
  have hclL : ∀ P∈L,∃ u v,u<v ∧ P={u,v} ∧ v<c :=
    fun P hP=>negative_class hP
  have hclU : ∀ P∈U,∃ u v,u<v ∧ P={u,v} ∧ (c+1≤u ∧ v<a) := by
    intro P hP
    obtain ⟨u,v,hlt,heq,hu,hv⟩ := positive_band_class (by decide : 0<(1:ℕ)) hP
    exact ⟨u,v,hlt,heq,hu,by omega⟩
  have hclV : ∀ P∈V,∃ u v,u<v ∧ P={u,v} ∧ b<u := by
    intro P hP
    obtain ⟨u,v,hlt,heq,hu,hv⟩ := positive_band_class (by omega : 0<b+1-c) hP
    exact ⟨u,v,hlt,heq,by omega⟩
  have hHL := pair_class_disjoint hclH hclL (by intro u v huv h1 h2;omega)
  have hHU := pair_class_disjoint hclH hclU (by intro u v huv h1 h2;omega)
  have hHV := pair_class_disjoint hclH hclV (by intro u v huv h1 h2;omega)
  have hLU := pair_class_disjoint hclL hclU (by intro u v huv h1 h2;omega)
  have hLV := pair_class_disjoint hclL hclV (by intro u v huv h1 h2;omega)
  have hUV := pair_class_disjoint hclU hclV (by intro u v huv h1 h2;omega)
  have hsub : H∪L∪U∪V⊆Q := Finset.union_subset
    (Finset.union_subset (Finset.union_subset hH hL) hU) hV
  have hh := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_left.mpr ⟨hHV,hLV⟩,hUV⟩),
    Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hHU,hLU⟩),
    Finset.card_union_of_disjoint hHL] at hh
  have hh' := hh.trans (Finset.card_le_card
    (Finset.subset_union_right : Q⊆M.linePairs 1∪Q))
  dsimp [L,U,V] at hh'
  rw [negativeBandLift_card,positiveBandLift_card,positiveBandLift_card] at hh'
  exact_mod_cast hh'

/-- For the nonempty, non-high-reaching unit line, the actual negative
    primitive axis, positive primitive prefix, mixed cells, high tail, and
    the cross charge form five disjoint pools. -/
lemma narrow_unit_line_pools {a b : ℕ} {J : Finset (Finset ℕ)}
    (hc : c∈Icc 1 n) (hca : c<a) (hab : a≤b) (hbn : b≤n)
    (hsub : ∀ S∈F,S⊆Icc 1 n)
    (hJR : ∃ T∈J,T⊆Icc (c+1) b)
    (hne : (M.cells 1).Nonempty) (hX : M.rightMax 1≤b-c) :
    (pairLayer c 1 (crossMissingPairs n c a b J)).card+
      (axisPairs (c-1)).card+(axisPairs (M.rightMax 1)).card+
      M.mixedGoodLift.card+(goodBandPairs (b+1-c) (n-b)).card≤
      (M.linePairs 1∪pairLayer c 1 (missingPairs n c J)).card := by
  classical
  let H := pairLayer c 1 (crossMissingPairs n c a b J)
  let Q := pairLayer c 1 (missingPairs n c J)
  let P := M.linePairs 1∪Q
  let L := negativeAxisLift c
  let U := M.positiveAxisLift 1
  let G := M.mixedGoodLift
  let V := positiveBandLift c (b+1-c) (n-b)
  have hH : H⊆P := (pairLayer_mono crossMissing_subset).trans Finset.subset_union_right
  have hJR' : ∃ T∈J,T⊆Icc (c+1) n := by
    obtain ⟨T,hT,hst⟩ := hJR
    refine ⟨T,hT,?_⟩
    intro x hx
    have hh := Finset.mem_Icc.mp (hst hx)
    exact Finset.mem_Icc.mpr ⟨hh.1,hh.2.trans hbn⟩
  have hL : L⊆P := (negativeAxisLift_subset c).trans
    ((low_negative_missing (b:=b) hc hca hJR').trans Finset.subset_union_right)
  have hU : U⊆P := (M.positiveAxisLift_subset hne).trans Finset.subset_union_left
  have hG : G⊆P := (M.mixedGoodLift_subset hsub).trans Finset.subset_union_left
  have hV : V⊆P := (high_positive_missing hca hab hbn hJR).trans Finset.subset_union_right
  have hclH : ∀ Y∈H,∃ u v,u<v ∧ Y={u,v} ∧ (c<u ∧ u<a ∧ b<v) :=
    fun Y hY=>cross_class hab hY
  have hclL : ∀ Y∈L,∃ u v,u<v ∧ Y={u,v} ∧ v<c :=
    fun Y hY=>negative_class (negativeAxisLift_subset c hY)
  have hclU : ∀ Y∈U,∃ u v,u<v ∧ Y={u,v} ∧ (c<u ∧ v≤b) := by
    intro Y hY
    obtain ⟨u,v,hlt,heq,hu,hv⟩ := M.positive_axis_class (by decide : 0<(1:ℕ)) hY
    exact ⟨u,v,hlt,heq,hu,by omega⟩
  have hclG : ∀ Y∈G,∃ u v,u<v ∧ Y={u,v} ∧ (u<c ∧ c<v) := by
    intro Y hY
    obtain ⟨u,v,hu0,hu,hv,hvn,heq⟩ := M.mixedGoodLift_spec hsub hY
    exact ⟨u,v,by omega,heq,hu,hv⟩
  have hclV : ∀ Y∈V,∃ u v,u<v ∧ Y={u,v} ∧ b<u := by
    intro Y hY
    obtain ⟨u,v,hlt,heq,hu,hv⟩ := positive_band_class (by omega : 0<b+1-c) hY
    exact ⟨u,v,hlt,heq,by omega⟩
  have hHL := pair_class_disjoint hclH hclL (by intro u v huv h1 h2;omega)
  have hHU := pair_class_disjoint hclH hclU (by intro u v huv h1 h2;omega)
  have hHG := pair_class_disjoint hclH hclG (by intro u v huv h1 h2;omega)
  have hHV := pair_class_disjoint hclH hclV (by intro u v huv h1 h2;omega)
  have hLU := pair_class_disjoint hclL hclU (by intro u v huv h1 h2;omega)
  have hLG := pair_class_disjoint hclL hclG (by intro u v huv h1 h2;omega)
  have hLV := pair_class_disjoint hclL hclV (by intro u v huv h1 h2;omega)
  have hUG := pair_class_disjoint hclU hclG (by intro u v huv h1 h2;omega)
  have hUV := pair_class_disjoint hclU hclV (by intro u v huv h1 h2;omega)
  have hGV := pair_class_disjoint hclG hclV (by intro u v huv h1 h2;omega)
  have htotal : H∪L∪U∪G∪V⊆P := Finset.union_subset
    (Finset.union_subset (Finset.union_subset (Finset.union_subset hH hL) hU) hG) hV
  have hh := Finset.card_le_card htotal
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr ⟨hHV,hLV⟩,hUV⟩,hGV⟩),
    Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_left.mpr ⟨hHG,hLG⟩,hUG⟩),
    Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hHU,hLU⟩),
    Finset.card_union_of_disjoint hHL] at hh
  dsimp [L,U,V] at hh
  rw [negativeAxisLift_card,M.positiveAxisLift_card (by decide : 0<(1:ℕ)),positiveBandLift_card] at hh
  exact hh

end APModels

/-- Absolute quadratic absorption of every lower-order polylogarithm.
    Crucially the constant is independent of n, c, a, b and of the family. -/
lemma polylog_absorber (β γ : ℝ) (hβ : 0≤β) (hγ : 0<γ) (k : ℕ) :
    ∃ C : ℝ,0≤C ∧ ∀ s : ℕ,
      β*((s:ℝ)+1)*((Nat.log 2 (2*s+2):ℝ)+1)^k ≤ γ*(s:ℝ)^2+C := by
  classical
  obtain ⟨K,hK⟩ := exists_nat_ge (8*β/γ)
  have hK' : 8*β≤γ*(K:ℝ) := by
    have hh := (div_le_iff₀ hγ).mp hK
    nlinarith
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp (eventually_const_mul_natLog_pow_le K k)
  let N' := max 1 N
  let C := β*((N':ℝ)+1)*((Nat.log 2 (2*N'+2):ℝ)+1)^k
  refine ⟨C,by positivity,?_⟩
  intro s
  by_cases hs : N'≤s
  · have hss : 1≤s := (le_max_left _ _).trans hs
    have hlarge : N≤2*s+2 := by dsimp [N'] at hs;omega
    have hh := hN _ hlarge
    have hhR : (K:ℝ)*((Nat.log 2 (2*s+2):ℝ)+1)^k≤2*(s:ℝ)+2 := by
      exact_mod_cast hh
    have hp : 0≤((Nat.log 2 (2*s+2):ℝ)+1)^k := by positivity
    have hm := mul_le_mul_of_nonneg_right hK' hp
    have hm' := mul_le_mul_of_nonneg_left hhR hγ.le
    have h1 : 8*β*((Nat.log 2 (2*s+2):ℝ)+1)^k≤γ*(2*(s:ℝ)+2) := by
      nlinarith only [hm,hm']
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0≤(s:ℝ)+1 by positivity)
    have hsr : (1:ℝ)≤s := by exact_mod_cast hss
    have hsq : ((s:ℝ)+1)^2≤4*(s:ℝ)^2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hsr) (show 0≤3*(s:ℝ)+1 by positivity)]
    have hsq' := mul_le_mul_of_nonneg_left hsq hγ.le
    have hC : 0≤C := by positivity
    nlinarith only [h2,hsq',hC]
  · have hsm : s≤N' := by omega
    have hlogs : Nat.log 2 (2*s+2)≤Nat.log 2 (2*N'+2) := Nat.log_mono_right (by omega)
    have hh : β*((s:ℝ)+1)*((Nat.log 2 (2*s+2):ℝ)+1)^k≤C := by
      dsimp [C]
      gcongr <;> exact_mod_cast hsm <|> exact_mod_cast hlogs
    linarith only [hh,mul_nonneg hγ.le (sq_nonneg (s:ℝ))]

lemma harmonic_absorber (γ : ℝ) (hγ : 0<γ) :
    ∃ C : ℝ,0≤C ∧ ∀ s : ℕ,
      (s:ℝ)*reciprocalSum s+2*s+1≤γ*(s:ℝ)^2+C := by
  obtain ⟨C,hC,h⟩ := polylog_absorber 6 γ (by norm_num) hγ 1
  refine ⟨C,hC,?_⟩
  intro s
  have hh := reciprocalSum_le_natLog s
  have hlog : Nat.log 2 s≤Nat.log 2 (2*s+2) := Nat.log_mono_right (by omega)
  have hlogR : (Nat.log 2 s:ℝ)≤Nat.log 2 (2*s+2) := by exact_mod_cast hlog
  have hm := mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) s)
  have hm' := mul_le_mul_of_nonneg_left hlogR (Nat.cast_nonneg (α:=ℝ) s)
  have hp := h s
  simp only [pow_one] at hp
  nlinarith only [hm,hm',hp,Nat.cast_nonneg (α:=ℝ) s,
    Nat.cast_nonneg (α:=ℝ) (Nat.log 2 (2*s+2))]

namespace APModels
variable {n c : ℕ} {F : Finset (Finset ℕ)} (M : APModels n c F)

/-- Uniform unit-line reserve. One absolute constant works for every
    family, regardless of the translated high exterior band. -/
theorem unit_line_reserve :
    ∃ C : ℝ,0≤C ∧
      ∀ {n c a b : ℕ} {F G J : Finset (Finset ℕ)} (M : APModels n c F),
      c∈Icc 1 n → c<a → a≤b → b≤n →
      200*max 1 (exteriorWidth n c a b)≤n →
      (∀ S∈F,S⊆Icc 1 n) → (∀ T∈J,Icc a b⊆T) →
      Erdos272.IsArithInterSet n G → F⊆G → J⊆G →
      (∃ T∈J,T⊆Icc a n) → (∃ T∈J,T⊆Icc (c+1) b) →
      ((M.linePairs 1∪pairLayer c 1 (missingPairs n c J)).card:ℝ)-
        (pairLayer c 1 (crossMissingPairs n c a b J)).card-
        (M.lineMembers 1).card ≥
          (exteriorWidth n c a b:ℝ)^2/1000-C := by
  classical
  obtain ⟨C₀,hC₀,habs⟩ := harmonic_absorber (1/1000) (by norm_num)
  let C := 3*C₀+1000
  refine ⟨C,by positivity,?_⟩
  intro n c a b F G J M hc hca hab hbn hsize hsub hcore hG hFG hJG hJL hJR
  let L := c-1
  let A := a-c-1
  let B := n-b
  let X := M.rightMax 1
  let s := exteriorWidth n c a b
  let Q := (M.linePairs 1∪pairLayer c 1 (missingPairs n c J)).card
  let H := (pairLayer c 1 (crossMissingPairs n c a b J)).card
  let D := (M.lineMembers 1).card
  have hs : (s:ℝ)=(L:ℝ)+A+B := by simp [s,exteriorWidth,L,A,B]
  have hsq : (s:ℝ)^2≤3*((L:ℝ)^2+(A:ℝ)^2+(B:ℝ)^2) := by
    rw [hs]
    nlinarith [sq_nonneg ((L:ℝ)-A),sq_nonneg ((A:ℝ)-B),sq_nonneg ((L:ℝ)-B)]
  by_cases hne : (M.cells 1).Nonempty
  · by_cases hwide : b+1-c≤X
    · have hsn : n-s≤X := by unfold s exteriorWidth;omega
      have hw := M.wide_line_reserve hc hca hab hbn (by decide : 0<(1:ℕ))
        (by omega) (by simpa using hsn) hsize hsub hcore
      have hsX : s≤X := by have hsz : 200*max 1 s≤n:=hsize;omega
      have hsXsq := (sq_le_sq₀ (Nat.cast_nonneg s) (Nat.cast_nonneg X)).mpr
        (by exact_mod_cast hsX : (s:ℝ)≤X)
      have hhC : 0≤C := by positivity
      change (Q:ℝ)-H-D≥(s:ℝ)^2/1000-C
      nlinarith only [hw,hsXsq,hhC,sq_nonneg (X:ℝ)]
    · have hX : X≤b-c := by omega
      have hreach := M.unit_cell_reaches hca hab hG hFG hJG hJL
      obtain ⟨p,hp,hmax⟩ := M.cell_attains_right hne
      have hAX : A≤X := by
        have hh := hreach p hp
        change p.val.2=X at hmax
        dsimp [A]
        omega
      have hpool := M.narrow_unit_line_pools hc hca hab hbn hsub hJR hne hX
      have hdemand := M.unit_demand_bound hca hreach hsub
      have hn := core_line_numeric_reserve (B:=B) hpool hdemand
      have hband := shifted_coprime_pair_lower
        (a:=b+1-c) (w:=B) (by omega : 0<b+1-c)
      have hB := habs B
      have hAXsq := (sq_le_sq₀ (Nat.cast_nonneg A) (Nat.cast_nonneg X)).mpr
        (by exact_mod_cast hAX : (A:ℝ)≤X)
      have hxlin : (X:ℝ)≤(X:ℝ)^2/144+36 := by
        nlinarith [sq_nonneg ((X:ℝ)-72)]
      change (Q:ℝ)-H-D≥(s:ℝ)^2/1000-C
      dsimp [C]
      nlinarith only [hn,hband,hB,hAXsq,hxlin,hsq,hC₀,
        sq_nonneg (L:ℝ),sq_nonneg (A:ℝ),sq_nonneg (B:ℝ),sq_nonneg (X:ℝ)]
  · have hce := Finset.not_nonempty_iff_eq_empty.mp hne
    have hD : D=0 := by dsimp [D];rw [←M.cells_card,hce];simp
    have hp := M.empty_unit_line_pools hc hca hab hbn hJL hJR
    have hL := shifted_coprime_pair_lower (a:=1) (w:=L) (by decide)
    have hA := shifted_coprime_pair_lower (a:=1) (w:=A) (by decide)
    have hB := shifted_coprime_pair_lower (a:=b+1-c) (w:=B) (by omega)
    have hLa := habs L
    have hAa := habs A
    have hBa := habs B
    change (Q:ℝ)-H-D≥(s:ℝ)^2/1000-C
    rw [hD]
    dsimp [C]
    nlinarith only [hp,hL,hA,hB,hLa,hAa,hBa,hsq,sq_nonneg (L:ℝ),
      sq_nonneg (A:ℝ),sq_nonneg (B:ℝ)]

end APModels
end Erdos272Eventual
