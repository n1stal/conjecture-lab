/- The unit-step geometric pools. -/
module
public import CoreLineReserve

@[expose] public section
namespace Erdos272Eventual
open Finset Erdos272Prior

/-- Pushing positive relative coordinates into an exterior band. -/
noncomputable def positiveBandLift (c a w : ℕ) : Finset (Finset ℕ) :=
  (goodBandPairs a w).image (fun Q=>Q.image (fun x=>c+x))

/-- Pushing negative relative coordinates into the left exterior. -/
noncomputable def negativeBandLift (c : ℕ) : Finset (Finset ℕ) :=
  (goodBandPairs 1 (c-1)).image (fun Q=>Q.image (fun x=>c-x))

lemma positiveBandLift_card (c a w : ℕ) :
    (positiveBandLift c a w).card=(goodBandPairs a w).card := by
  classical
  unfold positiveBandLift
  apply Finset.card_image_of_injective
  intro S T heq
  change S.image (fun x=>c+x)=T.image (fun x=>c+x) at heq
  ext x
  constructor <;> intro hx
  · have h : c+x∈S.image (fun y=>c+y) := Finset.mem_image.mpr ⟨x,hx,rfl⟩
    rw [heq] at h
    obtain ⟨y,hy,hyx⟩ := Finset.mem_image.mp h
    have he : y=x := by omega
    exact he ▸ hy
  · have h : c+x∈T.image (fun y=>c+y) := Finset.mem_image.mpr ⟨x,hx,rfl⟩
    rw [←heq] at h
    obtain ⟨y,hy,hyx⟩ := Finset.mem_image.mp h
    have he : y=x := by omega
    exact he ▸ hy

lemma goodBandPair_sorted {a w : ℕ} {Q : Finset ℕ} (hQ : Q∈goodBandPairs a w) :
    ∃ x y : ℕ,x<y ∧ Q={x,y} ∧ a≤x ∧ y<a+w ∧ x.Coprime y := by
  classical
  obtain ⟨hpair,hcop⟩ := Finset.mem_filter.mp hQ
  obtain ⟨hsub,hcard⟩ := Finset.mem_powersetCard.mp hpair
  obtain ⟨x,y,rfl,hxy⟩ := hcop
  have hx := Finset.mem_Ico.mp (hsub (by simp : x∈({x,y}:Finset ℕ)))
  have hy := Finset.mem_Ico.mp (hsub (by simp : y∈({x,y}:Finset ℕ)))
  have hne : x≠y := by
    intro he
    simp [he] at hcard
  rcases lt_or_gt_of_ne hne with hlt|hgt
  · exact ⟨x,y,hlt,rfl,hx.1,hy.2,hxy⟩
  · exact ⟨y,x,hgt,by rw [Finset.pair_comm],hy.1,hx.2,hxy.symm⟩

lemma positiveBandLift_spec {c a w : ℕ} (ha : 0<a) {P : Finset ℕ}
    (hP : P∈positiveBandLift c a w) :
    P.card=2 ∧ P⊆Ico (c+a) (c+a+w) ∧ PairStep c 1 P := by
  classical
  obtain ⟨Q,hQ,rfl⟩ := Finset.mem_image.mp hP
  obtain ⟨x,y,hxy,rfl,hax,hyw,hcop⟩ := goodBandPair_sorted hQ
  simp only [Finset.image_insert,Finset.image_singleton]
  have hlt : c+x<c+y := by omega
  refine ⟨?_,?_,⟨c+x,c+y,hlt,rfl,?_⟩⟩
  · change ({c+x,c+y}:Finset ℕ).card=2
    have hn : c+x∉({c+y}:Finset ℕ) := by simpa only [Finset.mem_singleton] using hlt.ne
    rw [Finset.card_insert_of_notMem hn,Finset.card_singleton]
  · intro z hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl <;> apply Finset.mem_Ico.mpr <;> omega
  · simpa [Int.natAbs_natCast,Int.gcd] using hcop

lemma negativeBandLift_card (c : ℕ) :
    (negativeBandLift c).card=(goodBandPairs 1 (c-1)).card := by
  classical
  unfold negativeBandLift
  apply Finset.card_image_of_injOn
  intro S hS T hT heq
  change S.image (fun x=>c-x)=T.image (fun x=>c-x) at heq
  have hS' := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).1
  have hT' := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT).1).1
  ext x
  constructor <;> intro hx
  · have h : c-x∈S.image (fun y=>c-y) := Finset.mem_image.mpr ⟨x,hx,rfl⟩
    rw [heq] at h
    obtain ⟨y,hy,hyx⟩ := Finset.mem_image.mp h
    have hx' := Finset.mem_Ico.mp (hS' hx)
    have hy' := Finset.mem_Ico.mp (hT' hy)
    have he : y=x := by unfold band at hS' hT';omega
    exact he ▸ hy
  · have h : c-x∈T.image (fun y=>c-y) := Finset.mem_image.mpr ⟨x,hx,rfl⟩
    rw [←heq] at h
    obtain ⟨y,hy,hyx⟩ := Finset.mem_image.mp h
    have hx' := Finset.mem_Ico.mp (hT' hx)
    have hy' := Finset.mem_Ico.mp (hS' hy)
    have he : y=x := by unfold band at hS' hT';omega
    exact he ▸ hy

lemma negativeBandLift_spec {c : ℕ} {P : Finset ℕ} (hP : P∈negativeBandLift c) :
    P.card=2 ∧ P⊆Icc 1 (c-1) ∧ PairStep c 1 P := by
  classical
  obtain ⟨Q,hQ,rfl⟩ := Finset.mem_image.mp hP
  obtain ⟨x,y,hxy,rfl,hx,hy,hcop⟩ := goodBandPair_sorted hQ
  simp only [Finset.image_insert,Finset.image_singleton]
  have hlt : c-y<c-x := by omega
  refine ⟨by simp [hlt.ne.symm],?_,⟨c-y,c-x,hlt,by rw [Finset.pair_comm],?_⟩⟩
  · intro z hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl <;> apply Finset.mem_Icc.mpr <;> omega
  · have h1 : (((c-y:ℕ):ℤ)-c).natAbs=y := by omega
    have h2 : (((c-x:ℕ):ℤ)-c).natAbs=x := by omega
    change Nat.gcd _ _=1
    rw [h1,h2,Nat.gcd_comm]
    exact hcop

/-- A layer-one pair contained in a region omitted by a genuine avoider. -/
lemma pair_mem_missing_unit {n c : ℕ} {J : Finset (Finset ℕ)} {P : Finset ℕ}
    (hcard : P.card=2) (hsub : P⊆(Icc 1 n).erase c) (hstep : PairStep c 1 P)
    (hex : ∃ T∈J,Disjoint P T) : P∈pairLayer c 1 (missingPairs n c J) := by
  classical
  exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
    ⟨Finset.mem_powersetCard.mpr ⟨hsub,hcard⟩,hex⟩,hstep⟩

lemma low_negative_missing {n c a b : ℕ} {J : Finset (Finset ℕ)}
    (hc : c∈Icc 1 n) (hca : c<a)
    (hJ : ∃ T∈J, T⊆Icc (c+1) n) :
    negativeBandLift c ⊆pairLayer c 1 (missingPairs n c J) := by
  intro P hP
  obtain ⟨hcard,hsub,hstep⟩ := negativeBandLift_spec hP
  obtain ⟨T,hT,hTr⟩ := hJ
  refine pair_mem_missing_unit hcard ?_ hstep ?_
  · intro x hx
    have hh := Finset.mem_Icc.mp (hsub hx)
    exact Finset.mem_erase.mpr ⟨by omega,Finset.mem_Icc.mpr
      ⟨hh.1,by have := (Finset.mem_Icc.mp hc).2;omega⟩⟩
  · refine ⟨T,hT,?_⟩
    rw [Finset.disjoint_left]
    intro x hx hxT
    have hh := Finset.mem_Icc.mp (hsub hx)
    have hh' := Finset.mem_Icc.mp (hTr hxT)
    omega

lemma low_positive_missing {n c a b : ℕ} {J : Finset (Finset ℕ)}
    (hca : c<a) (hab : a≤b) (hbn : b≤n)
    (hJ : ∃ T∈J,T⊆Icc a n) :
    positiveBandLift c 1 (a-c-1)⊆pairLayer c 1 (missingPairs n c J) := by
  intro P hP
  obtain ⟨hcard,hsub,hstep⟩ := positiveBandLift_spec (by decide : 0<(1:ℕ)) hP
  obtain ⟨T,hT,hTr⟩ := hJ
  refine pair_mem_missing_unit hcard ?_ hstep ?_
  · intro x hx
    have hh := Finset.mem_Ico.mp (hsub hx)
    exact Finset.mem_erase.mpr ⟨by omega,Finset.mem_Icc.mpr ⟨by omega,by omega⟩⟩
  · refine ⟨T,hT,?_⟩
    rw [Finset.disjoint_left]
    intro x hx hxT
    have hh := Finset.mem_Ico.mp (hsub hx)
    have hh' := Finset.mem_Icc.mp (hTr hxT)
    omega

lemma high_positive_missing {n c a b : ℕ} {J : Finset (Finset ℕ)}
    (hca : c<a) (hab : a≤b) (hbn : b≤n)
    (hJ : ∃ T∈J,T⊆Icc (c+1) b) :
    positiveBandLift c (b+1-c) (n-b)⊆pairLayer c 1 (missingPairs n c J) := by
  intro P hP
  obtain ⟨hcard,hsub,hstep⟩ := positiveBandLift_spec (by omega : 0<b+1-c) hP
  obtain ⟨T,hT,hTr⟩ := hJ
  refine pair_mem_missing_unit hcard ?_ hstep ?_
  · intro x hx
    have hh := Finset.mem_Ico.mp (hsub hx)
    exact Finset.mem_erase.mpr ⟨by omega,Finset.mem_Icc.mpr ⟨by omega,by omega⟩⟩
  · refine ⟨T,hT,?_⟩
    rw [Finset.disjoint_left]
    intro x hx hxT
    have hh := Finset.mem_Ico.mp (hsub hx)
    have hh' := Finset.mem_Icc.mp (hTr hxT)
    omega

/-- The negative axis pool used by the two-sided primitive accounting is
    a subset of the actual omitted-band primitive pool. -/
noncomputable def negativeAxisLift (c : ℕ) : Finset (Finset ℕ) :=
  (axisPairs (c-1)).image (fun q=>({c-q.2,c-q.1}:Finset ℕ))

lemma negativeAxisLift_card (c : ℕ) :
    (negativeAxisLift c).card=(axisPairs (c-1)).card := by
  classical
  unfold negativeAxisLift
  apply Finset.card_image_of_injOn
  intro p hp q hq heq
  have hp' := mem_axisPairs.mp hp
  have hq' := mem_axisPairs.mp hq
  have he := sorted_pair_finset_injective
    (by omega : c-p.2<c-p.1) (by omega : c-q.2<c-q.1) heq
  apply Prod.ext
  · have hh := congrArg Prod.snd he;omega
  · have hh := congrArg Prod.fst he;omega

lemma negativeAxisLift_subset (c : ℕ) : negativeAxisLift c⊆negativeBandLift c := by
  classical
  intro P hP
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hP
  have hh := mem_axisPairs.mp hp
  apply Finset.mem_image.mpr
  refine ⟨{p.1,p.2},?_,by simp [Finset.pair_comm]⟩
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_powersetCard.mpr ⟨?_,by simp [hh.2.1.ne]⟩,⟨p.1,p.2,rfl,hh.2.2.2.2⟩⟩
  intro x hx
  simp only [Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with rfl|rfl <;> apply Finset.mem_Ico.mpr <;> omega

/-- A convenient exact disjoint-union counting helper. -/
lemma disjoint_pools_card_le {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    {I : Finset ι} {W : ι→Finset α} {P : Finset α}
    (hsub : ∀ i∈I,W i⊆P)
    (hdis : ∀ i∈I,∀ j∈I,i≠j→Disjoint (W i) (W j)) :
    ∑ i∈I,(W i).card≤P.card := by
  have hh : I.biUnion W⊆P := by
    intro x hx
    obtain ⟨i,hi,hxi⟩ := Finset.mem_biUnion.mp hx
    exact hsub i hi hxi
  have hc := Finset.card_le_card hh
  rw [Finset.card_biUnion hdis] at hc
  exact hc

namespace APModels
variable {n c : ℕ} {F : Finset (Finset ℕ)} (M : APModels n c F)

lemma positiveAxis_spec {d : ℕ} (hd : 0<d) {P : Finset ℕ} (hP : P∈M.positiveAxisLift d) :
    P.card=2 ∧ P⊆Icc (c+1) (c+d*M.rightMax d) := by
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hP
  have hh := mem_axisPairs.mp hp
  have hlt : c+d*p.1<c+d*p.2 := Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hh.2.1 hd) c
  refine ⟨?_,?_⟩
  · change ({c+d*p.1,c+d*p.2}:Finset ℕ).card=2
    have hn : c+d*p.1∉({c+d*p.2}:Finset ℕ) := by
      simpa only [Finset.mem_singleton] using hlt.ne
    rw [Finset.card_insert_of_notMem hn,Finset.card_singleton]
  · intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    have hp1 : 1≤d*p.1 := Nat.mul_pos hd hh.1
    have hp2 : 1≤d*p.2 := Nat.mul_pos hd (by omega)
    have hu1 := Nat.mul_le_mul_left d (hh.2.1.le.trans hh.2.2.2.1)
    have hu2 := Nat.mul_le_mul_left d hh.2.2.2.1
    rcases hx with rfl|rfl <;> exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩

/-- Actual coprime mixed cells and their killed pair image at d=1. -/
noncomputable def mixedGoodCells : Finset ProgressionCell :=
  (M.cells 1).filter (fun p=>p.val.1.Coprime p.val.2)

noncomputable def mixedGoodLift : Finset (Finset ℕ) :=
  M.mixedGoodCells.image (fun p=>({c-p.val.1,c+p.val.2}:Finset ℕ))

lemma mixedGoodLift_spec (hsub : ∀ S∈F,S⊆Icc 1 n) {P : Finset ℕ}
    (hP : P∈M.mixedGoodLift) :
    ∃ u v : ℕ,1≤u ∧ u<c ∧ c<v ∧ v≤n ∧ P={u,v} := by
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hP
  obtain ⟨hpc,hcop⟩ := Finset.mem_filter.mp hp
  have hpos := coprime_cell_positive hcop
  have hm := M.maxima_sharp hsub (by decide : 0<(1:ℕ))
  have hb := M.cell_bounds 1 p hpc
  simp only [Nat.div_one] at hm
  exact ⟨c-p.val.1,c+p.val.2,by omega,by omega,by omega,by omega,rfl⟩

lemma mixedGoodLift_subset (hsub : ∀ S∈F,S⊆Icc 1 n) :
    M.mixedGoodLift⊆M.linePairs 1 := by
  intro P hP
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hP
  obtain ⟨hpc,hcop⟩ := Finset.mem_filter.mp hp
  have hbad := primitiveBadPair_mixed hcop
  have hpool := (primitivePool_mem_iff (M.cell_bounds 1)).mpr ⟨p,hpc,hbad⟩
  obtain ⟨S,hS,heq⟩ := M.mem_cells_iff.mp hpc
  have hmodel : IsCenteredModel c 1 p S.val := by simpa only [hS,heq] using M.model S
  have hbounds := centered_model_sharp_bounds (by decide : 0<(1:ℕ)) hmodel (hsub S.val S.property)
  have hleft : p.val.1≤c := by simp at hbounds;omega
  apply Finset.mem_image.mpr
  refine ⟨(-(p.val.1:ℤ),(p.val.2:ℤ)),hpool,?_⟩
  change ({((c:ℤ)+1*-(p.val.1:ℤ)).toNat,((c:ℤ)+1*(p.val.2:ℤ)).toNat}:Finset ℕ) =
    {c-p.val.1,c+p.val.2}
  rw [one_mul,one_mul,←sub_eq_add_neg,←Nat.cast_sub hleft,←Nat.cast_add,
    Int.toNat_natCast,Int.toNat_natCast]

lemma mixedGoodLift_card (hsub : ∀ S∈F,S⊆Icc 1 n) :
    M.mixedGoodLift.card=M.mixedGoodCells.card := by
  classical
  unfold mixedGoodLift
  apply Finset.card_image_of_injOn
  intro p hp q hq heq
  have hp' := Finset.mem_filter.mp hp
  have hq' := Finset.mem_filter.mp hq
  have hp0 := coprime_cell_positive hp'.2
  have hq0 := coprime_cell_positive hq'.2
  have hpB := M.cell_bounds 1 p hp'.1
  have hqB := M.cell_bounds 1 q hq'.1
  have hmax := M.maxima_sharp hsub (by decide : 0<(1:ℕ))
  simp only [Nat.div_one] at hmax
  have hs := sorted_pair_finset_injective
    (by omega : c-p.val.1<c+p.val.2) (by omega : c-q.val.1<c+q.val.2) heq
  apply Subtype.ext
  apply Prod.ext
  · have hh : c-p.val.1=c-q.val.1 := congrArg Prod.fst hs
    omega
  · have hh : c+p.val.2=c+q.val.2 := congrArg Prod.snd hs
    omega

/-- Every centered interval meets the maximum-start avoider, so its
    positive extent reaches the low exterior boundary. -/
lemma unit_cell_reaches {a b : ℕ} {G J : Finset (Finset ℕ)}
    (hca : c<a) (hab : a≤b)
    (hG : Erdos272.IsArithInterSet n G) (hFG : F⊆G) (hJG : J⊆G)
    (hmax : ∃ T∈J,T⊆Icc a n) :
    ∀ p∈M.cells 1,a-c≤p.val.2 := by
  intro p hp
  obtain ⟨S,hS,heq⟩ := M.mem_cells_iff.mp hp
  obtain ⟨T,hT,hTa⟩ := hmax
  have hmodel : IsCenteredModel c 1 p S.val := by simpa only [hS,heq] using M.model S
  have hc : c∈S.val := by
    have h0 : (0:ℤ)∈Icc (-(p.val.1:ℤ)) (p.val.2:ℤ) :=
      Finset.mem_Icc.mpr ⟨neg_nonpos.mpr (by positivity),by positivity⟩
    simpa using (centered_point_mem hmodel h0).1
  have hne : S.val≠T := by
    intro h
    have := Finset.mem_Icc.mp (hTa (h ▸ hc))
    omega
  obtain ⟨x,hx⟩ := arithInter_nonempty hG (hFG S.property) (hJG hT) hne
  obtain ⟨hxS,hxT⟩ := Finset.mem_inter.mp hx
  have hxlower := (Finset.mem_Icc.mp (hTa hxT)).1
  have hxim : (x:ℤ)∈S.val.image (fun t : ℕ=>(t:ℤ)) :=
    Finset.mem_image.mpr ⟨x,hxS,rfl⟩
  rw [hmodel] at hxim
  obtain ⟨z,hz,hzEq⟩ := Finset.mem_image.mp hxim
  have hzB := (Finset.mem_Icc.mp hz).2
  simp only [Nat.cast_one,one_mul] at hzEq
  omega

lemma unit_demand_bound {a : ℕ} (hca : c<a)
    (hreach : ∀ p∈M.cells 1,a-c≤p.val.2)
    (hsub : ∀ S∈F,S⊆Icc 1 n) :
    (M.lineMembers 1).card≤M.mixedGoodLift.card+
      (noncoprimeRect (c-1) (M.rightMax 1)).card+M.rightMax 1+1 := by
  classical
  rw [←M.cells_card 1,M.mixedGoodLift_card hsub]
  let C := M.cells 1
  let A := C.filter (fun p=>p.val.1=0)
  let B := C.filter (fun p=>0<p.val.1 ∧ ¬p.val.1.Coprime p.val.2)
  have hcover : C⊆M.mixedGoodCells∪A∪B := by
    intro p hp
    by_cases hcop : p.val.1.Coprime p.val.2
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨hp,hcop⟩))
    by_cases h0 : p.val.1=0
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨hp,h0⟩))
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp,by omega,hcop⟩)
  have hA : A.card≤M.rightMax 1+1 := by
    have hh : A.card≤(Icc 0 (M.rightMax 1)).card := by
      apply Finset.card_le_card_of_injOn (fun p : ProgressionCell=>p.val.2)
      · intro p hp
        exact Finset.mem_Icc.mpr ⟨by omega,(M.cell_bounds 1 p (Finset.mem_filter.mp hp).1).2⟩
      · intro p hp q hq heq
        have h1 : p.val.1=0 := (Finset.mem_filter.mp hp).2
        have h2 : q.val.1=0 := (Finset.mem_filter.mp hq).2
        exact Subtype.ext (Prod.ext (h1.trans h2.symm) heq)
    simpa [Nat.card_Icc] using hh
  have hB : B.card≤(noncoprimeRect (c-1) (M.rightMax 1)).card := by
    apply Finset.card_le_card_of_injOn (fun p : ProgressionCell=>p.val)
    · intro p hp
      obtain ⟨hpC,hp1,hcop⟩ := Finset.mem_filter.mp hp
      have hmax := M.maxima_sharp hsub (by decide : 0<(1:ℕ))
      have hm := M.cell_bounds 1 p hpC
      have hr := hreach p hpC
      simp only [Nat.div_one] at hmax
      change p.val ∈ noncoprimeRect (c-1) (M.rightMax 1)
      exact mem_noncoprimeRect.mpr ⟨⟨Nat.succ_le_of_lt hp1,hm.1.trans hmax.1⟩,
        ⟨by omega,hm.2⟩,hcop⟩
    · intro p hp q hq heq
      exact Subtype.ext heq
  have hh := Finset.card_le_card hcover
  have h1 := Finset.card_union_le (M.mixedGoodCells∪A) B
  have h2 := Finset.card_union_le M.mixedGoodCells A
  change C.card≤_
  omega

end APModels

end Erdos272Eventual
