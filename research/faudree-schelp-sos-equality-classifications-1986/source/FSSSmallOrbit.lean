module
public import FSSSmallExpansion
public import FSSSelectors

@[expose] public section
namespace FSS1986
open Finset
open scoped Classical

/-- Coordinates on which at least two words of the family disagree. -/
noncomputable def variedCoords {l : ℕ} (A : Finset (Fin l→Bool)) : Finset (Fin l) :=
  Finset.univ.filter (fun i=>∃x∈A,∃y∈A,x i≠y i)

lemma mem_variedCoords {l : ℕ} {A : Finset (Fin l→Bool)} {i : Fin l} :
    i∈variedCoords A ↔ ∃x∈A,∃y∈A,x i≠y i := by simp [variedCoords]

lemma constant_of_not_varied {l : ℕ} {A : Finset (Fin l→Bool)} {i : Fin l}
    (hi : i∉variedCoords A) {x y : Fin l→Bool} (hx:x∈A) (hy:y∈A) : x i=y i := by
  by_contra h
  exact hi (mem_variedCoords.mpr ⟨x,hx,y,hy,h⟩)

/-- A binary projection varying on both coordinates has a complementary pair. -/
lemma varied_pair {l : ℕ} {A : Finset (Fin l→Bool)} {i j : Fin l}
    (hi : i∈variedCoords A) (hj : j∈variedCoords A) :
    ∃x∈A,∃y∈A,x i≠y i ∧ x j≠y j := by
  obtain ⟨x,hx,y,hy,hxy⟩ := mem_variedCoords.mp hi
  by_cases h : x j=y j
  · obtain ⟨a,ha,b,hb,hab⟩ := mem_variedCoords.mp hj
    have hz : ∃z∈A,z j≠x j := by
      by_cases hax : a j=x j
      · exact ⟨b,hb,fun hbx=>hab (hax.trans hbx.symm)⟩
      · exact ⟨a,ha,hax⟩
    obtain ⟨z,hz,hzj⟩ := hz
    by_cases hzi : z i=x i
    · exact ⟨z,hz,y,hy,fun hzy=>hxy (hzi.symm.trans hzy),
        fun hzy=>hzj (hzy.trans h.symm)⟩
    · exact ⟨z,hz,x,hx,hzi,hzj⟩
  · exact ⟨x,hx,y,hy,hxy,h⟩

/-- In the short quotient, varied positions cannot have the forbidden cyclic separation. -/
lemma varied_no_far {l k : ℕ} (hkl:k≤l) {A : Finset (Fin l→Bool)} (hA:CubeAgree k A)
    {i j : Fin l} (hi:i∈variedCoords A) (hj:j∈variedCoords A)
    (hlo:l-k≤cycDist i j) (hhi:cycDist i j≤k) : False := by
  obtain ⟨x,hx,y,hy,hxi,hxj⟩ := varied_pair hi hj
  obtain ⟨s,hs⟩ := hA x hx y hy
  have hui : i∈univ \ run s k := Finset.mem_sdiff.mpr
    ⟨Finset.mem_univ _,fun hm=>hxi (hs i hm)⟩
  have huj : j∈univ \ run s k := Finset.mem_sdiff.mpr
    ⟨Finset.mem_univ _,fun hm=>hxj (hs j hm)⟩
  rw [run_compl s hkl] at hui huj
  obtain ⟨a,ha,hai⟩ := mem_run.mp hui
  obtain ⟨b,hb,hbj⟩ := mem_run.mp huj
  have hd := cycDist_rot (cyc s k) (show a<l from by omega) (show b<l from by omega)
  rw [hai,hbj] at hd
  rw [hd] at hlo hhi
  split_ifs at hlo hhi <;> omega

lemma varied_spread_le {l k : ℕ} (hkl:k≤l) (hr:0<l-k)
    {A : Finset (Fin l→Bool)} (hA:CubeAgree k A) (hs:l-k<k) :
    (variedCoords A).card+(spreadSet (variedCoords A) (k-(l-k))).card≤l := by
  classical
  let U := variedCoords A
  let r := l-k
  let d := k-r
  let R := turnSet (spreadSet U d) r
  have hdis : Disjoint U R := by
    apply Finset.disjoint_left.mpr
    intro x hx hxr
    obtain ⟨z,hz,hzx⟩ := mem_turnSet.mp hxr
    obtain ⟨u,hu,a,ha,huz⟩ := mem_spreadSet.mp hz
    have he : cyc u (a+r)=x := by rw [←cyc_add,huz,hzx]
    have hlt : a+r<l := by dsimp [r,d] at *; omega
    have hdist : cycDist u x=a+r := by rw [←he,cycDist_cyc u hlt]
    exact varied_no_far hkl hA hu hx (by rw [hdist]; dsimp [r]; omega)
      (by rw [hdist]; dsimp [r,d] at *; omega)
  have hc := Finset.card_le_card (Finset.subset_univ (U∪R))
  rw [Finset.card_union_of_disjoint hdis,Finset.card_univ,Fintype.card_fin] at hc
  simpa only [R,turnSet_card,U,d,r] using hc

lemma varied_card_le {l k : ℕ} (hkl:k≤l) (hs:l-k<k)
    {A : Finset (Fin l→Bool)} (hA:CubeAgree k A) : (variedCoords A).card≤l-k := by
  classical
  let U := variedCoords A
  let r := l-k
  let d := k-r
  by_cases hU : U.Nonempty
  · by_cases hr : r=0
    · obtain ⟨i,hi⟩ := hU
      have hr0 : l-k=0 := hr
      exact (varied_no_far hkl hA hi hi (by rw [hr0,cycDist_self]) (by simp)).elim
    · have hrp : 0<r := Nat.pos_of_ne_zero hr
      have hsum := varied_spread_le hkl (show 0<l-k from hrp) hA hs
      change U.card+(spreadSet U d).card≤l at hsum
      have hg := spreadSet_card_growth U d hU
      have hpos : 0<U.card := Finset.card_pos.mpr hU
      have hlt : U.card+d<l := by
        by_contra hn
        rw [min_eq_left (show l≤U.card+d from by omega)] at hg
        omega
      rw [min_eq_right hlt.le] at hg
      change U.card≤r
      dsimp [r,d] at *
      omega
  · have he : U=∅ := Finset.not_nonempty_iff_eq_empty.mp hU
    change variedCoords A=∅ at he
    rw [he]
    simp

lemma varied_eq_complement_run {l k : ℕ} (hk:0<k) (hkl:k≤l) (hs:l-k<k)
    {A : Finset (Fin l→Bool)} (hA:CubeAgree k A) (he:(variedCoords A).card=l-k) :
    ∃s : Fin l, univ \ variedCoords A=run s k := by
  classical
  let U := variedCoords A
  let r := l-k
  let d := k-r
  change U.card=r at he
  by_cases hr : r=0
  · have hU : U=∅ := Finset.card_eq_zero.mp (he.trans hr)
    have hlk : l=k := by dsimp [r] at hr; omega
    let a : Fin l := ⟨0,by omega⟩
    refine ⟨a,?_⟩
    change univ \ U=run a k
    rw [hU]
    have hrun : run a l=run a k := congrArg (run a) hlk
    rw [run_all a] at hrun
    simpa using hrun
  · have hrp : 0<r := Nat.pos_of_ne_zero hr
    have hU : U.Nonempty := Finset.card_pos.mp (by omega)
    have hproper : U≠univ := by
      intro hh
      rw [hh,Finset.card_univ,Fintype.card_fin] at he
      dsimp [r] at he
      omega
    have hsum := varied_spread_le hkl (show 0<l-k from hrp) hA hs
    change U.card+(spreadSet U d).card≤l at hsum
    have hd : 0<d := by dsimp [d,r]; omega
    let V := spreadSet U 1
    have hV : V.Nonempty := hU.mono (subset_spreadSet U 1)
    have hg := spreadSet_card_growth V (d-1) hV
    have heq : spreadSet V (d-1)=spreadSet U d := by
      dsimp [V]
      rw [spreadSet_add,show 1+(d-1)=d by omega]
    rw [heq] at hg
    have hlt : V.card+(d-1)<l := by
      by_contra hn
      rw [min_eq_left (show l≤V.card+(d-1) from by omega)] at hg
      omega
    rw [min_eq_right hlt.le] at hg
    have hg1 : U.card+1≤V.card := spreadSet_strict_growth U hU hproper
    have hc : V.card=U.card+1 := by dsimp [r,d] at *; omega
    obtain ⟨a,ha⟩ := spreadSet_one_rigid hU hproper hc
    refine ⟨cyc a r,?_⟩
    change univ \ U=run (cyc a r) k
    rw [ha,he,run_compl a (show r≤l from by dsimp [r]; omega)]
    have hlen : l-r=k := by dsimp [r]; omega
    rw [hlen]

/-- Exact short-cycle agreement bound and equality classification. -/
theorem small_cube_face {l k : ℕ} (hk:0<k) (hkl:k≤l) (hsmall:l-k<k)
    (A:Finset (Fin l→Bool)) (hA:CubeAgree k A) :
    A.card≤2^(l-k) ∧ (A.card=2^(l-k)→IntervalFace k A) := by
  classical
  let U := variedCoords A
  let π : (Fin l→Bool)→({i:Fin l // i∈U}→Bool) := fun w i=>w i.val
  have hinj : Set.InjOn π (↑A : Set (Fin l→Bool)) := by
    intro x hx y hy hh
    funext i
    by_cases hi : i∈U
    · exact congrFun hh ⟨i,hi⟩
    · exact constant_of_not_varied hi hx hy
  have hc : (A.image π).card=A.card := Finset.card_image_of_injOn hinj
  have htype : Fintype.card ({i:Fin l // i∈U}→Bool)=2^U.card := by
    rw [Fintype.card_fun,Fintype.card_bool]
    simp
  have hbound : A.card≤2^U.card := by
    have hle := Finset.card_le_card (Finset.subset_univ (A.image π))
    rwa [hc,Finset.card_univ,htype] at hle
  have hu : U.card≤l-k := varied_card_le hkl hsmall hA
  refine ⟨hbound.trans (Nat.pow_le_pow_right (by omega) hu),?_⟩
  intro he
  have hueq : U.card=l-k := by
    by_contra hn
    have hlt : U.card<l-k := by omega
    have hp := Nat.pow_lt_pow_right (show 1<2 from by decide) hlt
    omega
  obtain ⟨s,hs⟩ := varied_eq_complement_run hk hkl hsmall hA hueq
  have hpos : 0<A.card := by rw [he]; exact Nat.pow_pos (by decide)
  obtain ⟨c,hcA⟩ := Finset.card_pos.mp hpos
  have hfull : A.image π=Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_univ,htype,hc,hueq,he]
  refine ⟨s,c,?_⟩
  intro w
  constructor
  · intro hw i hi
    have hin : i∈univ \ U := by simpa only [U,hs] using hi
    exact constant_of_not_varied (Finset.mem_sdiff.mp hin).2 hw hcA
  · intro hw
    have hm : π w∈A.image π := by rw [hfull]; simp
    obtain ⟨x,hx,hxw⟩ := Finset.mem_image.mp hm
    have heq : x=w := by
      funext i
      by_cases hi : i∈U
      · exact congrFun hxw ⟨i,hi⟩
      · have hic : x i=c i := constant_of_not_varied hi hx hcA
        have hi' : i∈run s k := by
          rw [←hs]
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hi⟩
        exact hic.trans (hw i hi').symm
    exact heq ▸ hx

end FSS1986
