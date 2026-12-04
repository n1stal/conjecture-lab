import DenseFCSharp

/-! Geometry of the nearly saturated **same** relative rising intervals.
Used to improve the existential marked-core criterion below 2/3; no false
improvement to uniform average weight is claimed. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace UCSizeStability.DenseFC
open Finset FalgasRavry Hered
open EcclesDimensionFree (weight IsLower)
open EcclesDimensionFree.Elem (W)
open scoped BigOperators
noncomputable section
variable {α:Type*}[DecidableEq α][Fintype α]

def relLower (G H:Family α)(J:Finset α) : Family α := reflected J (relativeImage G H J)

def relShifted (G H:Family α)(J:Finset α) : Family α := H.filter (fun A=>0<relativeWidth G J A)

def omitRows (F:Family α)(y:α) : Family α := F.filter (fun A=>y∉A)
def keepRows (F:Family α)(y:α) : Family α := F.filter (fun A=>y∈A)

def keepCube (J:Finset α)(y:α) : Family α := keepRows J.powerset y

theorem rel_lower_exact {G H:Family α}{J:Finset α}
    (hG:UnionClosed G)(hs:support G J)(hH:upperIn G H) :
    let D:=relLower G H J
    IsLower D ∧ support D J ∧ D.card=H.card ∧
      weight H+weight D+(∑A∈H,relativeWidth G J A)=J.card*H.card := by
  have hi:=relative_image_eq hG hs hH
  have hup:UpperOn J (relativeImage G H J):=hi.symm ▸ upper_inter (relative_up hs) (hull_upper J H)
  obtain ⟨hc,hw⟩:=reflected_card_weight hup.1
  have hIc:=relative_image_card (J:=J) hG hH.1
  rw [hIc] at hc hw
  have hweight : weight (relativeImage G H J)=weight H+∑A∈H,relativeWidth G J A := by
    unfold relativeImage weight
    rw [Finset.sum_image (fun A ha B hb hh=>tracked_injOn hG _ (hH.1 ha) (hH.1 hb) hh),
      ←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro A ha
    have h:=Finset.card_le_card (tracked_extends G J.toList A)
    unfold relativeWidth
    omega
  rw [hweight] at hw
  refine ⟨reflected_lower hup,?_,hc,?_⟩
  · intro A ha
    obtain ⟨B,_,rfl⟩:=Finset.mem_image.mp ha
    exact Finset.sdiff_subset
  · change weight H+weight (reflected J (relativeImage G H J))+(∑A∈H,relativeWidth G J A)=_
    omega

theorem rel_shift_sum (G H:Family α)(J:Finset α) :
    2*(∑A∈H,relativeWidth G J A)+H.card≤
    (∑A∈H,2^(relativeWidth G J A))+(relShifted G H J).card := by
  classical
  have h:=Finset.sum_le_sum (fun A (_:A∈H)=>show
      2*relativeWidth G J A+1≤2^(relativeWidth G J A)+(if 0<relativeWidth G J A then 1 else 0) by
    by_cases h:0<relativeWidth G J A
    · simp only [h,ite_true]
      exact Nat.add_le_add_right (twice_le_pow _) _
    · have h0:relativeWidth G J A=0:=by omega
      simp [h0])
  have hcount : (∑ A∈H,(if 0<relativeWidth G J A then 1 else 0))=(relShifted G H J).card := by
    simp [relShifted,Finset.sum_boole]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.mul_sum,hcount] at h
  simpa [Nat.nsmul_eq_mul] using h

theorem keepCube_card {J:Finset α}{y:α}(hy:y∈J) : (keepCube J y).card=2^(J.card-1) := by
  have hEq:keepCube J y=rootCone y (J.erase y).powerset := by
    ext A
    constructor
    · intro hA
      obtain ⟨hAJ,hyA⟩:=Finset.mem_filter.mp hA
      have hs := Finset.mem_powerset.mp hAJ
      refine Finset.mem_image.mpr ⟨A.erase y,Finset.mem_powerset.mpr ?_,Finset.insert_erase hyA⟩
      intro z hz
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hz).1,hs (Finset.mem_erase.mp hz).2⟩
    · intro hA
      obtain ⟨B,hB,rfl⟩:=Finset.mem_image.mp hA
      have hs := Finset.mem_powerset.mp hB
      exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr
        ⟨hy,hs.trans (Finset.erase_subset _ _)⟩),Finset.mem_insert_self _ _⟩
  rw [hEq,cone_card (fun A ha h=> (Finset.mem_erase.mp ((Finset.mem_powerset.mp ha) h)).1 rfl),
    Finset.card_powerset,Finset.card_erase_of_mem hy]

theorem keep_omit_card (F:Family α)(y:α) : (keepRows F y).card+(omitRows F y).card=F.card :=
  Finset.card_filter_add_card_filter_not (fun A=>y∈A)

theorem tracked_filter_count {G H:Family α}{J:Finset α}
    (hG:UnionClosed G)(hH:H⊆G)(y:α) :
    (H.filter (fun A=>y∉tracked G J.toList A)).card=(omitRows (relativeImage G H J) y).card := by
  have he:(H.filter (fun A=>y∉tracked G J.toList A)).image (tracked G J.toList)=
      omitRows (relativeImage G H J) y := by
    ext A
    constructor
    · intro hA
      obtain ⟨B,hB,rfl⟩:=Finset.mem_image.mp hA
      obtain ⟨hb,hy⟩:=Finset.mem_filter.mp hB
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨B,hb,rfl⟩,hy⟩
    · intro hA
      obtain ⟨hV,hy⟩:=Finset.mem_filter.mp hA
      obtain ⟨B,hB,rfl⟩:=Finset.mem_image.mp hV
      exact Finset.mem_image.mpr ⟨B,Finset.mem_filter.mpr ⟨hB,hy⟩,rfl⟩
  rw [←he,Finset.card_image_of_injOn]
  intro A ha B hb hab
  exact tracked_injOn hG _ (hH (Finset.mem_filter.mp ha).1) (hH (Finset.mem_filter.mp hb).1) hab

theorem relative_omit_count {G H:Family α}{J:Finset α}
    (hG:UnionClosed G)(hs:support G J)(hH:H⊆G)(y:α)(_hy:y∈J) :
    let L:=(keepCube J y\relativeImage G H J).card
    G.card+(relShifted G H J).card≤(omitRows G y).card+H.card+2*L := by
  classical
  let U:=relativeImage G G J
  let V:=relativeImage G H J
  let T:=relShifted G H J
  let L:=(keepCube J y\V).card
  let base:=G.filter (fun A=>y∉tracked G J.toList A)
  let t0:=T.filter (fun A=>y∉tracked G J.toList A)
  let t1:=T.filter (fun A=>y∈A)
  let good:=T.filter (fun A=>y∉A ∧ y∈tracked G J.toList A)
  have htG:T⊆G:=fun A ha=>hH (Finset.mem_filter.mp ha).1
  have htH:T⊆H:=Finset.filter_subset _ _
  have hbase:base.card=(omitRows U y).card:=tracked_filter_count hG Subset.rfl y
  have ht0:t0.card≤(omitRows V y).card:=by
    rw [←tracked_filter_count (J:=J) hG hH y]
    exact Finset.card_le_card (fun A ha=>Finset.mem_filter.mpr
      ⟨htH (Finset.mem_filter.mp ha).1,(Finset.mem_filter.mp ha).2⟩)
  have ht1:t1.card≤L:=by
    apply Finset.card_le_card
    intro A ha
    obtain ⟨hA,hyA⟩:=Finset.mem_filter.mp ha
    have hAG:=htG hA
    have hwd:0<relativeWidth G J A:=(Finset.mem_filter.mp hA).2
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hs A hAG),hyA⟩,?_⟩
    intro hAV
    obtain ⟨B,hB,hBA⟩:=Finset.mem_image.mp hAV
    have hAB:A⊆B:=tracked_reflects hG (hH hB) hAG J.toList (by rw [hBA])
    have hBA':B⊆A:=by rw [←hBA];exact tracked_extends _ _ _
    have he:A=B:=Finset.Subset.antisymm hAB hBA'
    subst B
    unfold relativeWidth at hwd
    rw [hBA,Nat.sub_self] at hwd
    omega
  have hT:T⊆(t0∪t1)∪good:=by
    intro A ha
    by_cases hyA:y∈A
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ha,hyA⟩))
    by_cases hyV:y∈tracked G J.toList A
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ha,hyA,hyV⟩)
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ha,hyV⟩))
  have hTcard:T.card≤t0.card+t1.card+good.card:=
    (Finset.card_le_card hT).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have hBG:base∪good⊆omitRows G y:=by
    intro A ha
    rcases Finset.mem_union.mp ha with ha|ha
    · obtain ⟨hA,hyA⟩:=Finset.mem_filter.mp ha
      exact Finset.mem_filter.mpr ⟨hA,fun hh=>hyA (tracked_extends G _ _ hh)⟩
    · obtain ⟨hA,hyA,_⟩:=Finset.mem_filter.mp ha
      exact Finset.mem_filter.mpr ⟨htG hA,hyA⟩
  have hdis:Disjoint base good:=Finset.disjoint_left.mpr (fun A ha hb =>
    (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2.2)
  have hg:=Finset.card_le_card hBG
  rw [Finset.card_union_of_disjoint hdis,hbase] at hg
  have hUc:U.card=G.card:=relative_image_card hG Subset.rfl
  have hVc:V.card=H.card:=relative_image_card hG hH
  have hUp:(keepRows U y)⊆keepCube J y:=by
    intro A ha
    obtain ⟨hA,hyA⟩:=Finset.mem_filter.mp ha
    obtain ⟨B,hB,rfl⟩:=Finset.mem_image.mp hA
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
      (tracked_on hs J.toList (fun i hi=>by simpa using hi) hB),hyA⟩
  have hVp:(keepRows V y)⊆keepCube J y:=by
    intro A ha
    obtain ⟨hA,hyA⟩:=Finset.mem_filter.mp ha
    obtain ⟨B,hB,rfl⟩:=Finset.mem_image.mp hA
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
      (tracked_on hs J.toList (fun i hi=>by simpa using hi) (hH hB)),hyA⟩
  have hVI:keepCube J y∩V=keepRows V y:=by
    ext A
    constructor
    · intro hA
      obtain ⟨hA,hV⟩:=Finset.mem_inter.mp hA
      exact Finset.mem_filter.mpr ⟨hV,(Finset.mem_filter.mp hA).2⟩
    · intro hA
      exact Finset.mem_inter.mpr ⟨hVp hA,(Finset.mem_filter.mp hA).1⟩
  have hL:=Finset.card_sdiff_add_card_inter (keepCube J y) V
  rw [hVI] at hL
  change L+(keepRows V y).card=(keepCube J y).card at hL
  have hu:=keep_omit_card U y
  have hv:=keep_omit_card V y
  have hUk:=Finset.card_le_card hUp
  change G.card+T.card≤(omitRows G y).card+H.card+2*L
  omega

/-- The colex approximation yields one nearly full actual present-side cube. -/
theorem close_present_cube {G H:Family α}{J:Finset α}
    (hG:UnionClosed G)(hs:support G J)(hH:upperIn G H)(hJ:J.Nonempty) :
    ∃y∈J,(keepCube J y\relativeImage G H J).card≤
      (2^(J.card-1)-H.card)+scale*deficit (relLower G H J) := by
  classical
  let D:=relLower G H J
  let V:=relativeImage G H J
  obtain ⟨hD,hDs,hDc,_⟩:=rel_lower_exact hG hs hH
  obtain ⟨l,hl,hlJ,hclose⟩:=hereditary_edge_stability J D hD hDs
  have hlen:l.length=J.card:=by rw [←List.toFinset_card_of_nodup hl,hlJ]
  -- eliminate the impossible empty ordering explicitly.
  cases l with
  | nil =>
    have he:J=∅:=by simpa using hlJ.symm
    exact (hJ.ne_empty he).elim
  | cons y l =>
    have hy:y∈J:=by rw [←hlJ];simp
    have hyl:y∉l:=(List.nodup_cons.mp hl).1
    have hlt:l.Nodup:=(List.nodup_cons.mp hl).2
    have hlE:l.toFinset=J.erase y:=by
      rw [←hlJ,List.toFinset_cons,Finset.erase_insert (by simpa using hyl)]
    have hpow:2^l.length=2^(J.card-1):=by
      congr 1
      simp only [List.length_cons] at hlen
      omega
    let q:=min D.card (2^l.length)
    have hsub:orderedColex l q⊆orderedColex (y::l) D.card:=ordered_prepend _ hyl (Nat.min_le_left _ _)
    have hcq:(orderedColex l q).card=q:=ordered_card _ _ hlt (Nat.min_le_right _ _)
    have hsc:(orderedColex (y::l) D.card).card=D.card:=ordered_card _ _ hl (by
      have hh:=support_card_le hDs
      rw [←hlen] at hh
      exact hh)
    have hm: (orderedColex (y::l) D.card\D).card≤scale*deficit D:=by
      rw [missing_symm hsc]
      exact hclose
    have hQ:orderedColex l q⊆(J.erase y).powerset:=by
      intro A ha
      exact Finset.mem_powerset.mpr (by rw [←hlE];exact (mem_ordered.mp ha).1)
    have hmiss:((J.erase y).powerset\D).card≤(2^l.length-q)+scale*deficit D:=by
      have hmid: (orderedColex l q\D).card≤scale*deficit D:=
        (Finset.card_le_card (fun A ha=>Finset.mem_sdiff.mpr
          ⟨hsub (Finset.mem_sdiff.mp ha).1,(Finset.mem_sdiff.mp ha).2⟩)).trans hm
      have ht:=missing_triangle (J.erase y).powerset (orderedColex l q) D
      rw [Finset.card_sdiff_of_subset hQ,Finset.card_powerset,hcq,←hlE,List.toFinset_card_of_nodup hlt] at ht
      rw [←hlE]
      omega
    have hrefl:(keepCube J y\V)=((J.erase y).powerset\D).image (fun A=>J\A):=by
      ext A
      constructor
      · intro ha
        obtain ⟨hK,hNV⟩:=Finset.mem_sdiff.mp ha
        obtain ⟨hAJ,hyA⟩:=Finset.mem_filter.mp hK
        have hAJ':A⊆J:=Finset.mem_powerset.mp hAJ
        refine Finset.mem_image.mpr ⟨J\A,Finset.mem_sdiff.mpr ⟨Finset.mem_powerset.mpr ?_,?_⟩,reflect_twice hAJ'⟩
        · intro z hz
          exact Finset.mem_erase.mpr ⟨fun e=>(Finset.mem_sdiff.mp hz).2 (e ▸ hyA),(Finset.mem_sdiff.mp hz).1⟩
        · intro hd
          obtain ⟨B,hB,hEq⟩:=Finset.mem_image.mp hd
          have hBs:B⊆J:=by
            obtain ⟨C,hC,rfl⟩:=Finset.mem_image.mp hB
            exact tracked_on hs J.toList (fun i hi=>by simpa using hi) (hH.1 hC)
          have he:=congrArg (fun X:Finset α=>J\X) hEq
          rw [reflect_twice hBs,reflect_twice hAJ'] at he
          exact hNV (he ▸ hB)
      · intro ha
        obtain ⟨B,hB,rfl⟩:=Finset.mem_image.mp ha
        obtain ⟨hB1,hB2⟩:=Finset.mem_sdiff.mp hB
        have hBJ:B⊆J:=(Finset.mem_powerset.mp hB1).trans (Finset.erase_subset _ _)
        have hyB:y∉B:=fun h=>(Finset.mem_erase.mp ((Finset.mem_powerset.mp hB1) h)).1 rfl
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.sdiff_subset,Finset.mem_sdiff.mpr ⟨hy,hyB⟩⟩,?_⟩
        intro hv
        exact hB2 (Finset.mem_image.mpr ⟨J\B,hv,reflect_twice hBJ⟩)
    have hcMissing:(keepCube J y\V).card=((J.erase y).powerset\D).card:=by
      rw [hrefl,Finset.card_image_of_injOn]
      intro A ha B hb he
      have hA: A⊆J:=(Finset.mem_powerset.mp (Finset.mem_sdiff.mp ha).1).trans (Finset.erase_subset _ _)
      have hB: B⊆J:=(Finset.mem_powerset.mp (Finset.mem_sdiff.mp hb).1).trans (Finset.erase_subset _ _)
      simpa only [reflect_twice hA,reflect_twice hB] using congrArg (fun X:Finset α=>J\X) he
    refine ⟨y,hy,?_⟩
    change (keepCube J y\V).card≤(2^(J.card-1)-H.card)+scale*deficit D
    rw [hcMissing]
    rw [hpow] at hmiss
    change D.card=H.card at hDc
    dsimp [q] at hmiss
    rw [hDc,hpow] at hmiss
    omega

#print axioms rel_lower_exact
#print axioms rel_shift_sum
#print axioms relative_omit_count
#print axioms close_present_cube
end
end UCSizeStability.DenseFC
