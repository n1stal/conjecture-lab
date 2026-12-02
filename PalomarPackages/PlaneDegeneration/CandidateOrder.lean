module
public import Geometry
public import Mathlib.Tactic.Linarith
@[expose] public section
namespace PlaneDeg.Plane
variable {P L:Type} [Fintype P] [DecidableEq P] [Fintype L] [DecidableEq L]
variable (G:Plane P L) {inf:Option L}

omit [Fintype P] in
private lemma card_split (I B:Finset P) : (I∩B).card+(I\B).card=I.card := by
  simp

private lemma collinear_intro {x y z:P} {l:L} (hl:active inf l)
    (hx:x∈G.slice inf l) (hy:y∈G.slice inf l) (hz:z∈G.slice inf l) :
    G.collinear inf x y z := ⟨l,hl,hx,hy,hz⟩

theorem tag_weak_pred (t:Tag P L) (_ht:G.tagValid inf t) {I:Finset P}
    (hI:G.tagIndep inf t I) : G.origIndep inf I := by
  classical
  cases t with
  | uniform => exact ⟨hI.1,Or.inl hI.2⟩
  | loop x => exact hI.2.2
  | line b =>
    obtain ⟨hv,ha,hb⟩ := hI
    have hs := card_split I (G.slice inf b)
    refine ⟨hv,?_⟩
    by_cases h : I.card≤2
    · exact Or.inl h
    · right
      refine ⟨by omega,?_⟩
      intro l hl hsub
      have hh : (I∩G.slice inf b).card=2 := by omega
      obtain ⟨x,y,hx,hy,hxy⟩ := Finset.one_lt_card_iff.mp (show 1<(I∩G.slice inf b).card by omega)
      simp only [Finset.mem_inter] at hx hy
      have he := G.unique_slice hxy hx.2 hy.2 (hsub hx.1) (hsub hy.1)
      subst l
      have hnot : (I\G.slice inf b).card=0 :=
        Finset.card_eq_zero.mpr (Finset.sdiff_eq_empty_iff_subset.mpr hsub)
      omega
  | coloop x =>
    obtain ⟨hv,ha,hb⟩ := hI
    have hcard : I.card≤3 := by
      have hh := Finset.pred_card_le_card_erase (s:=I) (a:=x)
      omega
    refine ⟨hv,?_⟩
    by_cases h : I.card≤2
    · exact Or.inl h
    · right
      refine ⟨by omega,?_⟩
      have hx:x∈I := by
        by_contra hx
        rw [Finset.erase_eq_of_notMem hx] at ha
        omega
      have hh := Finset.card_erase_add_one hx
      obtain ⟨y,z,hy,hz,hyz⟩ := Finset.one_lt_card_iff.mp (show 1<(I.erase x).card by omega)
      intro l hl hsub
      exact hb y hy z hz hyz ⟨l,hl,hsub hx,hsub (Finset.mem_erase.mp hy).2,hsub (Finset.mem_erase.mp hz).2⟩

private lemma singleton_orig {x:P} (hx:x∈G.visible inf) : G.origIndep inf {x} := by
  exact ⟨by simpa,Or.inl (by simp)⟩

private lemma pair_orig {x y:P} (hx:x∈G.visible inf) (hy:y∈G.visible inf) :
    G.origIndep inf {x,y} := by
  refine ⟨?_,Or.inl ?_⟩
  · simp [Finset.insert_subset_iff,Finset.singleton_subset_iff,hx,hy]
  · exact Finset.card_insert_le _ _ |>.trans (by simp)

private lemma triple_orig {x y z:P} (hx:x∈G.visible inf) (hy:y∈G.visible inf) (hz:z∈G.visible inf)
    (hxy:x≠y) (hxz:x≠z) (hyz:y≠z) (hnc:¬G.collinear inf x y z) :
    G.origIndep inf {x,y,z} := by
  refine ⟨?_,Or.inr ⟨?_,?_⟩⟩
  · simp [Finset.insert_subset_iff,Finset.singleton_subset_iff,hx,hy,hz]
  · simp [hxy,hxz,hyz]
  · intro l hl hsub
    exact hnc ⟨l,hl,hsub (by simp),hsub (by simp),hsub (by simp)⟩

private lemma noncollinear_onto {l:L} {x y z:P} (hxy:x≠y) (hx:x∈G.slice inf l)
    (hy:y∈G.slice inf l) (hz:z∉G.slice inf l) : ¬G.collinear inf x y z := by
  rintro ⟨m,_,hxm,hym,hzm⟩
  exact hz (G.unique_slice hxy hx hy hxm hym ▸ hzm)

private lemma pair_line_tag {b:L} {x y:P} (hx:x∈G.visible inf) (hy:y∈G.visible inf)
    (h : x∈G.slice inf b ∨ y∈G.slice inf b) :
    G.tagIndep inf (.line b) {x,y} := by
  refine ⟨by simp [Finset.insert_subset_iff,Finset.singleton_subset_iff,hx,hy],?_⟩
  change ({x,y}∩G.slice inf b).card≤2 ∧ ({x,y}\G.slice inf b).card≤1
  constructor
  · exact (Finset.card_le_card Finset.inter_subset_left).trans (Finset.card_insert_le _ _ |>.trans (by simp))
  · rcases h with h|h
    · have hsub : ({x,y}\G.slice inf b) ⊆ {y} := by
        intro z hz
        simp only [Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton] at hz ⊢
        exact hz.1.resolve_left (fun he => hz.2 (he.symm ▸ h))
      exact (Finset.card_le_card hsub).trans (by simp)
    · have hsub : ({x,y}\G.slice inf b) ⊆ {x} := by
        intro z hz
        simp only [Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton] at hz ⊢
        exact hz.1.resolve_right (fun he => hz.2 (he.symm ▸ h))
      exact (Finset.card_le_card hsub).trans (by simp)

private lemma pair_not_line {b:L} {x y:P} (hx:x∉G.slice inf b) (hy:y∉G.slice inf b)
    (hxy:x≠y) : ¬G.tagIndep inf (.line b) {x,y} := by
  intro h
  obtain ⟨_,_,hh⟩ := h
  have he : ({x,y}\G.slice inf b)={x,y} := by
    ext z
    simp only [Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton]
    exact ⟨And.left,fun h => ⟨h,h.elim (fun he => he ▸ hx) (fun he => he ▸ hy)⟩⟩
  simp [he,hxy] at hh

private lemma triple_line_tag {b:L} {x y z:P} (hx:x∈G.slice inf b) (hy:y∈G.slice inf b)
    (hz:z∈G.visible inf) (hzb:z∉G.slice inf b) :
    G.tagIndep inf (.line b) {x,y,z} := by
  refine ⟨by simp [Finset.insert_subset_iff,Finset.singleton_subset_iff,G.slice_sub hx,G.slice_sub hy,hz],?_⟩
  change ({x,y,z}∩G.slice inf b).card≤2 ∧ ({x,y,z}\G.slice inf b).card≤1
  have he : {x,y,z}∩G.slice inf b={x,y} := by
    ext p
    simp only [Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ⟨hp,hq⟩
      exact hp.elim Or.inl (fun hp => Or.inr (hp.resolve_right fun he => hzb (he ▸ hq)))
    · intro hp
      exact ⟨hp.imp_right Or.inl,hp.elim (fun he => he.symm ▸ hx) (fun he => he.symm ▸ hy)⟩
  have he' : {x,y,z}\G.slice inf b={z} := by
    ext p
    simp only [Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ⟨hp,hq⟩
      exact (hp.resolve_left (fun he => hq (he.symm ▸ hx))).resolve_left (fun he => hq (he.symm ▸ hy))
    · intro hp
      exact ⟨Or.inr (Or.inr hp),hp.symm ▸ hzb⟩
  rw [he,he']
  exact ⟨Finset.card_insert_le _ _ |>.trans (by simp), by simp⟩

private lemma pair_coloop_tag {x y z:P} (hy:y∈G.visible inf) (hz:z∈G.visible inf)
    (h : y=x ∨ z=x ∨ ¬G.collinear inf x y z) :
    G.tagIndep inf (.coloop x) {y,z} := by
  refine ⟨by simp [Finset.insert_subset_iff,Finset.singleton_subset_iff,hy,hz],?_⟩
  change (({y,z}:Finset P).erase x).card≤2 ∧ _
  constructor
  · exact (Finset.card_le_card (Finset.erase_subset _ _)).trans (Finset.card_insert_le _ _ |>.trans (by simp))
  · intro a ha b hb hab
    simp only [Finset.mem_erase,Finset.mem_insert,Finset.mem_singleton] at ha hb
    rcases ha.2 with ha'|ha' <;> rcases hb.2 with hb'|hb'
    · exact (hab (ha'.trans hb'.symm)).elim
    · subst a;subst b
      exact h.resolve_left ha.1 |>.resolve_left hb.1
    · subst a;subst b
      intro hh
      exact h.resolve_left hb.1 |>.resolve_left ha.1 <| (by
        rcases hh with ⟨l,hl,hx,hz,hy⟩
        exact ⟨l,hl,hx,hy,hz⟩)
    · exact (hab (ha'.trans hb'.symm)).elim

private lemma pair_not_coloop {x y z:P} (hy:y≠x) (hz:z≠x) (hyz:y≠z)
    (hcol:G.collinear inf x y z) : ¬G.tagIndep inf (.coloop x) {y,z} := by
  intro h
  exact h.2.2 y (by simp [hy]) z (by simp [hz]) hyz hcol

private lemma triple_coloop_tag {x y z:P} (hx:x∈G.visible inf) (hy:y∈G.visible inf) (hz:z∈G.visible inf)
    (hxy:x≠y) (hxz:x≠z) (hnc:¬G.collinear inf x y z) :
    G.tagIndep inf (.coloop x) {x,y,z} := by
  refine ⟨by simp [Finset.insert_subset_iff,Finset.singleton_subset_iff,hx,hy,hz],?_⟩
  have he : ({x,y,z}:Finset P).erase x={y,z} := by
    ext a
    simp only [Finset.mem_erase,Finset.mem_insert,Finset.mem_singleton]
    exact ⟨fun h => h.2.resolve_left h.1,fun h => ⟨h.elim (fun e => e.symm ▸ hxy.symm) (fun e => e.symm ▸ hxz.symm),Or.inr h⟩⟩
  change (({x,y,z}:Finset P).erase x).card≤2 ∧ _
  rw [he]
  exact (G.pair_coloop_tag hy hz (Or.inr (Or.inr hnc))).2 |> fun h => by
    simpa [Finset.erase_eq_of_notMem (a:=x) (s:=({y,z}:Finset P)) (by simp [hxy,hxz])] using h

private lemma exists_active (hv:G.valid inf) : ∃ b:L,active inf b := by
  have hb := G.outside_two_size hv
  have hwidth := G.width_ge hv
  obtain ⟨x,y,hx,hy,hxy⟩ := Finset.one_lt_card_iff.mp (show 1<(G.visible inf).card by omega)
  obtain ⟨b,hb,_,_⟩ := G.join_slice hx hy hxy
  exact ⟨b,hb⟩

private lemma outside_two_except (hv:G.valid inf) {b:L} (hb:active inf b) (w:P) :
    ∃ x y:P,x∈G.visible inf ∧ y∈G.visible inf ∧ x∉G.slice inf b ∧ y∉G.slice inf b ∧
      x≠y ∧ x≠w ∧ y≠w := by
  let S := G.visible inf \ G.slice inf b
  have hcard := Finset.card_sdiff_add_card_eq_card (G.slice_sub (l:=b) (inf:=inf))
  have hsz := G.outside_two_size hv
  have hw := G.width_ge hv
  rw [G.slice_card hb] at hcard
  have hh : 1<(S.erase w).card := by
    have hc := Finset.pred_card_le_card_erase (s:=S) (a:=w)
    change S.card+G.width inf=(G.visible inf).card at hcard
    omega
  obtain ⟨x,y,hx,hy,hxy⟩ := Finset.one_lt_card_iff.mp hh
  have hxx := Finset.mem_sdiff.mp (Finset.mem_erase.mp hx).2
  have hyy := Finset.mem_sdiff.mp (Finset.mem_erase.mp hy).2
  exact ⟨x,y,hxx.1,hyy.1,hxx.2,hyy.2,hxy,(Finset.mem_erase.mp hx).1,(Finset.mem_erase.mp hy).1⟩

private lemma through_exists (hv:G.valid inf) {x:P} (hx:x∈G.visible inf) : ∃ b:L,active inf b ∧ x∈G.slice inf b := by
  have hh := G.outside_two_size hv
  have hw := G.width_ge hv
  obtain ⟨y,hy,hne⟩ := Finset.exists_mem_ne (show 1<(G.visible inf).card by omega) x
  obtain ⟨l,hl,hx,_⟩ := G.join_slice hx hy hne.symm
  exact ⟨l,hl,hx⟩

private lemma through_avoids (hv:G.valid inf) {x y:P}
    (hx:x∈G.visible inf) (hy:y∈G.visible inf) (hxy:x≠y) :
    ∃ b:L,active inf b ∧ x∈G.slice inf b ∧ y∉G.slice inf b := by
  obtain ⟨a,ha,hxa,hya⟩ := G.join_slice hx hy hxy
  obtain ⟨z,hz,hza,_⟩ := G.outside_pair_except hv ha x
  have hxz : x≠z := fun he => hza (he ▸ hxa)
  obtain ⟨b,hb,hxb,hzb⟩ := G.join_slice hx hz hxz
  exact ⟨b,hb,hxb,fun hyb => hza ((G.unique_slice hxy hxa hya hxb hyb).symm ▸ hzb)⟩

private lemma coloop_bad_pair (hv:G.valid inf) {x:P} (hx:x∈G.visible inf) (w:P)
    (hw:w∈G.visible inf) : ∃ a b:P,a∈G.visible inf ∧ b∈G.visible inf ∧ a≠b ∧ a≠w ∧ b≠w ∧
      ¬G.tagIndep inf (.coloop x) {a,b} := by
  by_cases he : x=w
  · obtain ⟨l,hl,hxl⟩ := G.through_exists hv hx
    obtain ⟨a,b,ha,hb,hab,hax,hbx⟩ := G.slice_pair_except hv hl x
    exact ⟨a,b,G.slice_sub ha,G.slice_sub hb,hab,he ▸ hax,he ▸ hbx,
      G.pair_not_coloop hax hbx hab ⟨l,hl,hxl,ha,hb⟩⟩
  · obtain ⟨l,hl,hxl,hwl⟩ := G.through_avoids hv hx hw he
    obtain ⟨a,b,ha,hb,hab,hax,hbx⟩ := G.slice_pair_except hv hl x
    exact ⟨a,b,G.slice_sub ha,G.slice_sub hb,hab,fun e => hwl (e ▸ ha),
      fun e => hwl (e ▸ hb),G.pair_not_coloop hax hbx hab ⟨l,hl,hxl,ha,hb⟩⟩

private lemma line_basis_avoids (hv:G.valid inf) {l:L} (hl:active inf l) (w:P) :
    ∃ x y z:P,x∈G.slice inf l ∧ y∈G.slice inf l ∧ z∈G.visible inf ∧ z∉G.slice inf l ∧
      x≠y ∧ x≠z ∧ y≠z ∧ x≠w ∧ y≠w ∧ z≠w ∧ G.tagIndep inf (.line l) {x,y,z} := by
  obtain ⟨x,y,hx,hy,hxy,hxw,hyw⟩ := G.slice_pair_except hv hl w
  obtain ⟨z,hz,hzn,hzw⟩ := G.outside_pair_except hv hl w
  exact ⟨x,y,z,hx,hy,hz,hzn,hxy,fun e => hzn (e ▸ hx),fun e => hzn (e ▸ hy),
    hxw,hyw,hzw,G.triple_line_tag hx hy hz hzn⟩

private lemma coloop_basis_avoids (hv:G.valid inf) {x w:P}
    (hx:x∈G.visible inf) (hw:w∈G.visible inf) (hxw:x≠w) :
    ∃ y z:P,y∈G.visible inf ∧ z∈G.visible inf ∧ x≠y ∧ x≠z ∧ y≠z ∧ y≠w ∧ z≠w ∧
      G.tagIndep inf (.coloop x) {x,y,z} := by
  obtain ⟨l,hl,hxl,hwl⟩ := G.through_avoids hv hx hw hxw
  obtain ⟨y,_,hy,_,_,hyx,_⟩ := G.slice_pair_except hv hl x
  obtain ⟨z,hz,hzn,hzw⟩ := G.outside_pair_except hv hl w
  have hxz : x≠z := fun e => hzn (e ▸ hxl)
  have hyz : y≠z := fun e => hzn (e ▸ hy)
  have hnc := G.noncollinear_onto hyx.symm hxl hy hzn
  exact ⟨y,z,G.slice_sub hy,hz,hyx.symm,hxz,hyz,fun e => hwl (e ▸ hy),hzw,
    G.triple_coloop_tag hx (G.slice_sub hy) hz hyx.symm hxz hnc⟩

private lemma singleton_tag_nonloop (t:Tag P L) (h:∀ x,t≠.loop x)
    {x:P} (hx:x∈G.visible inf) : G.tagIndep inf t {x} := by
  cases t with
  | uniform => exact ⟨by simpa,by simp⟩
  | loop y => exact (h y rfl).elim
  | line l =>
    refine ⟨by simpa,?_⟩
    change ({x}∩G.slice inf l).card≤2 ∧ ({x}\G.slice inf l).card≤1
    have h1 : ({x}∩G.slice inf l).card≤({x}:Finset P).card := Finset.card_le_card Finset.inter_subset_left
    have h2 : ({x}\G.slice inf l).card≤({x}:Finset P).card := Finset.card_le_card Finset.sdiff_subset
    simp at h1 h2
    omega
  | coloop y =>
    -- Direct construction: singleton cannot contain two distinct elements.
    refine ⟨by simpa,?_⟩
    change (({x}:Finset P).erase y).card≤2 ∧ _
    constructor
    · exact (Finset.card_le_card (Finset.erase_subset _ _)).trans (by simp)
    · intro a ha b hb hab
      exact (hab ((Finset.mem_singleton.mp (Finset.mem_erase.mp ha).2).trans
        (Finset.mem_singleton.mp (Finset.mem_erase.mp hb).2).symm)).elim

private lemma not_uniform_triple {x y z:P} (hxy:x≠y) (hxz:x≠z) (hyz:y≠z) :
    ¬ G.tagIndep inf Tag.uniform {x,y,z} := by
  intro h
  have hh := h.2
  change ({x,y,z}:Finset P).card≤2 at hh
  simp [hxy,hxz,hyz] at hh

private lemma not_coloop_triple_avoids {x y z w:P}
    (hxy:x≠y) (hxz:x≠z) (hyz:y≠z) (hxw:x≠w) (hyw:y≠w) (hzw:z≠w) :
    ¬G.tagIndep inf (.coloop w) {x,y,z} := by
  intro h
  have hh := h.2.1
  change (({x,y,z}:Finset P).erase w).card≤2 at hh
  rw [Finset.erase_eq_of_notMem (by simp [hxw.symm,hyw.symm,hzw.symm])] at hh
  simp [hxy,hxz,hyz] at hh

private lemma coloop_not_line_witness (hv:G.valid inf) {x:P} (hx:x∈G.visible inf) {l:L}
    (hl:active inf l) : ∃ I:Finset P,G.tagIndep inf (.coloop x) I ∧ ¬G.tagIndep inf (.line l) I := by
  obtain ⟨y,hy,hyl,hyx⟩ := G.outside_pair_except hv hl x
  by_cases hxl : x∈G.slice inf l
  · obtain ⟨a,ha,hxa,hya⟩ := G.join_slice hx hy hyx.symm
    obtain ⟨z,hz,hzl,hza⟩ := G.outside_two hv hl ha
    have hyz:y≠z := fun h => hza (h ▸ hya)
    have hnc := G.noncollinear_onto hyx.symm hxa hya hza
    exact ⟨{y,z},G.pair_coloop_tag hy hz (Or.inr (Or.inr hnc)),G.pair_not_line hyl hzl hyz⟩
  · exact ⟨{x,y},G.pair_coloop_tag hx hy (Or.inl rfl),G.pair_not_line hxl hyl hyx.symm⟩

theorem tag_not_weaker (hv:G.valid inf) (t u:Tag P L)
    (ht:G.tagValid inf t) (hu:G.tagValid inf u) (hne:t≠u) :
    ∃ I:Finset P,G.tagIndep inf t I ∧ ¬G.tagIndep inf u I := by
  classical
  cases t with
  | uniform =>
    cases u with
    | uniform => exact (hne rfl).elim
    | loop x =>
      exact ⟨{x},G.singleton_tag_nonloop _ (by simp) hu,by intro h; exact h.2.1 (by simp)⟩
    | line l =>
      obtain ⟨x,y,hx,hy,hxl,hyl,hxy,_,_⟩ :=
        G.outside_two_except hv hu (Classical.choice (show Nonempty P by
          obtain ⟨x, _⟩ := Finset.card_pos.mp (show 0<(G.visible inf).card by
            have := G.outside_two_size hv; omega)
          exact ⟨x⟩))
      exact ⟨{x,y},⟨(G.pair_orig hx hy).1,Finset.card_insert_le _ _ |>.trans (by simp)⟩,
        G.pair_not_line hxl hyl hxy⟩
    | coloop x =>
      obtain ⟨a,b,ha,hb,_,_,_,hn⟩ := G.coloop_bad_pair hv hu x hu
      exact ⟨{a,b},⟨(G.pair_orig ha hb).1,Finset.card_insert_le _ _ |>.trans (by simp)⟩,hn⟩
  | loop x =>
    cases u with
    | uniform =>
      obtain ⟨l,hl⟩ := G.exists_active hv
      obtain ⟨a,b,d,ha,hb,hd,hdn,hab,had,hbd,hax,hbx,hdx,_⟩ :=
        G.line_basis_avoids hv hl x
      have hind := G.triple_orig (G.slice_sub ha) (G.slice_sub hb) hd hab had hbd
        (G.noncollinear_onto hab ha hb hdn)
      exact ⟨{a,b,d},⟨hind.1,by simp [hax.symm,hbx.symm,hdx.symm],hind⟩,
        G.not_uniform_triple hab had hbd⟩
    | loop y =>
      have hxy : x≠y := fun he => hne (he ▸ rfl)
      have hind := G.singleton_orig hu
      exact ⟨{y},⟨hind.1,by simp [hxy],hind⟩,by intro h; exact h.2.1 (by simp)⟩
    | line l =>
      obtain ⟨a,b,ha,hb,hal,hbl,hab,hax,hbx⟩ := G.outside_two_except hv hu x
      have hind := G.pair_orig ha hb
      exact ⟨{a,b},⟨hind.1,by simp [hax.symm,hbx.symm],hind⟩,G.pair_not_line hal hbl hab⟩
    | coloop y =>
      obtain ⟨a,b,ha,hb,_,hax,hbx,hnot⟩ := G.coloop_bad_pair hv hu x ht
      have hind := G.pair_orig ha hb
      exact ⟨{a,b},⟨hind.1,by simp [hax.symm,hbx.symm],hind⟩,hnot⟩
  | line l =>
    cases u with
    | uniform =>
      obtain ⟨a,b,ha,hb,_⟩ := G.slice_pair hv ht
      obtain ⟨x,y,z,_,_,_,_,hxy,hxz,hyz,_,_,_,hI⟩ := G.line_basis_avoids hv ht a
      exact ⟨{x,y,z},hI,G.not_uniform_triple hxy hxz hyz⟩
    | loop y =>
      exact ⟨{y},G.singleton_tag_nonloop _ (by simp) hu,by intro h; exact h.2.1 (by simp)⟩
    | line m =>
      have hlm : l≠m := fun he => hne (he ▸ rfl)
      obtain ⟨x,hx,hxm⟩ := G.slice_diff_nonempty hv ht hlm
      obtain ⟨y,hy,hyl,hym⟩ := G.outside_two hv ht hu
      have hxy : x≠y := fun h => hyl (h ▸ hx)
      exact ⟨{x,y},G.pair_line_tag (G.slice_sub hx) hy (Or.inl hx),G.pair_not_line hxm hym hxy⟩
    | coloop x =>
      obtain ⟨a,b,d,_,_,_,_,hab,had,hbd,hax,hbx,hdx,hI⟩ := G.line_basis_avoids hv ht x
      exact ⟨{a,b,d},hI,G.not_coloop_triple_avoids hab had hbd hax hbx hdx⟩
  | coloop x =>
    cases u with
    | uniform =>
      obtain ⟨l,hl,hxl⟩ := G.through_exists hv ht
      obtain ⟨w,hw,hwn,hwx⟩ := G.outside_pair_except hv hl x
      obtain ⟨a,b,_,_,hxa,hxb,hab,_,_,hI⟩ := G.coloop_basis_avoids hv ht hw hwx.symm
      exact ⟨{x,a,b},hI,G.not_uniform_triple hxa hxb hab⟩
    | loop y =>
      exact ⟨{y},G.singleton_tag_nonloop _ (by simp) hu,by intro h; exact h.2.1 (by simp)⟩
    | line l => exact G.coloop_not_line_witness hv ht hu
    | coloop y =>
      have hxy : x≠y := fun he => hne (he ▸ rfl)
      obtain ⟨a,b,_,_,hxa,hxb,hab,hay,hby,hI⟩ := G.coloop_basis_avoids hv ht hu hxy
      exact ⟨{x,a,b},hI,G.not_coloop_triple_avoids hxa hxb hab hxy hay hby⟩

theorem tag_proper_pred (hv:G.valid inf) (t:Tag P L) (ht:G.tagValid inf t) :
    ∃ I:Finset P,G.origIndep inf I ∧ ¬G.tagIndep inf t I := by
  classical
  by_cases h:t=.uniform
  · subst t
    obtain ⟨l,hl⟩ := G.exists_active hv
    obtain ⟨x,_,hx,_,_⟩ := G.slice_pair hv hl
    obtain ⟨I,hI,hnot⟩ := G.tag_not_weaker hv (.loop x) .uniform (G.slice_sub hx) trivial (by simp)
    exact ⟨I,G.tag_weak_pred (.loop x) (G.slice_sub hx) hI,hnot⟩
  · obtain ⟨I,hI,hnot⟩ := G.tag_not_weaker hv .uniform t trivial ht (Ne.symm h)
    exact ⟨I,G.tag_weak_pred .uniform trivial hI,hnot⟩

#print axioms tag_not_weaker
#print axioms tag_proper_pred
end PlaneDeg.Plane
