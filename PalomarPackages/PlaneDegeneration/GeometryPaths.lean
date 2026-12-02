module
public import Geometry
@[expose] public section
namespace PlaneDeg.Plane
variable {P L : Type} [Fintype P] [DecidableEq P] [Fintype L] [DecidableEq L]
variable (G : Plane P L)
variable {inf : Option L} {b l m : L} {x y z : P}

def exterior (inf : Option L) (b : L) (x : P) : Prop :=
  x∈G.visible inf ∧ x∉G.slice inf b

def pencilStep (inf : Option L) (b : L) (x y u v : P) : Prop :=
  G.exterior inf b u ∧ G.exterior inf b v ∧
  (G.collinear inf x u v ∨ G.collinear inf y u v)

lemma exterior_pts {u:P} (hu:G.exterior inf b u) : u∉G.pts b :=
  fun h => hu.2 ((G.mem_slice).2 ⟨h,hu.1⟩)

lemma meet_exterior (_hb : active inf b) (hx : x∈G.slice inf b) (hy : y∈G.slice inf b)
    (hxy : x≠y) {u v:P} (hu:G.exterior inf b u) (hv:G.exterior inf b v)
    {l m:L} (hxl:x∈G.slice inf l) (hul:u∈G.slice inf l)
    (hym:y∈G.slice inf m) (hvm:v∈G.slice inf m) :
    l≠m ∧ ∀ w : P, w∈G.pts l → w∈G.pts m → w∈G.visible inf → G.exterior inf b w := by
  have hlb : l≠b := fun h => hu.2 (h ▸ hul)
  have hmb : m≠b := fun h => hv.2 (h ▸ hvm)
  have hlm : l≠m := by
    intro h
    have he := G.unique_slice hxy hxl (h.symm ▸ hym) hx hy
    exact hlb he
  refine ⟨hlm, fun w hwl hwm hwv => ⟨hwv, ?_⟩⟩
  intro hwb
  have he1 := G.unique_meet hlb hwl (G.slice_pts hwb) (G.slice_pts hxl) (G.slice_pts hx)
  have he2 := G.unique_meet hmb hwm (G.slice_pts hwb) (G.slice_pts hym) (G.slice_pts hy)
  exact hxy (he1.symm.trans he2)

lemma invisible_same {i l : L} (hli:l≠i) {u v:P}
    (hu:u∈G.pts l) (hv:v∈G.pts l)
    (hu' : u∉G.visible (some i)) (hv' : v∉G.visible (some i)) : u=v := by
  apply G.unique_meet hli hu _ hv _
  · simpa using hu'
  · simpa using hv'

lemma exterior_connected (hv:G.valid inf) (hb:active inf b)
    (hx:x∈G.slice inf b) (hy:y∈G.slice inf b) (hxy:x≠y)
    (u v : P) (hu:G.exterior inf b u) (hv':G.exterior inf b v) :
    Relation.ReflTransGen (G.pencilStep inf b x y) u v := by
  have hxu : x≠u := fun h => hu.2 (h ▸ hx)
  have hyv : y≠v := fun h => hv'.2 (h ▸ hy)
  obtain ⟨l,hl,hxl,hul⟩ := G.join_slice (G.slice_sub hx) hu.1 hxu
  obtain ⟨m,hm,hym,hvm⟩ := G.join_slice (G.slice_sub hy) hv'.1 hyv
  obtain ⟨hlm,hext⟩ := G.meet_exterior hb hx hy hxy hu hv' hxl hul hym hvm
  obtain ⟨r,hrl,hrm⟩ := G.meet_exists l m hlm
  classical
  by_cases hr : r∈G.visible inf
  · have he := hext r hrl hrm hr
    exact Relation.ReflTransGen.tail (Relation.ReflTransGen.single ⟨hu,he,Or.inl ⟨l,hl,hxl,hul,(G.mem_slice).mpr ⟨hrl,hr⟩⟩⟩)
      ⟨he,hv',Or.inr ⟨m,hm,hym,(G.mem_slice).mpr ⟨hrm,hr⟩,hvm⟩⟩
  · have hyu : y≠u := fun h => hu.2 (h ▸ hy)
    obtain ⟨n,hn,hyn,hun⟩ := G.join_slice (G.slice_sub hy) hu.1 hyu
    obtain ⟨a,d,ha,hd,had,hay,hdy⟩ := G.slice_pair_except hv hn y
    obtain ⟨w,hwn,hwy,hwu⟩ : ∃ w, w∈G.slice inf n ∧ w≠y ∧ w≠u := by
      by_cases hua : a=u
      · exact ⟨d,hd,hdy,fun h => had (hua.trans h.symm)⟩
      · exact ⟨a,ha,hay,hua⟩
    have hnb : n≠b := fun h => hu.2 (h ▸ hun)
    have hw : G.exterior inf b w := by
      refine ⟨G.slice_sub hwn,fun h => ?_⟩
      exact hwy (G.unique_meet hnb (G.slice_pts hwn) (G.slice_pts h) (G.slice_pts hyn) (G.slice_pts hy))
    have hnl : n≠l := by
      intro h
      have he := G.unique_slice hxy hxl (h ▸ hyn) hx hy
      exact hu.2 (he ▸ hul)
    have hwnl : w∉G.pts l := fun h => hwu (G.unique_meet hnl (G.slice_pts hwn) h (G.slice_pts hun) (G.slice_pts hul))
    have hxw : x≠w := fun h => hw.2 (h ▸ hx)
    obtain ⟨k,hk,hxk,hwk⟩ := G.join_slice (G.slice_sub hx) hw.1 hxw
    have hkl : k≠l := fun h => hwnl (G.slice_pts (h ▸ hwk))
    obtain ⟨hkm,hext'⟩ := G.meet_exterior hb hx hy hxy hw hv' hxk hwk hym hvm
    obtain ⟨s,hsk,hsm⟩ := G.meet_exists k m hkm
    have hs : s∈G.visible inf := by
      cases inf with
      | none => simp
      | some i =>
        by_contra h
        have hsEq := G.invisible_same ((active_some i m).mp hm) hsm hrm h hr
        have hrk : r∈G.pts k := hsEq ▸ hsk
        have hxr : x≠r := fun h => hr (h ▸ G.slice_sub hx)
        exact hkl (G.join_unique x r hxr k l (G.slice_pts hxk) hrk (G.slice_pts hxl) hrl)
    have hs' := hext' s hsk hsm hs
    have h1 : G.pencilStep inf b x y u w := ⟨hu,hw,Or.inr ⟨n,hn,hyn,hun,hwn⟩⟩
    have h2 : G.pencilStep inf b x y w s := ⟨hw,hs',Or.inl ⟨k,hk,hxk,hwk,(G.mem_slice).mpr ⟨hsk,hs⟩⟩⟩
    have h3 : G.pencilStep inf b x y s v := ⟨hs',hv',Or.inr ⟨m,hm,hym,(G.mem_slice).mpr ⟨hsm,hs⟩,hvm⟩⟩
    exact Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.single h1) h2) h3

/-- A noncollinear triple generates the whole plane under joins of visible points. -/
lemma closed_spanning (hv : G.valid inf) (S : Finset P) (hS:S⊆G.visible inf)
    (hclosed : ∀ l : L, ∀ a b : P, a∈S → b∈S → a≠b → a∈G.slice inf l → b∈G.slice inf l → G.slice inf l ⊆ S)
    (a b c : P) (ha:a∈S) (hb:b∈S) (hc:c∈S) (hab:a≠b) (hac:a≠c) (_hbc:b≠c)
    (hnc:¬G.collinear inf a b c) : S=G.visible inf := by
  obtain ⟨l,hl,hal,hbl⟩ := G.join_slice (hS ha) (hS hb) hab
  have hlS := hclosed l a b ha hb hab hal hbl
  have hcl : c∉G.pts l := fun h => hnc ⟨l,hl,hal,hbl,(G.mem_slice).mpr ⟨h,hS hc⟩⟩
  apply le_antisymm hS
  intro z hz
  by_cases hzc : z=c
  · simpa [hzc] using hc
  obtain ⟨m,hm,hcm,hzm⟩ := G.join_slice (hS hc) hz (Ne.symm hzc)
  have hml : m≠l := fun h => hcl (G.slice_pts (h ▸ hcm))
  obtain ⟨t,htm,htl⟩ := G.meet_exists m l hml
  by_cases ht : t∈G.visible inf
  · have hct : c≠t := fun h => hcl (h.symm ▸ htl)
    exact hclosed m c t hc (hlS ((G.mem_slice).mpr ⟨htl,ht⟩)) hct hcm ((G.mem_slice).mpr ⟨htm,ht⟩) hzm
  · obtain ⟨n,hn,han,hcn⟩ := G.join_slice (hS ha) (hS hc) hac
    have hnS := hclosed n a c ha hc hac han hcn
    have hnm : n≠m := by
      intro h
      have hta : t≠a := fun he => ht (he.symm ▸ hS ha)
      exact hml (G.join_unique t a hta m l htm (G.slice_pts (h ▸ han)) htl (G.slice_pts hal))
    obtain ⟨u,v,hu,hv',huv,huc,hvc⟩ := G.slice_pair_except hv hn c
    obtain ⟨w,hwn,hwc,hwa⟩ : ∃ w, w∈G.slice inf n ∧ w≠c ∧ w≠a := by
      by_cases hua : u=a
      · exact ⟨v,hv',hvc,fun h => huv (hua.trans h.symm)⟩
      · exact ⟨u,hu,huc,hua⟩
    have hwm : w∉G.pts m := fun h => hwc (G.unique_meet hnm (G.slice_pts hwn) h (G.slice_pts hcn) (G.slice_pts hcm))
    have hwz : w≠z := fun h => hwm (h.symm ▸ G.slice_pts hzm)
    obtain ⟨k,hk,hwk,hzk⟩ := G.join_slice (G.slice_sub hwn) hz hwz
    have hkl : k≠l := by
      intro h
      have hnl := G.unique_slice hwa hwn han (h ▸ hwk) hal
      exact hcl (G.slice_pts (hnl ▸ hcn))
    have hkm : k≠m := fun h => hwm (G.slice_pts (h ▸ hwk))
    obtain ⟨s,hsk,hsl⟩ := G.meet_exists k l hkl
    have hs : s∈G.visible inf := by
      cases inf with
      | none => simp
      | some i =>
        by_contra hs
        have hst := G.invisible_same ((active_some i l).mp hl) hsl htl hs ht
        have hsm : s∈G.pts m := hst.symm ▸ htm
        have hsz : s≠z := fun h => hs (h.symm ▸ hz)
        exact hkm (G.join_unique s z hsz k m hsk (G.slice_pts hzk) hsm (G.slice_pts hzm))
    have hws : w≠s := by
      intro he
      have hnl := G.unique_slice hwa hwn han ((G.mem_slice).mpr ⟨he.symm ▸ hsl,G.slice_sub hwn⟩) hal
      exact hcl (G.slice_pts (hnl ▸ hcn))
    exact hclosed k w s (hnS hwn) (hlS ((G.mem_slice).mpr ⟨hsl,hs⟩)) hws hwk ((G.mem_slice).mpr ⟨hsk,hs⟩) hzk
end PlaneDeg.Plane
