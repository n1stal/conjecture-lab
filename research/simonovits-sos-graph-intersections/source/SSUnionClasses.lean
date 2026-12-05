module
public import SSUnionRealize
public import SSUnionTemplate
public import SSGraphAssemble

@[expose] public section
namespace SSGraphIntersections.UnionCounterexample
open Finset
open scoped Classical

/-- All data used at one native scale. The Ramsey bound is required for
both colors and applies to every set of witness vertices. -/
structure LevelData (q : ℕ) where
  N : ℕ
  A : Fin N→Finset (Slot q)
  density : DensityTemplate N (q+2) A
  col : Edge N→Bool
  ramsey : ∀ b:Bool,∀ C:Finset (Fin N),
    (∀ i∈C,∀ j∈C,i≠j→col (edge i j)=b)→C.card≤q+2

abbrev Levels := ∀ q:ℕ,Option (LevelData q)

/-- A fixed graph-isomorphism class descriptor. The color specifies
only the set of permitted complete intersection shapes, not the rows. -/
def Allowed (levels : Levels) (b : Bool) {n : ℕ} (G : Graph n) : Prop :=
  ∃ q : ℕ, ∃ D : LevelData q,levels q=some D ∧ ∃ i j : Fin D.N,
    i≠j ∧ D.col (edge i j)=b ∧ ∃ e : Node q ↪ Vtx n,
      Embedded G e (NativeRel (label D.A i j))

lemma allowed_deg {levels : Levels} {b:Bool} {n:ℕ} {G:Graph n}
    (h : Allowed levels b G) : ∀v,deg G v≤3 := by
  classical
  obtain ⟨q,D,hD,i,j,hij,hcolor,e,he⟩:=h
  exact embedded_deg_bound he (native_degree_bound _)

/-- Same scale and reference-row core make every pair's entire graph
intersection a label of the same fixed level and same placement. -/
theorem anchor_pair_label {levels : Levels} {b:Bool} {n q:ℕ} {D:LevelData q}
    (hD:levels q=some D) {G H:Graph n} (hG:Valid G) (hdeg:∀v,deg G v≤3)
    {e : Node q ↪ Vtx n} {x : Vtx n} (hx:x∈coreImage e)
    (hBG:backbone e⊆G) (hBH:backbone e⊆H)
    (hpair:Allowed levels b (G∩H)) :
    ∃ i j : Fin D.N,i≠j∧D.col (edge i j)=b∧G∩H=realize e (label D.A i j) := by
  obtain ⟨r,E,hE,i,j,hij,hcol,d,hd⟩:=hpair
  have hc : ContainsCopy G e ∅ := embedded_contains_copy (realize_embedded e ∅) hBG
  have hdG : ContainsCopy G d (label E.A i j) := embedded_contains_copy hd inter_subset_left
  have hsub : backbone e⊆G∩H := subset_inter hBG hBH
  have hct : ContainsCopy (G∩H) e ∅ := embedded_contains_copy (realize_embedded e ∅) hsub
  obtain ⟨c,hc'⟩:=mem_coreImage.mp hx
  have ht : TriangleAt (G∩H) x := by rw [←hc'];exact core_triangle hct c
  have hxd : x∈coreImage d := triangle_mem_core_of_embedded hd ht
  have heq:=common_core_eq hc hdG hdeg hx hxd
  have hqr:=common_core_scale heq
  subst r
  have hDE : D=E := Option.some.inj (hD.symm.trans hE)
  subst E
  refine ⟨i,j,hij,hcol,?_⟩
  exact (embedded_eq_realize (valid_inter hG) hd).trans
    (common_core_realize hc hdG hdeg heq (label D.A i j)).symm

/-- Every row outside a common maximal permissible edge set has a
private edge outside that set. -/
lemma private_outside_count {n : ℕ} (F : Finset (Graph n)) (W : Graph n)
    (hpair:∀G∈F,∀H∈F,G≠H→G∩H⊆W) :
    (F.filter fun G=>¬G⊆W).card≤n*n := by
  classical
  let B:=F.filter fun G=>¬G⊆W
  have hp : ∀ G∈B,∃ e:Edge n,e∈G∧e∉W := by
    intro G hG
    have hh:¬ G⊆W := (mem_filter.mp hG).2
    by_contra hn
    apply hh
    intro e he
    by_contra hne
    exact hn ⟨e,he,hne⟩
  choose key hkey using hp
  let f : B→Edge n:=fun G=>key G.1 G.2
  have hinj : Function.Injective f := by
    intro G H he
    apply Subtype.ext
    by_contra hne
    have hh : key G.1 G.2∈G.1∩H.1 := mem_inter.mpr
      ⟨(hkey G.1 G.2).1,by change key G.1 G.2∈H.1;change key G.1 G.2=key H.1 H.2 at he;rw [he];exact (hkey H.1 H.2).1⟩
    exact (hkey G.1 G.2).2 (hpair _ (mem_filter.mp G.2).1 _ (mem_filter.mp H.2).1 hne hh)
  have hc:=Fintype.card_le_of_injective f hinj
  rw [Fintype.card_coe,edge_type_card] at hc
  exact hc

/-- Exact uncoloured graph classes with a common reference anchor have
bounded mass even when all original rows are arbitrary labelled graphs. -/
theorem anchor_group_bound {levels : Levels} {b:Bool} {n:ℕ}
    (R : Graph n) (hRdeg:∀v,deg R v≤3) (F : Finset (Graph n))
    (hvalid : ∀ G∈F,Valid G) (hdeg : ∀G∈F,∀v,deg G v≤3)
    (hpair : ∀G∈F,∀H∈F,G≠H→Allowed levels b (G∩H))
    (x : Vtx n)
    (hanchor : ∀G∈F,∃q : ℕ, ∃ D:LevelData q,levels q=some D ∧
      ∃i j : Fin D.N,i≠j∧D.col (edge i j)=b∧∃e : Node q ↪ Vtx n,
        Embedded (R∩G) e (NativeRel (label D.A i j))∧x∈coreImage e) :
    F.card≤n*n+100*(n+1) := by
  classical
  by_cases hne:F.Nonempty
  · obtain ⟨G0,hG0⟩:=hne
    obtain ⟨q,D,hD,i0,j0,hij0,hcol0,e,he,hx⟩:=hanchor G0 hG0
    have heR : ContainsCopy R e (label D.A i0 j0) := embedded_contains_copy he inter_subset_left
    have hbase : ∀G∈F,backbone e⊆G := by
      intro G hG
      obtain ⟨r,E,hE,i,j,hij,hcol,d,hd,hxd⟩:=hanchor G hG
      have hdR : ContainsCopy R d (label E.A i j) := embedded_contains_copy hd inter_subset_left
      have hcore:=common_core_eq heR hdR hRdeg hx hxd
      have hb:=common_core_backbone heR hdR hRdeg hcore
      rw [hb]
      have hdc : ContainsCopy G d (label E.A i j) := embedded_contains_copy hd inter_subset_right
      exact (realize_mono d (empty_subset _)).trans (realize_subset_of_copy hdc)
    have hlabels : ∀ G∈F,∀H∈F,G≠H→
        ∃i j : Fin D.N,i≠j∧D.col (edge i j)=b∧G∩H=realize e (label D.A i j) := by
      intro G hG H hH hne'
      exact anchor_pair_label hD (hvalid _ hG) (hdeg _ hG) hx
        (hbase _ hG) (hbase _ hH) (hpair _ hG _ hH hne')
    let W := realize e univ
    have hout : ∀ G∈F,∀H∈F,G≠H→G∩H⊆W := by
      intro G hG H hH hne'
      obtain ⟨i,j,hij,hcol,heq⟩:=hlabels G hG H hH hne'
      rw [heq]
      exact realize_mono e (subset_univ _)
    let K:=F.filter fun G=>G⊆W
    let B:=F.filter fun G=>¬G⊆W
    have hB : B.card≤n*n := private_outside_count F W hout
    have hreconstruct (G : Graph n) (hG:G∈K) : G=realize e (slotsOf e G) :=
      realize_slots_of e G (hbase G (mem_filter.mp hG).1) (mem_filter.mp hG).2
    let C:=K.image (slotsOf e)
    have hCK : C.card=K.card := by
      apply Finset.card_image_of_injOn
      intro G hG H hH heq
      calc
        G=realize e (slotsOf e G) := hreconstruct G hG
        _=realize e (slotsOf e H) := congrArg (realize e) heq
        _=H := (hreconstruct H hH).symm
    have hMono : MonoLabelFamily D.A D.col b C := by
      intro T hT U hU hne'
      obtain ⟨G,hG,rfl⟩:=mem_image.mp hT
      obtain ⟨H,hH,rfl⟩:=mem_image.mp hU
      have hGH : G≠H := fun heq=>hne' (congrArg (slotsOf e) heq)
      obtain ⟨i,j,hij,hcol,hinter⟩:=hlabels G (mem_filter.mp hG).1 H (mem_filter.mp hH).1 hGH
      refine ⟨i,j,hij,hcol,?_⟩
      have hh : realize e (slotsOf e G∩slotsOf e H)=realize e (label D.A i j) := by
        rw [←realize_inter,←hreconstruct G hG,←hreconstruct H hH,hinter]
      exact realize_injective e hh
    have hC := template_family_bound (by omega : 2≤q+2) D.density D.col b (D.ramsey b) C hMono
    rw [hCK] at hC
    have hh:14*q+22≤n := by
      have hh:=Fintype.card_le_of_injective e e.injective
      rwa [native_node_card,Fintype.card_fin] at hh
    have hK:K.card≤100*(n+1) := hC.trans (by omega)
    have hsum : K.card+B.card=F.card := card_filter_add_card_filter_not (s:=F) _
    omega
  · simp [not_nonempty_iff_eq_empty.mp hne]

end SSGraphIntersections.UnionCounterexample
