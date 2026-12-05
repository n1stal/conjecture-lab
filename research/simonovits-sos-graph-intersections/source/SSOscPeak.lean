module
public import SSOscPeakReach
public import SSOscMarker

@[expose] public section
namespace SSGraphIntersections
open Finset
open scoped Classical

/-- The connected regular marker cannot occur in the payload: saturation
would propagate through the entire payload path to its fixed leaf. -/
lemma oscPartial_unique {b:ℕ} (hb:0<b) (I:Finset (Fin 3)) (c:OscChoice b)
    (J:Graph (24*b)) (hJ:J⊆oscMarker b hb∪oscPath b∪oscChords I c)
    (hJM:OMarker J) : J=oscMarker b hb := by
  let H:=oscMarker b hb∪oscPath b∪oscChords I c
  have hG : DegThree H := oscPartial_degree hb I c
  have hMsub : oscMarker b hb ⊆ H := fun e he=>mem_union_left _ (mem_union_left _ he)
  obtain ⟨e,he⟩:=hJM.nonempty
  let a:=e.1
  have ha : a∈osupp J := osupp_fst he
  by_cases hm:a.val<12*b
  · exact (marker_eq_of_common_vertex hG (oscMarker_isMarker hb) hJM hMsub hJ a
      ((oscMarker_supp hb a).mpr hm) ha).symm
  · have hp (r:ℕ) : oball H a r⊆osupp J := by
      induction r with
      | zero =>
        intro v hv
        have he:v=a:=mem_singleton.mp hv
        rwa [he]
      | succ r ih =>
        intro v hv
        rcases mem_union.mp hv with hv|hv
        · exact ih hv
        · obtain ⟨w,hw,hvw⟩:=mem_biUnion.mp hv
          have hwJ:=ih hw
          have hn:=marker_has_all_neighbors hG hJM hJ hwJ
          rw [←hn] at hvw
          exact (peak_supp_iff hJM.valid v).mpr ⟨w,adj_symm (mem_neighbors.mp hvw)⟩
    let z:Vtx (24*b):=⟨12*b,by omega⟩
    have hz := oscPayload_reach hb I c (x:=a) (y:=z) (by omega) (by change 12*b≤12*b;omega)
    have hzs:=hp _ hz
    have hc:=hJM.regular z hzs
    have hleaf : deg H z≤1 := oscPayload_leaf hb I c z rfl
    have hle : deg J z≤deg H z := Finset.card_le_card (neighbors_mono hJ z)
    omega

lemma oscPartial_card {b:ℕ} (hb:0<b) (I:Finset (Fin 3)) (c:OscChoice b) :
    (oscMarker b hb∪oscPath b∪oscChords I c).card=18*b+(12*b-1)+I.card := by
  rw [Finset.card_union_of_disjoint (oscChords_base_disjoint hb I c),
    Finset.card_union_of_disjoint (oscPath_marker_disjoint hb),oscMarker_card hb,
    oscPath_card,oscChords_card]

lemma oscPartial_level {b:ℕ} (hb:0<b) (I:Finset (Fin 3)) (c:OscChoice b)
    (hI:I.card≤2) : OscLevel (12*b) (oscMarker b hb∪oscPath b∪oscChords I c) := by
  refine ⟨oscPartial_valid hb I c,oscPartial_degree hb I c,?_,?_,oscPartial_cover hb I c,?_⟩
  · rw [oscPartial_supp hb I c]
    simp [Vtx]; omega
  · refine ⟨oscMarker b hb,?_,oscMarker_isMarker hb,oscMarker_supp_card hb,?_⟩
    · exact fun e he=>mem_union_left _ (mem_union_left _ he)
    · intro J hJ hJM
      exact oscPartial_unique hb I c J hJ hJM
  · rw [oscPartial_card hb I c]
    have he:3*(12*b)/2=18*b := by omega
    rw [he]
    omega

lemma oscChords_intersection {b:ℕ} (c d:OscChoice b) :
    oscChords univ c∩oscChords univ d =
      oscChords (univ.filter (fun s=>c s=d s)) c := by
  classical
  ext e
  constructor
  · intro he
    obtain ⟨s,_,hes⟩:=mem_image.mp (mem_inter.mp he).1
    obtain ⟨t,_,het⟩:=mem_image.mp (mem_inter.mp he).2
    obtain ⟨hst,hcd⟩:=oscChord_inj (hes.trans het.symm)
    subst t
    exact mem_image.mpr ⟨s,mem_filter.mpr ⟨mem_univ _,hcd⟩,hes⟩
  · intro he
    obtain ⟨s,hs,hes⟩:=mem_image.mp he
    have hcd: c s=d s := (mem_filter.mp hs).2
    exact mem_inter.mpr ⟨mem_image.mpr ⟨s,mem_univ _,hes⟩,
      mem_image.mpr ⟨s,mem_univ _,by rw [←hcd];exact hes⟩⟩

lemma oscRow_intersection {b:ℕ} (hb:0<b) (c d:OscChoice b) :
    oscRow hb c∩oscRow hb d=
      oscMarker b hb∪oscPath b∪oscChords (univ.filter (fun s=>c s=d s)) c := by
  classical
  unfold oscRow
  rw [←oscChords_intersection]
  ext e
  simp only [mem_inter,mem_union]
  tauto

lemma oscRow_injective {b:ℕ} (hb:0<b) : Function.Injective (oscRow (b:=b) hb) := by
  classical
  intro c d he
  funext s
  have hm : oscChord s (c s)∈oscRow hb c :=
    mem_union_right _ (mem_image.mpr ⟨s,mem_univ _,rfl⟩)
  rw [he] at hm
  have hc : oscChord s (c s)∈oscChords univ d := by
    rcases mem_union.mp hm with hm|hm
    · exact False.elim (Finset.disjoint_left.mp (oscChords_base_disjoint hb univ c)
        hm (mem_image.mpr ⟨s,mem_univ _,rfl⟩))
    · exact hm
  obtain ⟨t,_,ht⟩:=mem_image.mp hc
  exact (oscChord_inj ht.symm).2.trans (by rw [(oscChord_inj ht.symm).1])

lemma oscAgree_card_lt {b:ℕ} {c d:OscChoice b} (hne:c≠d) :
    ((univ:Finset (Fin 3)).filter (fun s=>c s=d s)).card≤2 := by
  classical
  let A := (univ:Finset (Fin 3)).filter (fun s=>c s=d s)
  by_contra h
  change ¬A.card≤2 at h
  have hsub:A⊆(univ:Finset (Fin 3)):=Finset.filter_subset _ _
  have hcard : (univ:Finset (Fin 3)).card≤A.card := by simp; omega
  have he := Finset.eq_of_subset_of_card_le hsub hcard
  apply hne
  funext s
  have hm:s∈A:=by rw [he];exact mem_univ _
  exact (mem_filter.mp hm).2

/-- At every scale 24b vertices, the three independent chord choices
give b^6 actual labeled rows. Their complete pair intersections are
exactly the specified regular-marker / connected-payload level. -/
theorem osc_peak_family (b:ℕ) (hb:3≤b) :
    ∃ F:Finset (Graph (24*b)), FamilyOK (OscLevel (12*b)) F ∧ b^6≤F.card := by
  classical
  have hbp:0<b:=by omega
  let F := (univ:Finset (OscChoice b)).image (oscRow hbp)
  refine ⟨F,?_,?_⟩
  · constructor
    · intro G hG
      obtain ⟨c,_,rfl⟩:=mem_image.mp hG
      exact oscPartial_valid hbp univ c
    · intro G hG H hH hne
      obtain ⟨c,_,rfl⟩:=mem_image.mp hG
      obtain ⟨d,_,rfl⟩:=mem_image.mp hH
      have hcd:c≠d:=fun h=>hne (congrArg (oscRow hbp) h)
      rw [oscRow_intersection]
      exact oscPartial_level hbp _ c (oscAgree_card_lt hcd)
  · dsimp [F]
    rw [Finset.card_image_of_injective _ (oscRow_injective hbp)]
    simp
    ring_nf <;> exact le_rfl

end SSGraphIntersections

#print axioms SSGraphIntersections.osc_peak_family
