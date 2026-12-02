module
public import ExactCoverData
public import FiniteSolution
public import Mathlib.MeasureTheory.Measure.Real
@[expose] public section
namespace FractionalForest
open Finset BigOperators SimpleGraph Set MeasureTheory
noncomputable section

def slotInterval (i:Fin 37) : Set ℝ :=
  Ioo ((i.val:ℝ)/23) (((i.val:ℝ)+1)/23)

def exactArborization (v:BaseVertex) : Set ℝ :=
  ⋃ i ∈ (univ.filter (fun i:Fin 37=>v∈slotForest i)), slotInterval i

theorem slot_point_unique {i j:Fin 37} {α:ℝ}
    (hi:α∈slotInterval i) (hj:α∈slotInterval j) : i=j := by
  apply Fin.ext
  change (i.val:ℝ)/23 < α ∧ α < ((i.val:ℝ)+1)/23 at hi
  change (j.val:ℝ)/23 < α ∧ α < ((j.val:ℝ)+1)/23 at hj
  have hi' : (i.val:ℝ) < (j.val:ℝ)+1 := by linarith [hi.1,hj.2]
  have hj' : (j.val:ℝ) < (i.val:ℝ)+1 := by linarith [hj.1,hi.2]
  have h1 : i.val < j.val+1 := by exact_mod_cast hi'
  have h2 : j.val < i.val+1 := by exact_mod_cast hj'
  omega

theorem slot_subset (i:Fin 37) : slotInterval i⊆Ioo 0 (37/23:ℝ) := by
  intro x hx
  change (i.val:ℝ)/23 < x ∧ x < ((i.val:ℝ)+1)/23 at hx
  have h0 : (0:ℝ) ≤ (i.val:ℝ) := Nat.cast_nonneg _
  have hmax : (i.val:ℝ)+1 ≤ 37 := by exact_mod_cast i.isLt
  constructor <;> linarith [hx.1,hx.2]

theorem slot_measure_real (i:Fin 37) : volume.real (slotInterval i)=(1/23:ℝ) := by
  unfold slotInterval
  rw [Real.volume_real_Ioo_of_le (by linarith)]
  ring

theorem exact_point_mem (v:BaseVertex)(α:ℝ) :
    α∈exactArborization v ↔ ∃ i:Fin 37,v∈slotForest i ∧ α∈slotInterval i := by
  simp [exactArborization]

theorem exact_subset (v:BaseVertex) : exactArborization v⊆Ioo 0 (37/23:ℝ) := by
  intro α h
  obtain ⟨i,_,hi⟩:= (exact_point_mem v α).mp h
  exact slot_subset i hi

theorem exact_arborization_feasible :
    MeasurableArborization baseGraph (37/23:ℝ) exactArborization := by
  refine ⟨by norm_num,?_,?_⟩
  · intro v
    let s : Finset (Fin 37):=univ.filter (fun i=>v∈slotForest i)
    have hmeas : ∀ i:Fin 37, MeasurableSet (slotInterval i) := fun _=>measurableSet_Ioo
    have hd : PairwiseDisjoint (↑s:Set (Fin 37)) slotInterval := by
      intro i _ j _ hij
      apply Set.disjoint_left.mpr
      intro α hi hj
      exact hij (slot_point_unique hi hj)
    have hfinite : ∀ i∈s, volume (slotInterval i)≠⊤ := by
      intro i _
      simp [slotInterval,Real.volume_Ioo]
    have hr : volume.real (exactArborization v)=1 := by
      change volume.real (⋃ i∈s,slotInterval i)=1
      rw [measureReal_biUnion_finset hd (fun i _=>hmeas i) hfinite]
      simp only [slot_measure_real,Finset.sum_const,nsmul_eq_mul]
      rw [slot_coverage v]
      norm_num
    refine ⟨s.nullMeasurableSet_biUnion (fun i _=>(hmeas i).nullMeasurableSet),?_,exact_subset v⟩
    have htop : volume (exactArborization v) ≠ ⊤ :=
      ne_top_of_le_ne_top (by simp [Real.volume_Ioo]) (measure_mono (exact_subset v))
    apply (ENNReal.toReal_eq_toReal_iff' htop (by simp)).mp
    simpa [measureReal_def] using hr
  · intro α
    by_cases hh:∃ i:Fin 37,α∈slotInterval i
    · obtain ⟨i,hi⟩:=hh
      have he : {v:BaseVertex | α∈exactArborization v} = ↑(slotForest i) := by
        ext v
        change α∈exactArborization v ↔ v∈slotForest i
        rw [exact_point_mem]
        constructor
        · rintro ⟨j,hj,hj'⟩
          rwa [slot_point_unique hj' hi] at hj
        · intro hv
          exact ⟨i,hv,hi⟩
      rw [he]
      exact slotForest_acyclic i
    · have he : {v:BaseVertex | α∈exactArborization v} = ∅ := by
        ext v
        change α∈exactArborization v ↔ False
        rw [exact_point_mem]
        exact ⟨fun ⟨i,_,hi⟩=>hh ⟨i,hi⟩,False.elim⟩
      rw [he]
      exact IsAcyclic.of_subsingleton

theorem base_arboricity_exact :
    sourceFractionalVertexArboricity baseGraph = (37/23:ℝ) := by
  apply le_antisymm
  · unfold sourceFractionalVertexArboricity
    apply csInf_le
    · exact ⟨0,fun k hk=>by obtain ⟨φ,hφ⟩:=hk; exact hφ.1.le⟩
    · exact ⟨exactArborization,exact_arborization_feasible⟩
  · exact base_arboricity_lower

theorem fractional_akiyama_watanabe_exact :
    ∃ G : SimpleGraph (Fin 12), StraightLinePlanar G ∧
      (∃ c : Fin 12 → Bool, ∀ a b, G.Adj a b → c a ≠ c b) ∧
      sourceFractionalVertexArboricity G = (37/23:ℝ) :=
  ⟨baseGraph,baseGraph_planar,⟨baseColor,base_adj_color⟩,base_arboricity_exact⟩

#print axioms fractional_akiyama_watanabe_exact
end
end FractionalForest
