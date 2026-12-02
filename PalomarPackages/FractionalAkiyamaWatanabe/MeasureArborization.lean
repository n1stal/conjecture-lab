module
public import FractionalCover
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Data.Fintype.EquivFin
@[expose] public section
namespace FractionalForest

open Finset BigOperators SimpleGraph MeasureTheory Set
noncomputable section

/-- Literal source measurable fractional arborization. NullMeasurableSet
    includes the completion of Borel sets for Lebesgue measure. -/
def MeasurableArborization {V:Type*} (G:SimpleGraph V) (k:ℝ)
    (φ:V→Set ℝ) : Prop :=
  0<k ∧ (∀v, NullMeasurableSet (φ v) volume ∧ volume (φ v)=1 ∧ φ v ⊆ Ioo 0 k) ∧
  ∀ α:ℝ, (G.induce {v | α∈φ v}).IsAcyclic

def sourceFractionalVertexArboricity {V:Type*} (G:SimpleGraph V) : ℝ :=
  sInf {k | ∃ φ:V→Set ℝ, MeasurableArborization G k φ}

theorem source_weighted_bound {V:Type*} [Fintype V] [DecidableEq V]
    (G:SimpleGraph V) (w:V→ℕ) (B k:ℝ) (φ:V→Set ℝ)
    (hB:∀ s:Finset V, (G.induce (↑s:Set V)).IsAcyclic → ForestWeight w s≤B)
    (hφ:MeasurableArborization G k φ) :
    (∑v,(w v:ℝ))≤B*k := by
  classical
  let f : V→ℝ→ℝ := fun v => (φ v).indicator (fun _ => (w v:ℝ))
  let g : ℝ→ℝ := (Ioo (0:ℝ) k).indicator (fun _=>B)
  have hfi : ∀v, Integrable (f v) volume := by
    intro v
    apply (integrable_indicator_iff₀ (hφ.2.1 v).1).2
    exact integrableOn_const (by rw [(hφ.2.1 v).2.1]; simp)
  have hgi : Integrable g volume := by
    apply (integrable_indicator_iff measurableSet_Ioo).2
    exact integrableOn_const (by rw [Real.volume_Ioo]; simp)
  have hsum : Integrable (fun α=>∑v,f v α) volume :=
    integrable_finsetSum univ (fun v _=>hfi v)
  have hle : ∀ α, (∑v,f v α)≤g α := by
    intro α
    by_cases hi:α∈Ioo (0:ℝ) k
    · have hs : (↑(univ.filter (fun v=>α∈φ v)):Set V) = {v|α∈φ v} := by ext; simp
      have hh := hB (univ.filter (fun v=>α∈φ v)) (by rw [hs]; exact hφ.2.2 α)
      simpa [f,g,Set.indicator_of_mem hi,ForestWeight,Finset.sum_filter,Set.indicator_apply] using hh
    · have hnone : ∀v,α∉φ v := fun v hv=>hi ((hφ.2.1 v).2.2 hv)
      simp [f,g,hi,hnone]
  have hm := integral_mono hsum hgi hle
  rw [integral_finsetSum univ (fun v _=>hfi v)] at hm
  have hval : ∀ v, (∫ α, f v α)= (w v:ℝ) := by
    intro v
    change (∫ α, (φ v).indicator (fun _=>(w v:ℝ)) α) = (w v:ℝ)
    rw [integral_indicator₀ (hφ.2.1 v).1, setIntegral_const, measureReal_def,
      (hφ.2.1 v).2.1]
    simp
  have hgval : (∫ α, g α)=B*k := by
    change (∫ α, (Ioo (0:ℝ) k).indicator (fun _=>B) α) = B*k
    rw [integral_indicator_const B measurableSet_Ioo, Real.volume_real_Ioo_of_le hφ.1.le]
    simp [mul_comm]
  rw [hgval] at hm
  simpa [hval] using hm

theorem source_feasible {V:Type*} [Fintype V] (G:SimpleGraph V) :
    ∃ k:ℝ, ∃ φ:V→Set ℝ, MeasurableArborization G k φ := by
  classical
  let e := Fintype.equivFin V
  let a : V→ℝ := fun v => ((e v).val:ℝ)
  let φ : V→Set ℝ := fun v => Ioo (a v) (a v+1)
  let k : ℝ := (Fintype.card V:ℝ)+1
  have ha0 : ∀ v,0≤a v := by intro v; dsimp [a]; positivity
  have hak : ∀ v,a v+1≤k := by
    intro v
    have h : (e v).val < Fintype.card V := (e v).isLt
    have hr : ((e v).val:ℝ) ≤ (Fintype.card V:ℝ) := by exact_mod_cast h.le
    dsimp [a,k]
    linarith
  refine ⟨k,φ,by dsimp [k]; positivity,?_,?_⟩
  · intro v
    refine ⟨measurableSet_Ioo.nullMeasurableSet,?_,?_⟩
    · dsimp [φ]
      rw [Real.volume_Ioo]
      simp
    · intro x hx
      exact ⟨lt_of_le_of_lt (ha0 v) hx.1,lt_of_lt_of_le hx.2 (hak v)⟩
  · intro α
    have hsame : ∀ u v:V, α∈φ u → α∈φ v → u=v := by
      intro u v hu hv
      apply e.injective
      apply Fin.ext
      have h1 : a u<a v+1 := lt_trans hu.1 hv.2
      have h2 : a v<a u+1 := lt_trans hv.1 hu.2
      change ((e u).val:ℝ) < ((e v).val:ℝ)+1 at h1
      change ((e v).val:ℝ) < ((e u).val:ℝ)+1 at h2
      have h1' : (e u).val < (e v).val+1 := by exact_mod_cast h1
      have h2' : (e v).val < (e u).val+1 := by exact_mod_cast h2
      omega
    have he : G.induce {v | α∈φ v} = ⊥ := by
      ext u v
      have huv : u=v := Subtype.ext (hsame u.val v.val u.property v.property)
      subst v
      simp
    rw [he]
    exact isAcyclic_bot

theorem source_fractional_lower_bound {V:Type*} [Fintype V] [DecidableEq V]
    (G:SimpleGraph V) (w:V→ℕ) (B:ℝ) (hpos:0<B)
    (hB:∀ s:Finset V, (G.induce (↑s:Set V)).IsAcyclic → ForestWeight w s≤B) :
    (∑ v,(w v:ℝ))/B ≤ sourceFractionalVertexArboricity G := by
  unfold sourceFractionalVertexArboricity
  apply le_csInf
  · obtain ⟨k,φ,hφ⟩:=source_feasible G
    exact ⟨k,φ,hφ⟩
  · rintro k ⟨φ,hφ⟩
    apply (div_le_iff₀ hpos).2
    simpa [mul_comm] using source_weighted_bound G w B k φ hB hφ

#print axioms source_fractional_lower_bound
end
end FractionalForest
