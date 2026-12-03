module
public import VolumePermutation
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Data.Fin.Tuple.Sort
@[expose] public section
open Finset MeasureTheory Set
open scoped BigOperators ENNReal Affine
namespace AbsoluteVolume
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.style.haveILetI false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option maxHeartbeats 3400000

def entryAffine{D:ℕ}(r:Fin D):Coords (D-1)→ᵃ[ℝ]ℝ:=
  ((LinearMap.proj r).comp (completeLinear D)).toAffineMap+
    AffineMap.const ℝ (Coords (D-1)) (completeOffset D r)

theorem entryAffine_apply{D:ℕ}(r:Fin D)(x:Coords (D-1)):
    entryAffine r x=completeSpectrum x r:=by
  rw [complete_affine]
  change completeLinear D x r+completeOffset D r=completeOffset D r+completeLinear D x r
  ring

def tieAffine{D:ℕ}(r s:Fin D):AffineSubspace ℝ (Coords (D-1)):=
  ({0}:AffineSubspace ℝ ℝ).comap (entryAffine r-entryAffine s)

def vertexCoords{D:ℕ}(r:Fin D):Coords (D-1):=fun i=> if lowIndex i=r then 1 else 0

theorem complete_vertex{D:ℕ}(hD:0< D)(r:Fin D):
    completeSpectrum (vertexCoords r)=fun s=> if s=r then (1:ℝ) else 0:=by
  apply eq_of_first_and_sum hD
  · intro i
    rw [complete_low]
    rfl
  · rw [complete_sum hD]
    simp

/-- A tie of two distinct literal spectral entries is a proper affine
hyperplane, hence has zero Euclidean-coordinate Lebesgue measure. -/
theorem tie_volume_zero{D:ℕ}(hD:0< D){r s:Fin D}(hrs:r≠s):
    volume {x:Coords (D-1)|completeSpectrum x r=completeSpectrum x s}=0:=by
  let A:=tieAffine r s
  have he:{x:Coords (D-1)|completeSpectrum x r=completeSpectrum x s}=(A:Set (Coords (D-1))):=by
    ext x
    change completeSpectrum x r=completeSpectrum x s↔ (entryAffine r-entryAffine s) x ∈ ({0}:AffineSubspace ℝ ℝ)
    rw [AffineSubspace.mem_singleton_iff]
    change completeSpectrum x r=completeSpectrum x s↔entryAffine r x-entryAffine s x=0
    rw [entryAffine_apply,entryAffine_apply,sub_eq_zero]
  have hp:A≠⊤:=by
    intro h
    have x:vertexCoords r∈A:=by rw [h];simp
    have tx:completeSpectrum (vertexCoords r) r=completeSpectrum (vertexCoords r) s:=by
      change vertexCoords r∈{x:Coords (D-1)|completeSpectrum x r=completeSpectrum x s}
      rwa [he]
    rw [complete_vertex hD] at tx
    simp [Ne.symm hrs] at tx
  rw [he]
  exact Measure.addHaar_affineSubspace volume A hp

def ties(D:ℕ):Set (Coords (D-1)):={x|¬Function.Injective (completeSpectrum x)}

theorem ties_volume_zero{D:ℕ}(hD:0< D):volume (ties D)=0:=by
  classical
  let I:Type:= {p:Fin D×Fin D // p.1≠p.2}
  let B:I→Set (Coords (D-1)):=fun p=>{x|completeSpectrum x p.1.1=completeSpectrum x p.1.2}
  have sub:ties D⊆⋃p:I,B p:=by
    intro x hx
    have e:∃r s:Fin D,r≠s∧completeSpectrum x r=completeSpectrum x s:=by
      by_contra h
      apply hx
      intro r s hs
      by_contra hr
      exact h ⟨r,s,hr,hs⟩
    obtain ⟨r,s,h,hs⟩:=e
    exact Set.mem_iUnion.mpr ⟨⟨(r,s),h⟩,hs⟩
  apply measure_mono_null sub
  exact measure_iUnion_null fun p=> tie_volume_zero hD p.property

def descendingChamber(D:ℕ):Set (Coords (D-1)):={x|Antitone (completeSpectrum x)}

theorem descendingChamber_closed(D:ℕ):IsClosed (descendingChamber D):=by
  have e:descendingChamber D=(⋂ r:Fin D,⋂ s:Fin D,⋂ _ : r≤ s,
      {x:Coords (D-1)|completeSpectrum x s≤ completeSpectrum x r}):=by
    ext x;simp [descendingChamber,Antitone]
  rw [e]
  apply isClosed_iInter
  intro r
  apply isClosed_iInter
  intro s
  apply isClosed_iInter
  intro h
  exact isClosed_le ((continuous_apply s).comp (complete_continuous D))
    ((continuous_apply r).comp (complete_continuous D))

/-- For every measurable permutation-invariant subset of the true spectral
simplex, its full volume equals the number of chambers times its ordered
volume. Overlaps of closed chambers are ties and have exactly zero measure. -/
theorem symmetric_chamber_volume{D:ℕ}(hD:0< D)(S:Set (Coords (D-1)))
    (hS:S⊆simplex (D-1))(hm:MeasurableSet S)
    (hinv:∀π:Equiv.Perm (Fin D),permCoords π ⁻¹' S=S):
    volume.real S=(Fintype.card (Equiv.Perm (Fin D)):ℝ)*volume.real (S∩descendingChamber D):=by
  classical
  let F:Equiv.Perm (Fin D)→Set (Coords (D-1)):=fun π=> permCoords π ⁻¹' (S∩descendingChamber D)
  have sub(π:Equiv.Perm (Fin D)):F π⊆S:=by
    intro x hx
    have e:x∈permCoords π ⁻¹' S:=hx.1
    rwa [hinv π] at e
  have uniteq:(⋃π,F π)=S:=by
    ext x
    constructor
    · intro hx
      obtain ⟨π,h⟩:=Set.mem_iUnion.mp hx
      exact sub π h
    · intro hx
      let π:=Tuple.sortDesc (completeSpectrum x)
      refine Set.mem_iUnion.mpr ⟨π,?_⟩
      have hS':permCoords π x∈S:=by
        have e:=hx;rw [←hinv π] at e;exact e
      refine ⟨hS',?_⟩
      change Antitone (completeSpectrum (permCoords π x))
      rw [complete_perm hD]
      exact Tuple.antitone_sortDesc _
  have dis:Pairwise (fun π τ=>AEDisjoint volume (F π) (F τ)):=by
    intro π τ hne
    change volume (F π∩F τ)=0
    apply measure_mono_null _ (ties_volume_zero hD)
    intro x hx
    change ¬Function.Injective (completeSpectrum x)
    intro inj
    have p:Antitone (completeSpectrum (permCoords π x)):=hx.1.2
    have t:Antitone (completeSpectrum (permCoords τ x)):=hx.2.2
    rw [complete_perm hD] at p t
    have e:=Tuple.unique_antitone p t
    apply hne
    ext i
    exact congrArg Fin.val (inj (congrFun e i))
  have nullMeas(π:Equiv.Perm (Fin D)):NullMeasurableSet (F π) volume:=
    ((hm.inter (descendingChamber_closed D).measurableSet).preimage (permCoords_continuous π).measurable).nullMeasurableSet
  have finite(π:Equiv.Perm (Fin D)):volume (F π)≠⊤:=
    measure_ne_top_of_subset ((sub π).trans hS) (simplex_measure_ne_top _)
  have eq:volume.real (⋃π,F π)=∑π,volume.real (F π):=by
    simpa only [Finset.mem_univ,Set.mem_univ,true_and,iUnion_true] using
      (measureReal_biUnion_finset₀ (μ:=volume) (s:=univ) (f:=F)
        (fun a _ b _ hab=> dis hab) (fun b _=> nullMeas b) (fun b _=> finite b))
  rw [uniteq] at eq
  rw [eq]
  simp only [F,permCoords_vol_preimage hD,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

#print axioms tie_volume_zero
#print axioms symmetric_chamber_volume
end
end AbsoluteVolume
