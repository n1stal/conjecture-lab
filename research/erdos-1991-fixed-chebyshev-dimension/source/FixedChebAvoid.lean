module
public import FixedChebAnnuli
public import FixedChebShellAvoid
public import FitCutset

@[expose] public section
noncomputable section
namespace Erdos1991Cesaro.FixedCheb
open Set Finset MeasureTheory
open scoped ENNReal NNReal BigOperators Classical

/-- Uniformly bounded arbitrary data on the actual Chebyshev triangular array:
all dyadic partial block sums are bounded together on a set of dimension at
least s in every prescribed closed interior angular interval, for every s<1. -/
theorem bounded_rows_dim (u : Data) (hu : BoundedData u) (a b s : ℝ)
    (ha : 0<a) (hab : a<b) (hb : b<Real.pi) (hs : 0<s) (hs' : s<1) :
    ∃ K : Set ℝ,K⊆Icc a b ∧ ENNReal.ofReal s≤dimH K ∧ ∃ M:ℝ,∀t∈K,∀k r:ℕ,r≤2^k →
      |pref (2^k) r (fun n=>rowEval u n t)|≤M := by
  classical
  obtain ⟨C,hC,hann⟩:=actual_annuli u hu ha hab hb
  choose E H hrow hE hH hLip using hann
  let C' := max 1 C
  have hC1 : 1≤C':=le_max_left _ _
  have hCC : C≤C':=le_max_right _ _
  have hsize : ∀k j,1≤j → j≤k → ∀n,2^k≤n → n<2*2^k → ∀t∈Icc a b, |H k j n t|≤C' := by
    intro k j hj hjk n hn hn' t ht
    exact (hH k j (Finset.mem_Icc.mpr ⟨hj,hjk⟩) n hn hn' t ht).trans hCC
  have hlip : ∀k j,1≤j → j≤k → ∀n,2^k≤n → n<2*2^k → ∀y∈Icc a b,∀x∈Icc a b,
      |H k j n x-H k j n y| ≤ (C'/rad k j)*|x-y| := by
    intro k j hj hjk n hn hn' y hy x hx
    apply (hLip k j (Finset.mem_Icc.mpr ⟨hj,hjk⟩) n hn hn' x hx y hy).trans
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hCC (rad_pos k j).le) (abs_nonneg _)
  obtain ⟨D,P,hP,hcnt⟩:=obtain_local_count ha hab hb hC1 H hsize hlip
  let B : MarkRule := shellMark a b H D
  have hc : ∀d j v : ℕ, 1≤j → v<2^d → ((localBad D B j d v).card : ℝ) ≤
      epsMark P j * (2:ℝ)^(lag D j) := by
    intro d j v hj hv
    convert hcnt d j v hj hv using 1 <;> try rfl
  obtain ⟨J,S,q,hq,hqs,hfloor,havoid⟩:=obtain_cylinder_survivor D B P hP hc s hs hs'
  let sn : ℝ≥0 := ⟨s,hs.le⟩
  have hsn : (0:ℝ≥0)<sn := hs
  have hsn1 : sn≤1 := hs'.le
  have res:=bounded_rows_from_good_paths u a b hab sn hsn hsn1 C' (by linarith)
    E H hrow (fun k n hn hn' t ht=>(hE k n hn hn' t ht).trans hCC)
    hsize D J S q hq hqs hfloor havoid
  have he : ENNReal.ofReal s=(sn:ℝ≥0∞) := by
    change ENNReal.ofReal (sn:ℝ)=(sn:ℝ≥0∞)
    exact ENNReal.ofReal_coe_nnreal
  simpa only [he] using res

end Erdos1991Cesaro.FixedCheb
