module
public import FixedChebPrefixBound
public import FitFrozenRarity
public import FitHausdorffTree
public import FitBinaryTree

@[expose] public section
noncomputable section
namespace Erdos1991Cesaro.FixedCheb
open Set Finset MeasureTheory
open scoped ENNReal NNReal BigOperators Classical

/-- Count actual (closed) shell-violating descendants. All bounds are
uniform in the parent and block. The rare event is evaluated at lam/2,
so the loss in the level-four tail estimate is exactly 16. -/
theorem obtain_local_count {a b C : ℝ} (ha : 0<a) (hab : a<b) (hb : b<Real.pi) (hC:1≤C)
    (H : ℕ→ℕ→ℕ→ℝ→ℝ)
    (hsize : ∀k j,1≤j → j≤k → ∀n,2^k≤n → n<2*2^k → ∀t∈Icc a b, |H k j n t|≤C)
    (hlip : ∀k j,1≤j → j≤k → ∀n,2^k≤n → n<2*2^k → ∀s∈Icc a b,∀t∈Icc a b,
      |H k j n t-H k j n s| ≤ (C/rad k j)*|t-s|) :
    ∃ D : ℕ, ∃ P : ℝ, 0<P ∧ ∀d j v : ℕ, 1≤j → v<2^d →
      (((Finset.range (2^(d+(j+delay D j)))).filter (fun w : ℕ =>
        w / 2^(j+delay D j)=v ∧ shellMark a b H D j (d+j) w)).card:ℝ)
       ≤ (P*((2:ℝ)^j)⁻¹*((lam j)⁻¹)^4)*(2:ℝ)^(j+delay D j) := by
  obtain ⟨P,hP,hrare⟩:=dyadic_frozen_rarity a b C ha hab hb hC
  obtain ⟨D,hD⟩:=choose_mark_delay (3*C) a b
  refine ⟨D,16*P,by positivity,?_⟩
  intro d j v hj hv
  have hc : 0≤C:=by linarith
  apply shellMark_fiber_bound hab (by positivity : 0≤3*C) hP.le H D hD d j v hv
  · intro r hr x hx y hy
    exact dyadic_shellPref_lip (d+j) j r hr (H (d+j) j) y x C hc
      (fun n hn hn' => hsize (d+j) j hj (by omega) n hn hn' y hy)
      (fun n hn hn' => hlip (d+j) j hj (by omega) n hn hn' y hy x hx)
  · have hh:=hrare (d+j) j v (by omega) (by simpa using hv) (H (d+j) j)
        (hsize (d+j) j hj (by omega)) (hlip (d+j) j hj (by omega))
        (lam j/2) (half_lam_pos j) (half_lam_le_one j)
    simpa only [Nat.add_sub_cancel] using hh

/-- Every path in the symbolic survivor gives a literal real t at which the
normalized signed sums over all partial endpoints of every dyadic block
are bounded. No independence, no exclusion of grid boundary points. -/
theorem bounded_rows_from_good_paths (u : Data) (a b : ℝ) (hab:a<b)
    (s : ℝ≥0) (hs:0<s) (hs1:s≤1) (C : ℝ) (hC : 0≤C)
    (E : ℕ→ℕ→ℝ→ℝ) (H : ℕ→ℕ→ℕ→ℝ→ℝ)
    (hrow : ∀k n,2^k≤n → n<2*2^k → ∀t∈Icc a b,
      rowEval u n t = E k n t + ∑ j∈Finset.Icc 1 k,Real.cos ((n:ℝ)*t)*H k j n t)
    (hE : ∀k n,2^k≤n → n<2*2^k → ∀t∈Icc a b, |E k n t|≤C)
    (hH : ∀k j,1≤j → j≤k → ∀n,2^k≤n → n<2*2^k → ∀t∈Icc a b, |H k j n t|≤C)
    (D J : ℕ) (S : Set Code) (q : ℝ) (hq:0≤q) (hqs:q≤((1:ℝ)/2)^(s:ℝ))
    (hf:CylinderFloor S q)
    (havoid : ∀p∈S,∀j k,J≤j → j≤k → ¬shellMark a b H D j k (bitIndex p (k+delay D j))) :
    ∃ K : Set ℝ,K⊆Icc a b ∧ (s:ℝ≥0∞)≤dimH K ∧ ∃ M:ℝ,∀t∈K,∀k r:ℕ,r≤2^k →
      |pref (2^k) r (fun n=>rowEval u n t)|≤M := by
  let K := codeAngle a b '' S
  have hK : K⊆Icc a b := by
    rintro _ ⟨p,hp,rfl⟩
    exact codeAngle_mem a b hab p
  refine ⟨K,hK,angular_dim_of_cylinderFloor a b hab s hs hs1 hq hqs hf,C+(J:ℝ)*C+64,?_⟩
  intro t ht k r hr
  have hi:=hK ht
  obtain ⟨p,hp,rfl⟩:=ht
  apply pref_decomp_bound u k r J hr _ (E k) (H k) hC
    (fun n hn hn' => hrow k n hn hn' _ hi) (fun n hn hn'=>hE k n hn hn' _ hi)
    (fun j hj n hn hn'=>hH k j (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2 n hn hn' _ hi)
  intro j hj hjk
  apply le_of_not_gt
  intro hbig
  exact havoid p hp j k hj hjk ⟨_,codeAngle_mem_cell a b hab p (k+delay D j),r,hr,hbig⟩

end Erdos1991Cesaro.FixedCheb
