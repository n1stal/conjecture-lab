module
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import FixedChebKernelBase
public import Mathlib.Topology.Order.Compact
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Convert
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases

@[expose] public section
noncomputable section
namespace Erdos1991Cesaro.FixedCheb.Dyadic
open Set Finset MeasureTheory
open scoped BigOperators Classical

/-- Left endpoint and step of the real dyadic partition of [a,a+L]. -/
def step (L : ℝ) (d : ℕ) : ℝ := L/(2:ℝ)^d
def edge (a L : ℝ) (d w : ℕ) : ℝ := a+(w:ℝ)*step L d
def cell (a L : ℝ) (d w : ℕ) : Set ℝ := Icc (edge a L d w) (edge a L d (w+1))
def halfcell (a L : ℝ) (d w : ℕ) : Set ℝ := Ico (edge a L d w) (edge a L d (w+1))

theorem step_pos {L : ℝ} (hL : 0<L) (d : ℕ) : 0<step L d := by
  unfold step; positivity

theorem step_add (L : ℝ) (d j : ℕ) :
    (2:ℝ)^j*step L (d+j)=step L d := by
  unfold step
  rw [pow_add]
  field_simp <;> ring

theorem edge_succ (a L : ℝ) (d w : ℕ) :
    edge a L d (w+1)=edge a L d w+step L d := by
  unfold edge
  push_cast
  ring

theorem edge_mono (a : ℝ) {L : ℝ} (hL : 0<L) (d : ℕ) {u v : ℕ} (h : u≤v) :
    edge a L d u≤edge a L d v := by
  unfold edge
  have hcast : (u:ℝ)≤(v:ℝ) := by exact_mod_cast h
  have hm := mul_le_mul_of_nonneg_right hcast (step_pos hL d).le
  linarith

theorem edge_block (a L : ℝ) (d j p : ℕ) :
    edge a L (d+j) (p*2^j)=edge a L d p := by
  unfold edge
  push_cast
  rw [mul_assoc, step_add]

theorem cell_sub_parent (a : ℝ) {L : ℝ} (hL : 0<L) (d j w : ℕ) :
    cell a L (d+j) w ⊆ cell a L d (w/2^j) := by
  set p:=w/2^j with hp
  have h₁ : p*2^j≤w := Nat.div_mul_le_self .. 
  have h₂ : w<(p+1)*2^j :=
    (Nat.div_lt_iff_lt_mul (by positivity : 0<2^j)).mp (by omega)
  intro x hx
  constructor
  · rw [←edge_block a L d j p]
    exact (edge_mono a hL (d+j) h₁).trans hx.1
  · rw [←edge_block a L d j (p+1)]
    exact hx.2.trans (edge_mono a hL (d+j) (Nat.succ_le_of_lt h₂))

theorem cell_osc (a : ℝ) {L : ℝ} (hL : 0<L) (d w : ℕ) {x y : ℝ}
    (hx : x∈cell a L d w) (hy : y∈cell a L d w) : |x-y|≤step L d := by
  obtain ⟨hl,hu⟩:=hx
  obtain ⟨hl',hu'⟩:=hy
  rw [edge_succ] at hu hu'
  rw [abs_le]
  constructor <;> linarith

theorem halfcell_sub_cell (a L : ℝ) (d w : ℕ) : halfcell a L d w ⊆ cell a L d w :=
  fun _ h => ⟨h.1,h.2.le⟩

theorem halfcell_volume (a : ℝ) {L : ℝ} (hL : 0<L) (d w : ℕ) :
    volume.real (halfcell a L d w)=step L d := by
  unfold halfcell
  rw [Real.volume_real_Ico_of_le (edge_mono a hL d (by omega)),edge_succ]
  ring

theorem halfcells_disjoint (a : ℝ) {L : ℝ} (hL : 0<L) (d : ℕ) {u v : ℕ}
    (h : u≠v) : Disjoint (halfcell a L d u) (halfcell a L d v) := by
  rw [Set.disjoint_left]
  intro x hu hv
  rcases Nat.lt_or_gt_of_ne h with h | h
  · exact (hu.2.trans_le (edge_mono a hL d h)).not_ge hv.1
  · exact (hv.2.trans_le (edge_mono a hL d h)).not_ge hu.1

theorem halfcell_union_volume (a : ℝ) {L : ℝ} (hL : 0<L) (d : ℕ) (S : Finset ℕ) :
    volume.real (⋃ w∈S, halfcell a L d w)=(S.card:ℝ)*step L d := by
  rw [measureReal_biUnion_finset (μ:=volume) (fun u _ v _ h => halfcells_disjoint a hL d h)
    (fun _ _ => measurableSet_Ico) (fun _ _ => by simp [halfcell,Real.volume_Ico])]
  simp [halfcell_volume a hL, nsmul_eq_mul]


theorem canonical_cell (a b : ℝ) (d w : ℕ) :
    Erdos1991Cesaro.FixedCheb.cell a b d w = cell a (b-a) d w := by
  unfold Erdos1991Cesaro.FixedCheb.cell cell edge step
  congr 1 <;> push_cast <;> ring

theorem canonical_sub_Icc {a b : ℝ} (hab:a<b) {d v : ℕ} (hv:v<2^d) :
    Erdos1991Cesaro.FixedCheb.cell a b d v ⊆ Set.Icc a b := by
  rw [canonical_cell]
  have h:=cell_sub_parent a (sub_pos.mpr hab) 0 d v
  simpa [Nat.div_eq_of_lt hv,cell,edge,step] using h

/-- Count a family of closed marked descendants using half-open cell volume.
A single common endpoint may have two binary addresses; both marks remain. -/
theorem rare_fiber (a : ℝ) {L : ℝ} (hL : 0<L) (d j p : ℕ) (S : Finset ℕ)
    (bad : Set ℝ) (eps : ℝ) (hn : 0≤eps)
    (hbad : ∀w∈S, halfcell a L (d+j) w ⊆ bad)
    (hrare : volume bad ≤ ENNReal.ofReal (eps*step L d)) :
    (S.card:ℝ) ≤ eps*(2:ℝ)^j := by
  have hsub : (⋃w∈S, halfcell a L (d+j) w) ⊆ bad :=
    Set.iUnion₂_subset hbad
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top ((measure_mono hsub).trans hrare)
  change volume.real (⋃w∈S, halfcell a L (d+j) w) ≤ _ at h
  rw [halfcell_union_volume a hL, ENNReal.toReal_ofReal (mul_nonneg hn (step_pos hL d).le),
      ←step_add L d j, ←mul_assoc] at h
  exact le_of_mul_le_mul_right h (step_pos hL (d+j))

end Erdos1991Cesaro.FixedCheb.Dyadic
