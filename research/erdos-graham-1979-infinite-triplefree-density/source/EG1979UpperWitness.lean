module
public import EG1979Base
public import Mathlib.Order.LiminfLimsup

@[expose] public section
noncomputable section
namespace ErdosGraham1979
open Filter Finset
open scoped Topology

/-- A simple two-interval witness for the second literal 1979/1980
question: upper ordinary density can exceed the maximum natural density. -/
def blockScale (j : ℕ) : ℕ := 64^j

def Block (L n : ℕ) : Prop :=
  (L < n ∧ n ≤ 3*L) ∨ (6*L < n ∧ n ≤ 18*L)

def upperWitness : Set ℕ := {n | ∃ j : ℕ, Block (blockScale j) n}

def upperCutoff (j : ℕ) : ℕ := 18*blockScale j

theorem blockScale_pos (j : ℕ) : 0 < blockScale j := by
  unfold blockScale
  positivity

theorem blockScale_succ (j : ℕ) : blockScale (j+1) = 64*blockScale j := by
  unfold blockScale
  rw [pow_succ,Nat.mul_comm]

theorem blockScale_strictMono : StrictMono blockScale := by
  apply strictMono_nat_of_lt_succ
  intro j
  rw [blockScale_succ]
  have h := blockScale_pos j
  omega

theorem blockScale_ge_succ (j : ℕ) : j+1 ≤ blockScale j := by
  induction j with
  | zero => norm_num [blockScale]
  | succ j ih =>
    have h := blockScale_strictMono (Nat.lt_succ_self j)
    simp only [Nat.succ_eq_add_one] at h ⊢
    omega

theorem blocks_separated {i j : ℕ} (hij : i < j) :
    54*blockScale i < blockScale j := by
  have hs := blockScale_strictMono.monotone (show i+1 ≤ j by omega)
  rw [blockScale_succ] at hs
  have hp := blockScale_pos i
  omega

theorem block_bounds {L n : ℕ} (h : Block L n) : L<n ∧ n≤18*L := by
  rcases h with h|h <;> omega

theorem blocks_same_if_close {i j u v : ℕ}
    (hu : Block (blockScale i) u) (hv : Block (blockScale j) v)
    (huv : u≤v) (hvu : v≤3*u) : i=j := by
  have hui := block_bounds hu
  have hvj := block_bounds hv
  rcases lt_trichotomy i j with h|h|h
  · have hsep := blocks_separated h
    omega
  · exact h
  · have hsep := blocks_separated h
    omega

theorem block_free {L x : ℕ} (hx : Block L x) (hy : Block L (2*x)) :
    ¬ Block L (3*x) := by
  intro hz
  rcases hx with hx|hx
  · by_cases h : x ≤ 2*L
    · rcases hz with hz|hz <;> omega
    · rcases hy with hy|hy <;> omega
  · rcases hz with hz|hz <;> omega

theorem upperWitness_free : TripleFree upperWitness := by
  intro x _ hx
  obtain ⟨i, hi⟩ := hx.1
  obtain ⟨j, hj⟩ := hx.2.1
  obtain ⟨k, hk⟩ := hx.2.2
  have hij : i=j := blocks_same_if_close hi hj (by omega) (by omega)
  have hik : i=k := blocks_same_if_close hi hk (by omega) le_rfl
  subst j
  subst k
  exact block_free hi hj hk

def blockFinset (L : ℕ) : Finset ℕ :=
  Finset.Ioc L (3*L) ∪ Finset.Ioc (6*L) (18*L)

theorem mem_blockFinset {L n : ℕ} : n ∈ blockFinset L ↔ Block L n := by
  simp only [blockFinset,Finset.mem_union,Finset.mem_Ioc,Block]

theorem card_blockFinset (L : ℕ) : (blockFinset L).card = 14*L := by
  have hdis : Disjoint (Finset.Ioc L (3*L)) (Finset.Ioc (6*L) (18*L)) := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx hy
    have h1 := Finset.mem_Ioc.mp hx
    have h2 := Finset.mem_Ioc.mp hy
    omega
  rw [blockFinset,Finset.card_union_of_disjoint hdis,Nat.card_Ioc,Nat.card_Ioc]
  omega

theorem count_upperWitness_lower (j : ℕ) :
    14*blockScale j ≤ count upperWitness (upperCutoff j) := by
  classical
  rw [←card_blockFinset]
  unfold count
  apply Finset.card_le_card
  intro n hn
  have hb := mem_blockFinset.mp hn
  have hbound := block_bounds hb
  refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,?_⟩,?_⟩
  · exact hbound.2
  · exact ⟨j,hb⟩

theorem density_upperCutoff (j : ℕ) :
    (7/9:ℝ) ≤ density upperWitness (upperCutoff j) := by
  have hp : 0 < (blockScale j:ℝ) := by exact_mod_cast blockScale_pos j
  have h : 14*(blockScale j:ℝ) ≤ (count upperWitness (upperCutoff j):ℝ) := by
    exact_mod_cast count_upperWitness_lower j
  have hcut : (upperCutoff j:ℝ)=18*(blockScale j:ℝ) := by simp [upperCutoff]
  unfold density
  rw [hcut]
  apply (le_div_iff₀ (by positivity : 0 < 18*(blockScale j:ℝ))).2
  linarith

theorem upperCutoff_tendsto : Tendsto upperCutoff atTop atTop := by
  apply tendsto_atTop.mpr
  intro N
  filter_upwards [eventually_ge_atTop N] with j hj
  have h := blockScale_ge_succ j
  unfold upperCutoff
  omega

theorem upperWitness_limsup_ge : (7/9:ℝ) ≤ limsup (density upperWitness) atTop := by
  have hb : (atTop : Filter ℕ).IsBoundedUnder (· ≤ ·) (density upperWitness) :=
    isBoundedUnder_of_eventually_le (Eventually.of_forall (density_le_one upperWitness))
  apply le_limsup_of_le hb
  intro b hb
  have h : ∀ᶠ j in atTop, density upperWitness (upperCutoff j) ≤ b :=
    upperCutoff_tendsto.eventually hb
  obtain ⟨j,hj⟩ := h.exists
  exact (density_upperCutoff j).trans hj

theorem upper_density_can_be_larger :
    ∃ A : Set ℕ, TripleFree A ∧ (3/4:ℝ) < limsup (density A) atTop := by
  exact ⟨upperWitness,upperWitness_free,(show (3/4:ℝ)<7/9 by norm_num).trans_le upperWitness_limsup_ge⟩

end ErdosGraham1979
