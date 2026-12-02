module

public import Charge
public import GraphCharge
public import RankCover

@[expose] public section

namespace CazenaveRank
set_option linter.unusedSectionVars false
open Finset Matrix SimpleGraph
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem card_irrel (W : Type*) (f g : Fintype W) :
    @Fintype.card W f = @Fintype.card W g := by
  rw [Subsingleton.elim f g]

/-- The real adjacency matrix, including its zero diagonal. -/
def adjacency : Matrix V V ℝ := fun v u => if G.Adj v u then 1 else 0

lemma adjacency_hermitian : (adjacency G).IsHermitian := by
  apply Matrix.isHermitian_iff_isSymm.mpr
  unfold Matrix.IsSymm
  ext i j
  simp [adjacency, G.adj_comm]

lemma randic_nonneg : 0 ≤ randic G := by
  unfold randic row weight
  apply div_nonneg _ (by norm_num)
  apply Finset.sum_nonneg
  intro v _
  apply Finset.sum_nonneg
  intro u _
  exact div_nonneg zero_le_one (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

/-- For orders at least 55 the rank bound is stronger than the conjecture; no search. -/
theorem largeOrder (hpos : ∀ v : V, 0 < G.degree v)
    (hn : 55 ≤ Fintype.card V) :
    (3/2:ℝ)*Real.sqrt ((adjacency G).rank:ℝ) ≤ randic G := by
  classical
  let r := (adjacency G).rank
  let n := Fintype.card V
  let D := n-1
  let h := Real.sqrt (D:ℝ)
  let s := Real.sqrt (r:ℝ)
  have hnr : r≤n := (adjacency G).rank_le_card_height
  have hn' : 55≤n := hn
  by_cases hr0 : r=0
  · change (3/2:ℝ)*s ≤ randic G
    have hs : s=0 := by simp [s,hr0]
    rw [hs,mul_zero]
    exact randic_nonneg G
  have hr : 0<r := Nat.pos_of_ne_zero hr0
  have hrR : (0:ℝ)<r := by exact_mod_cast hr
  have hD : 0<D := by dsimp [D]; omega
  have hDn : (D:ℝ) = (n:ℝ)-1 := by dsimp [D]; rw [Nat.cast_sub (show 1≤n by omega),Nat.cast_one]
  have hdeg : ∀ v : V,G.degree v≤D := by intro v; dsimp [D,n]; exact Nat.le_sub_one_of_lt (G.degree_lt_card_verts v)
  have hh : h^2=(n:ℝ)-1 := by
    dsimp [h]
    rw [Real.sq_sqrt (by positivity),hDn]
  have hs : s^2=(r:ℝ) := Real.sq_sqrt (by positivity)
  have hhp : 0<h := Real.sqrt_pos.2 (by exact_mod_cast hD)
  have hb : 22/3≤h := by
    have hnR : (55:ℝ)≤n := by exact_mod_cast hn'
    have hnon : 0≤h := hhp.le
    nlinarith
  obtain ⟨S,hS,σ,hσ⟩ := rank_cover_matrix (adjacency G) (adjacency_hermitian G)
  let P : V → Prop := fun v => v∈S
  have hσ' : ∀ v : Subtype P, G.Adj v.val (σ v).val := by
    intro v
    have hv := hσ v
    unfold adjacency at hv
    by_contra hn
    rw [G.adj_comm] at hn
    simp [hn] at hv
  have hc : Fintype.card (Subtype P)=r := by
    change Fintype.card S = r
    simpa using hS
  have hcc : Fintype.card {v // ¬P v}=n-r := by rw [Fintype.card_subtype_compl,hc]
  let c : ℝ := (3*s-((n:ℝ)-(r:ℝ))/h)/(r:ℝ)
  have hpair : ∀ v : Subtype P, c≤pairCharge G D v.val (σ v).val := by
    intro v
    let x := root G v.val
    let y := root G (σ v).val
    let z := Real.sqrt (x*y)
    have hx : 1≤x := root_ge_one G hpos v.val
    have hy : 1≤y := root_ge_one G hpos (σ v).val
    have hxy : 1≤x*y := by nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)]
    have hz : 1≤z := by
      dsimp [z]
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt hxy
    have hzpos : 0<z := by linarith
    have hsz : z^2=x*y := Real.sq_sqrt (by linarith)
    have h₁ := symm_pair x y (1/h) z hx hy (by positivity) hzpos hsz
    have h₂ := large_order_scalar (r:ℝ) (n:ℝ) h s z hrR hs hh hz hb
    have h₃ : c ≤ 1/z^2 + (z-1/z)/h := by
      dsimp [c]
      apply (div_le_iff₀ hrR).mpr
      linarith only [h₂]
    apply h₃.trans
    have he : pairCharge G D v.val (σ v).val =
        1/(x*y)+((x-1/x)+(y-1/y))*(1/h)/2 := by
      dsimp [pairCharge,weight,x,y,h]
      ring
    rw [he]
    simpa only [div_eq_mul_inv,one_mul] using h₁
  have H := cover_constant G hpos hD hdeg P σ hσ' c hpair
  have H' : (r:ℝ)*c + ((n-r:ℕ):ℝ)/h ≤ 2*randic G := by
    rw [← hcc,← hc]
    convert H using 1
    dsimp [h]
    congr 1
    congr 1
    congr 1
    exact card_irrel _ _ _
  rw [Nat.cast_sub hnr] at H' 
  change (3/2:ℝ)*s ≤ randic G
  have eq : (r:ℝ)*c = 3*s-((n:ℝ)-(r:ℝ))/h := by
    dsimp [c]
    field_simp
  change (r:ℝ)*c+((n:ℝ)-(r:ℝ))/h ≤ _ at H'
  linarith
end CazenaveRank
#print axioms CazenaveRank.largeOrder

