module

public import Hub

@[expose] public section

namespace CazenaveRank
set_option linter.unusedSectionVars false
open PolyCert Finset Matrix SimpleGraph
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

variable (hpos : ∀ v : V, 0<G.degree v) (D : ℕ)
variable (h1 : 1≤D) (h54 : D≤54) (hdeg : ∀ v, G.degree v≤D)
variable (P : V → Prop) [DecidablePred P] (σ : Equiv.Perm (Subtype P))
variable (hσ : ∀ v : Subtype P, G.Adj v.val (σ v).val)

include hpos h1 h54 hdeg σ hσ in
theorem cover_uniform_finite :
    (Fintype.card (Subtype P):ℝ)*c D +
      (Fintype.card {v // ¬P v}:ℝ)*h D ≤ 2*randic G := by
  have H := cover_constant G hpos (show 0<D by omega) hdeg P σ hσ (c D)
    (fun v => pair_lb G hpos D h1 h54 hdeg v.val (σ v).val)
  have hp := mul_le_mul_of_nonneg_left (inv_sqrt_lb D h1 h54)
    (show 0≤(Fintype.card {v // ¬P v}:ℝ) by positivity)
  have eq : (Fintype.card {v // ¬P v}:ℝ)/Real.sqrt (D:ℝ)=(Fintype.card {v // ¬P v}:ℝ)*(1/Real.sqrt (D:ℝ)) := by ring
  rw [eq] at H
  linarith only [H,hp]

include hpos h1 h54 hdeg σ hσ in
theorem cover_hub_in (w : Subtype P) (hw : G.degree w.val=D) :
    (Fintype.card (Subtype P):ℝ)*c D +
      (Fintype.card {v // ¬P v}:ℝ)*h D + 2*(b D-c D) ≤ 2*randic G := by
  classical
  have hi : b D ≤ pairCharge G D w.val (σ w).val :=
    hub_pair_left G hpos D h1 h54 _ _ hw
  have hj : b D≤pairCharge G D (σ.symm w).val (σ (σ.symm w)).val := by
    rw [σ.apply_symm_apply, pair_symm G]
    exact hub_pair_left G hpos D h1 h54 _ _ hw
  have hij : w≠σ.symm w := by
    intro he
    have ha := hσ (σ.symm w)
    rw [σ.apply_symm_apply,←he] at ha
    exact (G.ne_of_adj ha) rfl
  have hs := sum_two_gain (fun v : Subtype P => pairCharge G D v.val (σ v).val)
    (c D) (b D) (fun v => pair_lb G hpos D h1 h54 hdeg v.val (σ v).val) w (σ.symm w) hij hi hj
  have ho : ∀ v : {v // ¬P v}, h D ≤ root G v.val / Real.sqrt (D:ℝ) := by
    intro v
    exact (inv_sqrt_lb D h1 h54).trans
      (div_le_div_of_nonneg_right (root_ge_one G hpos v.val) (Real.sqrt_nonneg _))
  have hh := sum_le_sum (s:=(univ : Finset {v // ¬P v})) (fun v _ => ho v)
  rw [sum_const, card_univ, nsmul_eq_mul] at hh
  have HC := cover_charge G hpos (show 0<D by omega) hdeg P σ hσ
  linarith only [hs,hh,HC]

include hpos h1 h54 hdeg σ hσ in
theorem cover_hub_out (w : {v // ¬P v}) (hw : G.degree w.val=D) :
    (Fintype.card (Subtype P):ℝ)*c D +
      (Fintype.card {v // ¬P v}:ℝ)*h D + (1-h D) ≤ 2*randic G := by
  classical
  have hc := sum_le_sum (s:=(univ : Finset (Subtype P)))
    (fun v _ => pair_lb G hpos D h1 h54 hdeg v.val (σ v).val)
  rw [sum_const,card_univ,nsmul_eq_mul] at hc
  have ho : ∀ v : {v // ¬P v}, h D ≤ root G v.val / Real.sqrt (D:ℝ) := by
    intro v
    exact (inv_sqrt_lb D h1 h54).trans
      (div_le_div_of_nonneg_right (root_ge_one G hpos v.val) (Real.sqrt_nonneg _))
  have hw' : 1 ≤ root G w.val / Real.sqrt (D:ℝ) := by
    unfold root
    rw [hw,div_self (ne_of_gt (Real.sqrt_pos.2 (by exact_mod_cast (show 0<D by omega))))]
  have hs := sum_one_gain (fun v : {v // ¬P v} => root G v.val/Real.sqrt (D:ℝ)) (h D) 1 ho w hw'
  have HC := cover_charge G hpos (show 0<D by omega) hdeg P σ hσ
  linarith only [hc,hs,HC]

end CazenaveRank

