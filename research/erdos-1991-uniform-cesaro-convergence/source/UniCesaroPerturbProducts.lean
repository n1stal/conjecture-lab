module
public import UniCesaroPerturbFactors

@[expose] public section
noncomputable section
set_option maxHeartbeats 400000
namespace Erdos1991Cesaro.Uniform
open Polynomial Finset Real
open scoped BigOperators Classical

def angleProd {n : ℕ} (ξ : Fin n→ℝ) (θ : ℝ) (s : Finset (Fin n)) : ℝ :=
  ∏ k ∈ s, |Real.cos θ-Real.cos (ξ k)|

def angleDen {n : ℕ} (ξ : Fin n→ℝ) (i : Fin n) : ℝ :=
  angleProd ξ (ξ i) (Finset.univ.erase i)

def angleNum {n : ℕ} (ξ : Fin n→ℝ) (θ : ℝ) (i : Fin n) : ℝ :=
  angleProd ξ θ (Finset.univ.erase i)

theorem angleProd_nonneg {n : ℕ} (ξ : Fin n→ℝ) (θ : ℝ) (s : Finset (Fin n)) :
    0≤angleProd ξ θ s := by
  unfold angleProd
  exact Finset.prod_nonneg (fun _ _=>abs_nonneg _)

theorem angleDen_pos {n : ℕ} (R : Row n) (ξ : Fin n→ℝ)
    (hnode : ∀i,node R i=Real.cos (ξ i)) (i : Fin n) : 0<angleDen ξ i := by
  unfold angleDen angleProd
  apply Finset.prod_pos
  intro k hk
  rw [abs_pos,sub_ne_zero,←hnode i,←hnode k]
  exact fun h => (Finset.mem_erase.mp hk).1 ((node_inj R h).symm)

theorem cardPoly_angle_product {n : ℕ} (R : Row n) (ξ : Fin n→ℝ)
    (hnode : ∀i,node R i=Real.cos (ξ i)) (θ : ℝ) (i : Fin n) :
    |(cardPoly R i).eval (Real.cos θ)|=angleNum ξ θ i / angleDen ξ i := by
  unfold cardPoly Lagrange.basis angleNum angleDen angleProd
  simp only [Polynomial.eval_prod,Lagrange.basisDivisor,Polynomial.eval_mul,
    Polynomial.eval_C,Polynomial.eval_sub,Polynomial.eval_X,Finset.abs_prod,
    abs_mul,abs_inv,hnode,Finset.prod_mul_distrib,Finset.prod_inv_distrib,div_eq_mul_inv]
  ring

theorem cheb_angleDen_pos {n : ℕ} (i : Fin n) :
    0<angleDen (@chebAngle n) i :=
  angleDen_pos (chebRow n) chebAngle chebRow_node i

theorem cheb_angleNum_le {n : ℕ} (i : Fin n) {θ : ℝ}
    (hθ : θ∈Set.Icc (0:ℝ) Real.pi) :
    angleNum (@chebAngle n) θ i ≤ Real.pi*angleDen (@chebAngle n) i := by
  have h:=cheb_weight_bound i hθ.1 hθ.2
  rw [cardPoly_angle_product (chebRow n) chebAngle chebRow_node] at h
  exact (div_le_iff₀ (cheb_angleDen_pos i)).mp h

theorem cheb_angleDen_mul_sin {n : ℕ} (i j : Fin n) :
    angleDen (@chebAngle n) i *Real.sin (chebAngle i)=
      angleDen (@chebAngle n) j *Real.sin (chebAngle j) := by
  have hEq : ∀ k : Fin n, |(chebNodal n).derivative.eval (node (chebRow n) k)|=
      angleDen (@chebAngle n) k := by
    intro k
    unfold chebNodal angleDen angleProd
    rw [Lagrange.eval_nodal_derivative_eval_node_eq (Finset.mem_univ k),
      Lagrange.eval_nodal,Finset.abs_prod]
    simp only [chebRow_node]
  have h : ∀ k : Fin n, |(chebPoly n).leadingCoeff| *
      (angleDen (@chebAngle n) k *Real.sin (chebAngle k))=(n:ℝ) := by
    intro k
    have he:=chebPoly_deriv_abs_sin k
    rw [chebPoly_derivative_eq_nodal,Polynomial.eval_mul,Polynomial.eval_C,
      abs_mul,hEq k] at he
    linarith
  exact mul_left_cancel₀ (abs_ne_zero.mpr (chebPoly_lead_ne_zero n)) ((h i).trans (h j).symm)

theorem angleProd_split {n : ℕ} (ξ : Fin n→ℝ) (θ : ℝ) {i j:Fin n}
    (hij : i≠j) :
    angleNum ξ θ j =
      |Real.cos θ-Real.cos (ξ i)| * angleProd ξ θ ((Finset.univ.erase i).erase j) := by
  unfold angleNum angleProd
  have hi : i∈(Finset.univ : Finset (Fin n)).erase j :=
    Finset.mem_erase.mpr ⟨hij,Finset.mem_univ _⟩
  rw [Finset.erase_right_comm (a:=i) (b:=j)]
  exact (Finset.mul_prod_erase _ _ hi).symm

theorem perturbed_num_prod_le {n : ℕ} {a : ℝ} (ha : 0≤a) (ha' : a≤1/4)
    (ξ : Fin n→ℝ) (hξ : ∀ k,|ξ k-chebAngle k|≤a*Real.pi/(n:ℝ))
    {θ : ℝ} (hθ : θ∈Set.Icc (0:ℝ) Real.pi) (i : Fin n)
    (hmin : ∀ k : Fin n, |θ-chebAngle i|≤|θ-chebAngle k|)
    (s : Finset (Fin n)) (hs : ∀ k∈s,k≠i) :
    angleProd ξ θ s ≤ angleProd (@chebAngle n) θ s *
      Real.exp (32*a*(1+Real.log (n:ℝ))) := by
  have hn : 0<n:=Nat.zero_lt_of_lt i.isLt
  have hnr : 0<(n:ℝ):=by exact_mod_cast hn
  have h0 : 0≤a*Real.pi/(n:ℝ):=by positivity
  have hp : angleProd ξ θ s ≤ angleProd (@chebAngle n) θ s *
      Real.exp (∑ k ∈ s,8*a*perturbWeight i k) := by
    rw [Real.exp_sum]
    unfold angleProd
    rw [←Finset.prod_mul_distrib]
    apply Finset.prod_le_prod₀ (fun _ _=>abs_nonneg _)
    intro k hk
    have hD : 0<perturbDist i k :=
      lt_of_lt_of_le zero_lt_one (perturbDist_ge_one (Ne.symm (hs k hk)))
    have hR:=perturb_angle_range k ha' (hξ k)
    simpa only [perturbWeight] using perturb_chord_upper k ha hD hθ hθ
      ⟨hR.1.le,hR.2.le⟩ (by simpa using h0) (hξ k)
      (nearest_other_distance (i:=i) (k:=k) hmin)
  refine hp.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
    (angleProd_nonneg _ _ _))
  rw [←Finset.mul_sum]
  have hsum:=perturbWeight_sum hn i s hs
  have hh:=mul_le_mul_of_nonneg_left hsum (show 0≤8*a by positivity)
  linarith

theorem perturbed_den_prod_ge {n : ℕ} {a : ℝ} (ha : 0≤a) (ha' : a≤1/48)
    (ξ : Fin n→ℝ) (hξ : ∀ k,|ξ k-chebAngle k|≤a*Real.pi/(n:ℝ))
    (i : Fin n) :
    angleDen (@chebAngle n) i*Real.exp (-64*a*(1+Real.log (n:ℝ))) ≤
      angleDen ξ i := by
  have hn : 0<n:=Nat.zero_lt_of_lt i.isLt
  have hnr : 0<(n:ℝ):=by exact_mod_cast hn
  have ha4 : a≤1/4:=by linarith
  let s : Finset (Fin n) := Finset.univ.erase i
  have hs : ∀ k∈s,k≠i:=fun k hk=>(Finset.mem_erase.mp hk).1
  have hp : angleDen (@chebAngle n) i*
      Real.exp (∑ k ∈ s,-16*a*perturbWeight i k)≤angleDen ξ i := by
    unfold angleDen
    change angleProd (@chebAngle n) (chebAngle i) s*
      Real.exp (∑ k ∈ s,-16*a*perturbWeight i k) ≤angleProd ξ (ξ i) s
    rw [Real.exp_sum]
    unfold angleProd
    rw [←Finset.prod_mul_distrib]
    apply Finset.prod_le_prod₀ (fun _ _=>by positivity)
    intro k hk
    have hD1:=perturbDist_ge_one (Ne.symm (hs k hk))
    have hD : 0<perturbDist i k:=lt_of_lt_of_le zero_lt_one hD1
    have hW:=perturbWeight_le_three (Ne.symm (hs k hk))
    have hI0 : 0≤(perturbDist i k)⁻¹:=by positivity
    have hE0:=perturbEdge_nonneg k
    have hI3 : (perturbDist i k)⁻¹≤3:=by unfold perturbWeight at hW; linarith
    have hE3 : perturbEdge k≤3:=by unfold perturbWeight at hW; linarith
    have hIa : 8*a*(perturbDist i k)⁻¹≤1/2 := by
      have h:=mul_le_mul_of_nonneg_left hI3 (show 0≤8*a by positivity)
      linarith
    have hEa : 8*a*perturbEdge k≤1/2 :=by
      have h:=mul_le_mul_of_nonneg_left hE3 (show 0≤8*a by positivity)
      linarith
    have ri:=perturb_angle_range i ha4 (hξ i)
    have rk:=perturb_angle_range k ha4 (hξ k)
    have hdist : Real.pi*perturbDist i k/(2*(n:ℝ))≤|chebAngle i-chebAngle k| := by
      rw [chebAngle_abs_difference]
      unfold perturbDist
      have he : Real.pi* |(i.val:ℝ)-(k.val:ℝ)|/(2*(n:ℝ))=
        (Real.pi* |(i.val:ℝ)-(k.val:ℝ)|/(n:ℝ))/2:=by ring
      rw [he]
      linarith [show 0≤Real.pi* |(i.val:ℝ)-(k.val:ℝ)|/(n:ℝ) by positivity]
    simpa only [perturbWeight] using perturb_chord_lower k ha hD hEa hIa
      ⟨(chebAngle_pos i).le,(chebAngle_lt_pi i).le⟩
      ⟨ri.1.le,ri.2.le⟩ ⟨rk.1.le,rk.2.le⟩ (hξ i) (hξ k) hdist
  refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
    (angleProd_nonneg _ _ _)) hp
  rw [←Finset.mul_sum]
  have hsum:=perturbWeight_sum hn i s hs
  have hh:=mul_le_mul_of_nonpos_left hsum (show -16*a≤0 by linarith)
  linarith

theorem perturb_exp_ratio {n : ℕ} (hn : 0<n) :
    Real.exp (32*(1/2000:ℝ)*(1+Real.log (n:ℝ))) /
      Real.exp (-64*(1/2000:ℝ)*(1+Real.log (n:ℝ))) ≤
      Real.exp (1/8)*(n:ℝ)^(1/8:ℝ) := by
  have hnR : 0<(n:ℝ):=by exact_mod_cast hn
  have hn1 : 1≤(n:ℝ):=by exact_mod_cast hn
  rw [←Real.exp_sub,Real.rpow_def_of_pos hnR,←Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith [Real.log_nonneg hn1]

end Erdos1991Cesaro.Uniform
