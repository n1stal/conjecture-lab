module
public import UniCesaroPerturbProducts

@[expose] public section
noncomputable section
set_option maxHeartbeats 400000
namespace Erdos1991Cesaro.Uniform
open Polynomial Finset Real
open scoped BigOperators Classical

theorem perturbed_num_decay {n : ℕ} {a : ℝ} (ha : 0≤a) (ha' : a≤1/4)
    (ξ : Fin n→ℝ) (hξ : ∀ k,|ξ k-chebAngle k|≤a*Real.pi/(n:ℝ))
    {θ : ℝ} (hθ : θ∈Set.Icc (0:ℝ) Real.pi) {i : Fin n}
    (hnear : |θ-chebAngle i|≤Real.pi/(2*(n:ℝ)))
    (hmin : ∀ k : Fin n,|θ-chebAngle i|≤|θ-chebAngle k|) (j : Fin n) :
    angleNum ξ θ j * (1+(n:ℝ)*|θ-ξ j|) ≤
      600 * Real.exp (32*a*(1+Real.log (n:ℝ))) *
        angleDen (@chebAngle n) j := by
  have hn : 0<n:=Nat.zero_lt_of_lt i.isLt
  have hr : 0<(n:ℝ):=by exact_mod_cast hn
  let A := Real.exp (32*a*(1+Real.log (n:ℝ)))
  let D (k:Fin n) := angleDen (@chebAngle n) k
  let P := angleNum ξ θ j
  let Z := 1+(n:ℝ)*|θ-ξ j|
  change P*Z≤600*A*D j
  have hA : 0<A := Real.exp_pos _
  have hD : ∀ k,0<D k:=cheb_angleDen_pos
  have hP : 0≤P:=angleProd_nonneg _ _ _
  have hZ : 0<Z:=by dsimp [Z]; positivity
  have hdistErr : Z ≤ 1+(n:ℝ)*|θ-chebAngle j|+a*Real.pi := by
    have hh:=abs_sub_le θ (chebAngle j) (ξ j)
    rw [abs_sub_comm (chebAngle j) (ξ j)] at hh
    have ht:=mul_le_mul_of_nonneg_left hh hr.le
    have hξ' := (le_div_iff₀ hr).mp (hξ j)
    dsimp [Z]
    linarith
  have hapi : a*Real.pi≤1:=by
    have h:=mul_le_mul_of_nonneg_right ha' Real.pi_pos.le
    linarith [Real.pi_le_four]
  by_cases hij : i=j
  · subst j
    have hnear' : (n:ℝ)*|θ-chebAngle i|≤Real.pi/2:=by
      have h:=(le_div_iff₀ (by positivity : 0<2*(n:ℝ))).mp hnear
      nlinarith
    have hZ4 : Z≤4:=by linarith [Real.pi_le_four]
    have hNum : P≤angleNum (@chebAngle n) θ i*A:=
      perturbed_num_prod_le ha ha' ξ hξ hθ i hmin (Finset.univ.erase i)
        (fun k hk=>(Finset.mem_erase.mp hk).1)
    have hN := cheb_angleNum_le i hθ
    have hP' : P≤(4*D i)*A := hNum.trans
      (mul_le_mul_of_nonneg_right ((hN.trans (mul_le_mul_of_nonneg_right
        Real.pi_le_four (hD i).le))) hA.le)
    calc
      P*Z ≤ ((4*D i)*A)*4 := mul_le_mul hP' hZ4 hZ.le
        (mul_nonneg (mul_nonneg (by norm_num) (hD i).le) hA.le)
      _ ≤ 600*A*D i := by
        have hp:=mul_nonneg hA.le (hD i).le
        nlinarith
  · let s : Finset (Fin n) := (Finset.univ.erase i).erase j
    let d := |θ-chebAngle j|
    let G := |Real.cos θ-Real.cos (chebAngle j)|
    let H := |Real.cos θ-Real.cos (ξ i)|
    let N := angleNum (@chebAngle n) θ i
    have hs : ∀ k∈s,k≠i:=fun k hk=>(Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    have hprod := perturbed_num_prod_le ha ha' ξ hξ hθ i hmin s hs
    have hPsplit : P=H*angleProd ξ θ s:=angleProd_split ξ θ hij
    have hNsplit : N=G*angleProd (@chebAngle n) θ s := by
      dsimp [N,G,s]
      rw [angleProd_split (@chebAngle n) θ (Ne.symm hij),Finset.erase_right_comm (a:=j) (b:=i)]
    have hG : 0≤G := abs_nonneg _
    have hH : 0≤H := abs_nonneg _
    have hN : 0≤N := angleProd_nonneg _ _ _
    have hNG : P*G≤A*N*H := by
      rw [hPsplit,hNsplit]
      have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod hH) hG
      dsimp [A] at *
      linarith
    have hN4 : N≤4*D i:= (cheb_angleNum_le i hθ).trans
      (mul_le_mul_of_nonneg_right Real.pi_le_four (hD i).le)
    have hξrange := perturb_angle_range i ha' (hξ i)
    have hξsmall : |ξ i-chebAngle i|≤Real.pi/(4*(n:ℝ)) := by
      refine (hξ i).trans ?_
      have h:=mul_le_mul_of_nonneg_right ha' Real.pi_pos.le
      have he : Real.pi/(4*(n:ℝ))=(Real.pi/4)/(n:ℝ):=by ring
      rw [he]
      apply (div_le_div_iff_of_pos_right hr).2
      linarith
    have hH12 : H≤12*Real.sin (chebAngle i)/(n:ℝ) :=
      nearest_perturbed_chord hθ ⟨hξrange.1.le,hξrange.2.le⟩ hnear hξsmall
    have hDs:=cheb_angleDen_mul_sin i j
    change D i*Real.sin (chebAngle i)=D j*Real.sin (chebAngle j) at hDs
    have hNG' : P*G≤48*A*(D j*Real.sin (chebAngle j))/(n:ℝ) := by
      calc
        P*G ≤ A*N*H:=hNG
        _ ≤ A*((4*D i)*(12*Real.sin (chebAngle i)/(n:ℝ))) := by
          have h:=mul_le_mul hN4 hH12 hH (mul_nonneg (by norm_num : (0:ℝ)≤4) (hD i).le)
          have hh:=mul_le_mul_of_nonneg_left h hA.le
          linarith
        _ = 48*A*(D i*Real.sin (chebAngle i))/(n:ℝ):=by ring
        _ = _ := by rw [hDs]
    have hd : 0≤d := abs_nonneg _
    have hnd : 1≤(n:ℝ)*d := by
      have he:=nearest_other_distance (i:=i) (k:=j) hmin
      have he' := (div_le_iff₀ (by positivity : 0<2*(n:ℝ))).mp he
      have hW := perturbDist_ge_one hij
      have hp:=mul_le_mul_of_nonneg_left hW Real.pi_pos.le
      have hQ : Real.pi≤d*(2*(n:ℝ)):=by
        dsimp [d]; linarith
      nlinarith [Real.two_le_pi]
    have hZ3 : Z≤3*((n:ℝ)*d):=by
      change Z≤1+(n:ℝ)*d+a*Real.pi at hdistErr
      linarith
    have hch : Real.sin (chebAngle j)*d/Real.pi≤G :=
      cheb_chord_lower hθ.1 hθ.2 (chebAngle_pos j).le (chebAngle_lt_pi j).le
    have hScaled : (P*d*(n:ℝ))*Real.sin (chebAngle j) ≤
        (48*A*Real.pi*D j)*Real.sin (chebAngle j) := by
      calc
        _ = (P*(Real.sin (chebAngle j)*d/Real.pi))*(Real.pi*(n:ℝ)):=by
          field_simp [Real.pi_ne_zero]
        _ ≤ (P*G)*(Real.pi*(n:ℝ)) := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hch hP) (by positivity)
        _ ≤ (48*A*(D j*Real.sin (chebAngle j))/(n:ℝ))*(Real.pi*(n:ℝ)):=
          mul_le_mul_of_nonneg_right hNG' (by positivity)
        _ = _ := by field_simp [hr.ne']
    have hCancel : P*d*(n:ℝ)≤48*A*Real.pi*D j :=
      le_of_mul_le_mul_right hScaled (chebAngle_sin_pos j)
    have hCap : 48*A*Real.pi*D j≤192*A*D j:=by
      have h:=mul_le_mul_of_nonneg_left Real.pi_le_four
        (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤48) hA.le) (hD j).le)
      linarith
    calc
      P*Z ≤ P*(3*((n:ℝ)*d)):=mul_le_mul_of_nonneg_left hZ3 hP
      _ = 3*(P*d*(n:ℝ)):=by ring
      _ ≤ 3*(192*A*D j):=mul_le_mul_of_nonneg_left (hCancel.trans hCap) (by norm_num)
      _ ≤ 600*A*D j:=by nlinarith [mul_nonneg hA.le (hD j).le]

/-- Actual Lagrange weights at arbitrarily perturbed Chebyshev midpoints,
uniformly through both endpoints of the closed interpolation interval. -/
theorem perturb_cardinal_bound :
    ∃ a C : ℝ, 0<a ∧ a<1/4 ∧ 0<C ∧
      ∀ {n : ℕ} (hn:2≤n) (R : Row n) (ξ : Fin n→ℝ),
      (∀i,node R i=Real.cos (ξ i)) →
      (∀i,|ξ i-chebAngle i|≤a*Real.pi/(n:ℝ)) →
      ∀ (θ : ℝ) (hθ : θ∈Set.Icc (0:ℝ) Real.pi) (i : Fin n),
        |(cardPoly R i).eval (Real.cos θ)|≤
          C*(n:ℝ)^(1/8:ℝ)/(1+(n:ℝ)*|θ-ξ i|) := by
  refine ⟨1/2000,600*Real.exp (1/8),by norm_num,by norm_num,by positivity,?_⟩
  intro n hn R ξ hnode hξ θ hθ j
  have hnp : 0<n:=by omega
  obtain ⟨i,hnear,hmin⟩:=exists_cheb_nearest hnp hθ
  let A := Real.exp (32*(1/2000:ℝ)*(1+Real.log (n:ℝ)))
  let B := Real.exp (-64*(1/2000:ℝ)*(1+Real.log (n:ℝ)))
  let D := angleDen (@chebAngle n) j
  let D' := angleDen ξ j
  let P := angleNum ξ θ j
  let Z := 1+(n:ℝ)*|θ-ξ j|
  have hA : 0<A:=Real.exp_pos _
  have hB : 0<B:=Real.exp_pos _
  have hD : 0<D:=cheb_angleDen_pos j
  have hDp : 0<D':=angleDen_pos R ξ hnode j
  have hZ : 0<Z:=by dsimp [Z]; positivity
  have hN : P*Z≤600*A*D:=
    perturbed_num_decay (by norm_num : 0≤(1/2000:ℝ)) (by norm_num)
      ξ hξ hθ hnear hmin j
  have hDen : D*B≤D':=
    perturbed_den_prod_ge (by norm_num : 0≤(1/2000:ℝ)) (by norm_num) ξ hξ j
  have hE : A/B≤Real.exp (1/8)*(n:ℝ)^(1/8:ℝ):=perturb_exp_ratio hnp
  rw [cardPoly_angle_product R ξ hnode]
  change P/D'≤600*Real.exp (1/8)*(n:ℝ)^(1/8:ℝ)/Z
  apply (div_le_div_iff₀ hDp hZ).2
  have hco : 0≤600*(A/B):=by positivity
  calc
    _ ≤ 600*A*D := hN
    _ = (600*(A/B))*(D*B):=by field_simp [hB.ne']
    _ ≤ (600*(A/B))*D':=mul_le_mul_of_nonneg_left hDen hco
    _ ≤ (600*(Real.exp (1/8)*(n:ℝ)^(1/8:ℝ)))*D' :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE (by norm_num)) hDp.le
    _ = _ := by ring

#print axioms perturb_cardinal_bound
end Erdos1991Cesaro.Uniform
