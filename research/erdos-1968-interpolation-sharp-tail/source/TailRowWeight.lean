module
public import TailBase

@[expose] public section
noncomputable section
namespace Erdos1968Tail
open Set Filter Finset Polynomial MeasureTheory Complex
open scoped Classical BigOperators Topology Polynomial
open Erdos1991Cesaro

theorem rowRawWeight_ne_zero {n : ℕ} (R : Row n) (i : Fin n) :
    rowRawWeight R i ≠ 0 :=
  Lagrange.nodalWeight_ne_zero (node_inj R).injOn (mem_univ i)

theorem rowWeightSum_pos {n : ℕ} (R : Row n) (hn : 0<n) :
    0<rowWeightSum R := by
  unfold rowWeightSum
  apply Finset.sum_pos
  · exact fun i _ => abs_pos.mpr (rowRawWeight_ne_zero R i)
  · exact ⟨⟨0,hn⟩,mem_univ _⟩

theorem rowWeight_pos {n : ℕ} (R : Row n) (i : Fin n) :
    0<rowWeight R i :=
  div_pos (abs_pos.mpr (rowRawWeight_ne_zero R i))
    (rowWeightSum_pos R (Nat.zero_lt_of_lt i.isLt))

theorem rowWeight_sum_one {n : ℕ} (R : Row n) (hn : 0<n) :
    ∑ i, rowWeight R i=1 := by
  unfold rowWeight
  rw [←Finset.sum_div]
  exact div_self (rowWeightSum_pos R hn).ne'

theorem rowSignedWeight_abs {n : ℕ} (R : Row n) (i : Fin n) :
    |rowSignedWeight R i|=rowWeight R i := by
  unfold rowSignedWeight rowWeight
  rw [abs_div,abs_of_pos (rowWeightSum_pos R (Nat.zero_lt_of_lt i.isLt))]

/-- Every polynomial of degree strictly below n-1 has zero signed
barycentric moment, including complex-coefficient resolvent polynomials. -/
theorem rowComplexMoment_zero {n : ℕ} (R : Row n) (hn : 0<n)
    (p : ℂ[X]) (hp : p.natDegree<n-1) :
    ∑ i, (rowSignedWeight R i:ℂ)*p.eval (node R i:ℂ)=0 := by
  let v : Fin n→ℂ := fun i=>(node R i:ℂ)
  have hv : Function.Injective v := fun i j h=>node_inj R (Complex.ofReal_injective h)
  have hp' : p.degree < (↑((Finset.univ : Finset (Fin n)).card):WithBot ℕ) := by
    simp only [Finset.card_univ,Fintype.card_fin]
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree (by exact_mod_cast (show p.natDegree<n by omega))
  have hc := Lagrange.coeff_eq_sum (s:=Finset.univ) (v:=v) (P:=p) hv.injOn hp'
  rw [Finset.card_univ,Fintype.card_fin,Polynomial.coeff_eq_zero_of_natDegree_lt hp] at hc
  have hraw (i : Fin n) : (rowRawWeight R i:ℂ) =
      (∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, (v i-v j))⁻¹ := by
    unfold rowRawWeight Lagrange.nodalWeight
    simp only [Complex.ofReal_prod,Complex.ofReal_inv,Complex.ofReal_sub,v,Finset.prod_inv_distrib]
  have hsum : ∑ i, (rowRawWeight R i:ℂ)*p.eval (v i)=0 := by
    rw [hc]
    apply Finset.sum_congr rfl
    intro i _
    rw [hraw,div_eq_mul_inv,mul_comm]
  calc
    _ = (∑ i, (rowRawWeight R i:ℂ)*p.eval (v i))/(rowWeightSum R:ℂ) := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      simp only [rowSignedWeight,Complex.ofReal_div,v]
      ring
    _ = 0 := by rw [hsum,zero_div]

theorem rowSignedWeight_sum_zero {n : ℕ} (R : Row n) (hn : 1<n) :
    ∑ i, rowSignedWeight R i=0 := by
  have h := rowComplexMoment_zero R (by omega) 1 (by simpa using (show 0<n-1 by omega))
  simp only [Polynomial.eval_one,mul_one] at h
  exact_mod_cast h

theorem rowWeight_add_signed_nonneg {n : ℕ} (R : Row n) (i : Fin n) :
    0≤rowWeight R i+rowSignedWeight R i := by
  rw [←rowSignedWeight_abs]
  linarith [neg_abs_le (rowSignedWeight R i)]

theorem rowWeight_sub_signed_nonneg {n : ℕ} (R : Row n) (i : Fin n) :
    0≤rowWeight R i-rowSignedWeight R i := by
  rw [←rowSignedWeight_abs]
  linarith [le_abs_self (rowSignedWeight R i)]

theorem rowWeight_add_signed_sum_one {n : ℕ} (R : Row n) (hn : 1<n) :
    ∑ i, (rowWeight R i+rowSignedWeight R i)=1 := by
  rw [Finset.sum_add_distrib,rowWeight_sum_one R (by omega),rowSignedWeight_sum_zero R hn,add_zero]

theorem rowWeight_sub_signed_sum_one {n : ℕ} (R : Row n) (hn : 1<n) :
    ∑ i, (rowWeight R i-rowSignedWeight R i)=1 := by
  rw [Finset.sum_sub_distrib,rowWeight_sum_one R (by omega),rowSignedWeight_sum_zero R hn,sub_zero]

theorem rowM_add_rowG {n : ℕ} (R : Row n) (z : ℂ) :
    rowM R z+rowG R z=cauchyTransform (node R) (fun i=>rowWeight R i+rowSignedWeight R i) z := by
  simp only [rowM,rowG,cauchyTransform,Complex.ofReal_add,add_div,Finset.sum_add_distrib]

theorem rowM_sub_rowG {n : ℕ} (R : Row n) (z : ℂ) :
    rowM R z-rowG R z=cauchyTransform (node R) (fun i=>rowWeight R i-rowSignedWeight R i) z := by
  simp only [rowM,rowG,cauchyTransform,Complex.ofReal_sub,sub_div,Finset.sum_sub_distrib]

theorem rowGamma_pos {n : ℕ} (R : Row n) (hn : 0<n) {h : ℝ} (hh : 0<h) (x : ℝ) :
    0<rowGamma R h x := by
  unfold rowGamma
  apply Finset.sum_pos
  · exact fun i _=>div_pos (mul_pos (rowWeight_pos R i) hh) (by positivity)
  · exact ⟨⟨0,hn⟩,mem_univ _⟩

theorem rowGamma_eq_neg_im {n : ℕ} (R : Row n) (h x : ℝ) :
    rowGamma R h x= -(rowM R ((x:ℂ)+(h:ℂ)*Complex.I)).im := by
  simp only [rowGamma,rowM,cauchyTransform,Complex.im_sum,←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Complex.div_im,Complex.ofReal_im,Complex.ofReal_re,Complex.sub_re,Complex.sub_im,
    Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,
    mul_zero,zero_mul,sub_zero,add_zero,zero_add,mul_one,Complex.normSq_apply,zero_div,zero_sub]
  ring

theorem rowGamma_lower {n : ℕ} (R : Row n) (hn : 0<n) {h : ℝ}
    (hh : 0<h) {x : ℝ} (hx : x∈Icc (-1:ℝ) 1) :
    h/(4+h^2) ≤ rowGamma R h x := by
  unfold rowGamma
  calc
    _ = (∑ i, rowWeight R i) * (h/(4+h^2)) := by rw [rowWeight_sum_one R hn,one_mul]
    _ = ∑ i, rowWeight R i*(h/(4+h^2)) := Finset.sum_mul _ _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      have hi := node_mem R i
      have hd : (x-node R i)^2≤4 := by
        have ha : |x-node R i|≤2 := abs_le.mpr ⟨by linarith [hx.1,hi.2],by linarith [hx.2,hi.1]⟩
        have hb := pow_le_pow_left₀ (abs_nonneg _) ha 2
        rw [sq_abs] at hb
        norm_num at hb
        exact hb
      rw [←mul_div_assoc]
      exact div_le_div_of_nonneg_left (mul_nonneg (rowWeight_pos R i).le hh.le)
        (by positivity) (by linarith)

def rowGReal {n : ℕ} (R : Row n) (x : ℝ) : ℝ :=
  ∑ i, rowSignedWeight R i/(x-node R i)

theorem rowG_real_eq {n : ℕ} (R : Row n) (x : ℝ) :
    rowG R (x:ℂ)=(rowGReal R x:ℂ) := by
  simp [rowG,cauchyTransform,rowGReal,Complex.ofReal_sum,Complex.ofReal_div,Complex.ofReal_sub]

theorem rowG_real_ne_zero {n : ℕ} (R : Row n) (hn : 0<n)
    {x : ℝ} (hx : ∀ i : Fin n, x≠node R i) : rowGReal R x≠0 := by
  have h := Lagrange.sum_nodalWeight_mul_inv_sub_ne_zero (s:=Finset.univ) (v:=node R)
    (node_inj R).injOn (fun i _=>hx i) ⟨⟨0,hn⟩,mem_univ _⟩
  have he : rowGReal R x=(∑ i, rowRawWeight R i*(x-node R i)⁻¹)/rowWeightSum R := by
    unfold rowGReal
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    unfold rowSignedWeight
    ring
  rw [he]
  exact div_ne_zero h (rowWeightSum_pos R hn).ne'

def rowInterpolate {n : ℕ} (R : Row n) (v : Fin n→ℝ) : ℝ[X] :=
  Lagrange.interpolate Finset.univ (node R) v

theorem rowInterpolate_admissible {n : ℕ} (R : Row n) (hn : 0<n)
    (v : Fin n→ℝ) (hv : ∀ i, |v i|≤1) : admissibleTail R (rowInterpolate R v) := by
  refine ⟨?_,?_⟩
  · have h := Lagrange.degree_interpolate_lt (s:=Finset.univ) (v:=node R) v (node_inj R).injOn
    simp only [Finset.card_univ,Fintype.card_fin] at h
    unfold rowInterpolate
    by_cases hz : Lagrange.interpolate Finset.univ (node R) v=0
    · simpa [hz] using hn
    · rw [Polynomial.degree_eq_natDegree hz] at h
      exact_mod_cast h
  · intro i
    unfold rowInterpolate
    rw [Lagrange.eval_interpolate_at_node v (node_inj R).injOn (mem_univ i)]
    exact hv i

theorem rowInterpolate_eval_fraction {n : ℕ} (R : Row n) (hn : 0<n)
    (v : Fin n→ℝ) {x : ℝ} (hx : ∀ i : Fin n, x≠node R i) :
    (rowInterpolate R v).eval x =
      (∑ i, rowSignedWeight R i/(x-node R i)*v i)/rowGReal R x := by
  unfold rowInterpolate
  rw [Lagrange.eval_interpolate_not_at_node' v (node_inj R).injOn (fun i _=>hx i)]
  have he₁ : (∑ i, rowSignedWeight R i/(x-node R i)*v i) =
      (∑ i, rowRawWeight R i*(x-node R i)⁻¹*v i)/rowWeightSum R := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    unfold rowSignedWeight
    ring
  have he₂ : rowGReal R x =
      (∑ i, rowRawWeight R i*(x-node R i)⁻¹)/rowWeightSum R := by
    unfold rowGReal
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    unfold rowSignedWeight
    ring
  rw [he₁,he₂]
  simp only [rowRawWeight]
  rw [div_div_div_cancel_right₀ (rowWeightSum_pos R hn).ne']

end Erdos1968Tail
