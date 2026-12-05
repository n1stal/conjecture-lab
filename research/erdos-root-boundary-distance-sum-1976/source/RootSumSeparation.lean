module
public import RootSumComplexGeometry
public import RootSumKernel

@[expose] public section
noncomputable section
namespace Erdos1976RootSum
open Real Finset
open scoped BigOperators

def sinhRatio (n : ℕ) (b : ℝ) := sinh ((n:ℝ)*b)/sinh b

theorem sinhRatio_pos {n : ℕ} (hn : 0<n) {b : ℝ} (hb : 0<b) :
    0<sinhRatio n b := by
  unfold sinhRatio
  exact div_pos (sinh_pos_iff.mpr (mul_pos (by exact_mod_cast hn) hb))
    (sinh_pos_iff.mpr hb)

theorem angular_separation {n : ℕ} (hn : 0<n) (u : Fin n→ℂ) (l : Fin n→ℝ)
    (hu : ∀i,‖u i‖=1) (hl : ∀i,0<l i) :
    pairProd (fun i j=>‖u i-u j‖^2+regU (l i) (l j))≤
      ∏ i,sinhRatio n (l i) := by
  let z : Fin n→ℂ := fun i=>(exp (-l i):ℂ)*u i
  have hzNorm (i : Fin n) : ‖z i‖=exp (-l i) := by
    change ‖(↑(exp (-l i)):ℂ)*u i‖=exp (-l i)
    rw [norm_mul, hu i, mul_one, Complex.norm_of_nonneg (Real.exp_pos _).le]
  have hz (i : Fin n) : ‖z i‖<1 := by
    rw [hzNorm]
    exact Real.exp_lt_one_iff.mpr (neg_neg_of_pos (hl i))
  have hd (i : Fin n) : ‖1-z i*star (z i)‖=1-exp (-2*l i) := by
    rw [kernel_diagonal _ (hz i),hzNorm,pow_two,←Real.exp_add]
    congr 2 <;> ring
  have hnprod (i : Fin n) : ‖z i‖^(2*n)=exp (-2*(n:ℝ)*l i) := by
    rw [hzNorm,←Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hk := variable_kernel z hz
  have he := prod_all_split (fun i j=>‖1-z i*star (z j)‖)
  rw [he] at hk
  simp_rw [hd,hnprod] at hk
  have hp : pairProd (fun i j=>‖1-z i*star (z j)‖*‖1-z j*star (z i)‖)=
      pairProd (fun i j=>‖1-z i*star (z j)‖^2) := by
    apply pairProd_congr
    intro i j _
    rw [kernel_symm (z j) (z i),pow_two]
  rw [hp] at hk
  have hden : 0<(∏ i, (1-exp (-2*l i))) := by
    apply prod_pos
    intro i _
    apply sub_pos.mpr
    apply Real.exp_lt_one_iff.mpr
    linarith [hl i]
  have hpair : pairProd (fun i j=>‖1-z i*star (z j)‖^2)≤
      (∏ i, (1-exp (-2*(n:ℝ)*l i)))/(∏ i, (1-exp (-2*l i))) := by
    apply (le_div_iff₀ hden).mpr
    simpa only [mul_comm] using hk
  have hgeom : pairProd (fun i j=>‖u i-u j‖^2+regU (l i) (l j))=
      pairProd (fun i j=>exp (l i)*exp (l j)*‖1-z i*star (z j)‖^2) := by
    apply pairProd_congr
    intro i j _
    rw [norm_contracted_pair _ _ _ _ (hu i) (hu j),Real.exp_add]
  rw [hgeom,pairProd_mul,pairProd_radial]
  have h := mul_le_mul_of_nonneg_left hpair
    (show 0≤∏ i,exp (l i)^(n-1) from prod_nonneg fun i _=>by positivity)
  apply h.trans_eq
  rw [←Finset.prod_div_distrib,←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [←Real.exp_nat_mul,Nat.cast_sub (show 1≤n by omega),Nat.cast_one,sinh_exp_ratio (hl i)]
  rfl

#print axioms angular_separation

end Erdos1976RootSum
