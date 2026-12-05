module
public import RootSumKernelDeficitMatrix
public import RootSumKernel
public import RootSumComplexGeometry
public import Mathlib.Algebra.Ring.GeomSum

@[expose] public section
noncomputable section
namespace Erdos1976RootSum
open Matrix Finset
open scoped BigOperators Classical ComplexOrder

/-- Divided difference of z^n, including its continuous value at a
coincident pair, rather than a potentially singular quotient. -/
def dividedPower (n : ℕ) (x y : ℂ) : ℂ :=
  ∑ k∈Finset.range n,x^k*y^(n-1-k)

theorem dividedPower_mul_sub (n : ℕ) (x y : ℂ) :
    dividedPower n x y*(x-y)=x^n-y^n := geom_sum₂_mul x y n

theorem dividedPower_self (n : ℕ) (x : ℂ) :
    dividedPower n x x=(n:ℂ)*x^(n-1) := by
  unfold dividedPower
  have he : ∀k∈Finset.range n,x^k*x^(n-1-k)=x^(n-1) := by
    intro k hk
    rw [←pow_add]
    congr 1
    have hk' := Finset.mem_range.mp hk
    omega
  rw [Finset.sum_congr rfl he,sum_const,card_range,nsmul_eq_mul]

/-- Exact quantitative loss of the second LDL row relative to the
diagonal bound, continuously extended to repeated coordinates. -/
def pairDeficit (n : ℕ) (x y : ℂ) : ℝ :=
  (1-‖x‖^2)*(1-‖y‖^2)*‖dividedPower n x y‖^2

private theorem disk_positive_radius {x : ℂ} (hx : ‖x‖<1) :
    0<1-‖x‖^2 := by
  nlinarith [mul_pos (sub_pos.mpr hx) (show 0<1+‖x‖ by positivity)]

theorem pairDeficit_nonneg (n : ℕ) {x y : ℂ} (hx : ‖x‖<1) (hy : ‖y‖<1) :
    0≤pairDeficit n x y :=
  mul_nonneg (mul_nonneg (disk_positive_radius hx).le (disk_positive_radius hy).le) (sq_nonneg _)

private theorem disk_two_scalar (x y : ℂ) :
    ‖1-y*star x‖^2-(1-‖x‖^2)*(1-‖y‖^2)=‖y-x‖^2 := by
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.star_def,
    Complex.one_re,Complex.one_im,Complex.mul_re,Complex.mul_im,
    Complex.conj_re,Complex.conj_im,Complex.sub_re,Complex.sub_im]
  ring

theorem pair_deficit_scalar (n : ℕ) {x y : ℂ} (hx : ‖x‖<1) (hy : ‖y‖<1)
    (hxy : x≠y) :
    ‖y^n-x^n‖^2*‖(1-y*star x)⁻¹‖^2/
       (‖(1-x*star x)⁻¹‖*‖(1-y*star y)⁻¹‖-‖(1-y*star x)⁻¹‖^2)
      =pairDeficit n x y := by
  let A:=1-‖x‖^2
  let B:=1-‖y‖^2
  let D:=‖1-y*star x‖^2
  let W:=‖y-x‖^2
  have hA : 0<A := disk_positive_radius hx
  have hB : 0<B := disk_positive_radius hy
  have hD : 0<D := sq_pos_of_pos (norm_pos_iff.mpr (disk_denom_ne hy hx))
  have hW : 0<W := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy.symm))
  have hcross : D-A*B=W := disk_two_scalar x y
  have hden : A⁻¹*B⁻¹-D⁻¹=W/(A*B*D) := by
    field_simp [hA.ne',hB.ne',hD.ne'] <;> linarith
  have hxx : ‖(1-x*star x)⁻¹‖=A⁻¹ := by rw [norm_inv,kernel_diagonal x hx]
  have hyy : ‖(1-y*star y)⁻¹‖=B⁻¹ := by rw [norm_inv,kernel_diagonal y hy]
  have hxy' : ‖(1-y*star x)⁻¹‖^2=D⁻¹ := by
    dsimp [D]
    rw [norm_inv,inv_pow]
  have hpow : ‖y^n-x^n‖^2=‖dividedPower n x y‖^2*W := by
    rw [norm_sub_rev (y^n) (x^n),←dividedPower_mul_sub n x y,norm_mul,mul_pow,
      norm_sub_rev x y]
  rw [hxx,hyy,hxy',hpow,hden]
  change ‖dividedPower n x y‖^2*W*D⁻¹/(W/(A*B*D))=
    A*B*‖dividedPower n x y‖^2
  field_simp [hA.ne',hB.ne',hD.ne',hW.ne'] <;> ring

/-- The retained second-pair deficit on distinct open-disk root tuples. -/
theorem kernel_pair_deficit_distinct {m:ℕ}(z:Fin (m+2)→ℂ)
    (hz:∀i,‖z i‖<1)(hinj:Function.Injective z) :
    diskCrossProduct z ≤
      (1-‖z 1‖^(2*(m+2))-pairDeficit (m+2) (z 0) (z 1))*
      (∏ i ∈ ((Finset.univ : Finset (Fin (m+2))).erase 1), (1-‖z i‖^(2*(m+2)))) := by
  let K:=diskKernel z
  let V:=Matrix.vandermonde z
  let A:=V*Vᴴ
  let d:Fin (m+2)→ℂ:=fun i=>z i^(m+2)
  have hA:A.PosDef:=disk_gram_posDef z hinj
  have hK:K.PosDef:=disk_kernel_posDef z hz hinj
  have hd:∀i,‖d i‖≤1:=by
    intro i
    dsimp [d]
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (hz i).le
  have hrel:A=K-Matrix.diagonal d*K*(Matrix.diagonal d)ᴴ:=by
    have h:=disk_kernel_trunc (m:=m+2) z hz
    rw [disk_truncated_vandermonde] at h
    exact h
  have hcon:=disk_det_contraction_second_deficit K A d hK hA hd hrel
  have hdetA:‖A.det‖=‖V.det‖^2:=by
    unfold A
    rw [Matrix.det_mul,Matrix.det_conjTranspose,norm_mul,norm_star]
    ring
  have hC:=disk_cauchy_vandermonde z hz
  change ‖K.det‖*diskCrossProduct z=‖V.det‖^2 at hC
  rw [hdetA,←hC] at hcon
  have hk:0<‖K.det‖:=norm_pos_iff.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mp hK.isUnit).ne_zero
  have hdef :
      ‖d 1-d 0‖^2*‖K 1 0‖^2/(‖K 0 0‖*‖K 1 1‖-‖K 1 0‖^2)=
      pairDeficit (m+2) (z 0) (z 1) :=
    pair_deficit_scalar (m+2) (hz 0) (hz 1)
      (fun h=>Fin.zero_ne_one (hinj h))
  have hnorm (i:Fin (m+2)) : ‖d i‖^2=‖z i‖^(2*(m+2)) := by
    dsimp [d]
    rw [norm_pow,←pow_mul,mul_comm (m+2) 2]
  rw [hdef] at hcon
  simp_rw [hnorm] at hcon
  apply le_of_mul_le_mul_left _ hk
  simpa only [mul_assoc] using hcon

end Erdos1976RootSum
