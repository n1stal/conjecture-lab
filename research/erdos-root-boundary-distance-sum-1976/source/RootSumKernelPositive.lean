module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace Erdos1976RootSum
open Matrix Finset Complex Filter
open scoped BigOperators Classical ComplexOrder Topology

/-- Actual complex geometric kernel. -/
def diskKernel {n:ℕ}(z:Fin n→ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of (fun i j=>(1-z i*star (z j))⁻¹)

def diskTruncated {n:ℕ}(z:Fin n→ℂ)(m:ℕ) : Matrix (Fin n) (Fin m) ℂ :=
  Matrix.of (fun i k=>z i^k.val)

theorem disk_kernel_denom_ne {n:ℕ}(z:Fin n→ℂ)(hz:∀i,‖z i‖<1)(i j:Fin n) :
    1-z i*star (z j)≠0 := by
  have h : ‖z i*star (z j)‖<1 := by
    rw [norm_mul,norm_star]
    calc
      _ ≤ ‖z i‖*1 := mul_le_mul_of_nonneg_left (hz j).le (norm_nonneg _)
      _ < _ := by simpa using hz i
  intro he
  have hEq : z i*star (z j)=1 := (sub_eq_zero.mp he).symm
  rw [hEq,norm_one] at h
  exact lt_irrefl _ h

/-- Exact finite geometric telescoping, including m=0. -/
theorem disk_kernel_trunc {n m:ℕ} (z:Fin n→ℂ)(hz:∀i,‖z i‖<1) :
    diskTruncated z m*(diskTruncated z m)ᴴ =
      diskKernel z-Matrix.diagonal (fun i=>z i^m)*diskKernel z*
        (Matrix.diagonal (fun i=>z i^m))ᴴ := by
  ext i j
  rw [Matrix.sub_apply,Matrix.diagonal_conjTranspose,Matrix.mul_diagonal,Matrix.diagonal_mul]
  unfold diskTruncated diskKernel
  rw [Matrix.mul_apply]
  simp only [Matrix.of_apply,Matrix.conjTranspose_apply,star_pow]
  simp_rw [←mul_pow]
  rw [Fin.sum_univ_eq_sum_range]
  let w:=z i*star (z j)
  have hne : 1-w≠0 := disk_kernel_denom_ne z hz i j
  calc
    _=(1-w^m)/(1-w):=(eq_div_iff hne).mpr (geom_sum_mul_neg w m)
    _=_:=by
      rw [div_eq_mul_inv]
      dsimp [w]
      rw [mul_pow, map_pow]
      ring

theorem disk_truncated_vandermonde {n:ℕ}(z:Fin n→ℂ) :
    diskTruncated z n=Matrix.vandermonde z := rfl

/-- Finite geometric Gram matrices converge entrywise on the open disk. -/
theorem disk_kernel_limit {n:ℕ}(z:Fin n→ℂ)(hz:∀i,‖z i‖<1) :
    Tendsto (fun m:ℕ=>diskTruncated z m*(diskTruncated z m)ᴴ)
      atTop (𝓝 (diskKernel z)) := by
  change Tendsto (fun m:ℕ=>fun i:Fin n=>fun j:Fin n=>
    (diskTruncated z m*(diskTruncated z m)ᴴ) i j)
    atTop (𝓝 (fun i:Fin n=>fun j:Fin n=>diskKernel z i j))
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  have he : (fun m : ℕ => (diskTruncated z m * (diskTruncated z m)ᴴ) i j) =
      (fun m : ℕ => diskKernel z i j - z i^m * diskKernel z i j * (star (z j))^m) := by
    funext m
    rw [disk_kernel_trunc z hz, Matrix.sub_apply, Matrix.diagonal_conjTranspose,
      Matrix.mul_diagonal, Matrix.diagonal_mul]
    change diskKernel z i j - z i^m * diskKernel z i j * star (z j^m) = _
    rw [star_pow]
  rw [he]
  have hi := tendsto_pow_atTop_nhds_zero_of_norm_lt_one (hz i)
  have hj := tendsto_pow_atTop_nhds_zero_of_norm_lt_one
    (x:=star (z j)) (by simpa using hz j)
  have hc : Tendsto (fun _ : ℕ=>diskKernel z i j) atTop (𝓝 (diskKernel z i j)) :=
    tendsto_const_nhds
  have h := hc.sub ((hi.mul_const (diskKernel z i j)).mul hj)
  simpa using h

theorem disk_kernel_posSemidef {n:ℕ}(z:Fin n→ℂ)(hz:∀i,‖z i‖<1) :
    (diskKernel z).PosSemidef := by
  exact IsClosed.mem_of_tendsto isClosed_setOfPred_posSemidef
    (disk_kernel_limit z hz)
    (Eventually.of_forall fun m=>Matrix.posSemidef_self_mul_conjTranspose (diskTruncated z m))

theorem disk_gram_posDef {n:ℕ}(z:Fin n→ℂ)(hinj:Function.Injective z) :
    (Matrix.vandermonde z*(Matrix.vandermonde z)ᴴ).PosDef := by
  have h := Matrix.posSemidef_self_mul_conjTranspose (Matrix.vandermonde z)
  apply h.posDef_iff_det_ne_zero.mpr
  rw [Matrix.det_mul,Matrix.det_conjTranspose]
  have hd : (Matrix.vandermonde z).det≠0 :=
    Matrix.det_vandermonde_ne_zero_iff.mpr hinj
  exact mul_ne_zero hd (by simpa using hd)

theorem disk_kernel_posDef {n:ℕ}(z:Fin n→ℂ)(hz:∀i,‖z i‖<1)
    (hinj:Function.Injective z) : (diskKernel z).PosDef := by
  let D := Matrix.diagonal (fun i:Fin n=>z i^n)
  have hK := disk_kernel_posSemidef z hz
  have hD : (D*diskKernel z*Dᴴ).PosSemidef := hK.mul_mul_conjTranspose_same D
  have hG := disk_gram_posDef z hinj
  have he := disk_kernel_trunc (m:=n) z hz
  rw [disk_truncated_vandermonde] at he
  have he' : Matrix.vandermonde z*(Matrix.vandermonde z)ᴴ =
      diskKernel z-D*diskKernel z*Dᴴ := he
  have hsum : Matrix.vandermonde z*(Matrix.vandermonde z)ᴴ+D*diskKernel z*Dᴴ =
      diskKernel z := by rw [he',sub_add_cancel]
  rw [←hsum]
  exact hG.add_posSemidef hD

#print axioms disk_kernel_trunc
#print axioms disk_kernel_posDef
#print axioms disk_gram_posDef

end Erdos1976RootSum
