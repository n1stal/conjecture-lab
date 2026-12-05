module
public import RootSumKernelContraction
public import RootSumKernelPositive
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section
noncomputable section
namespace Erdos1976RootSum
open Matrix Finset Complex
open scoped BigOperators Classical ComplexOrder
set_option maxHeartbeats 600000

lemma disk_denom_ne {x y:ℂ}(hx:‖x‖<1) (hy:‖y‖<1):
    1-x*star y≠0:=by
  intro h
  have he: x*star y=1:=(sub_eq_zero.mp h).symm
  have hn:=congrArg norm he
  rw [norm_mul,norm_star,norm_one] at hn
  have hprod:‖x‖*‖y‖<1:=by
    calc
      _≤‖x‖*1:=mul_le_mul_of_nonneg_left hy.le (norm_nonneg _)
      _<1:=by simpa using hx
  linarith

/-- Scalar first-pivot elimination identity for the actual Cauchy kernel. -/
lemma disk_cauchy_pivot {x y a:ℂ}(hx:‖x‖<1) (hy:‖y‖<1) (ha:‖a‖<1):
    (1-x*star y)⁻¹-((1-x*star a)⁻¹*(1-a*star y)⁻¹)/(1-a*star a)⁻¹ =
      ((x-a)/(1-x*star a))*(1-x*star y)⁻¹*star ((y-a)/(1-y*star a)):=by
  have hxy:=disk_denom_ne hx hy
  have hxa:=disk_denom_ne hx ha
  have hay:=disk_denom_ne ha hy
  have haa:=disk_denom_ne ha ha
  simp only [star_div₀,star_sub,star_mul',star_one,star_star]
  have hay':1-star y*a≠0:=by simpa only [mul_comm (star y) a] using hay
  simp only [mul_comm (star y) a]
  field_simp [hxy,hxa,hay,hay',haa] <;> ring

lemma disk_det_pivot {n:ℕ}(A:Matrix (Fin (n+1)) (Fin (n+1)) ℂ)
    (ha:A 0 0≠0):
    A.det=A 0 0*(Matrix.of (fun i j:Fin n=>
      A i.succ j.succ-(A i.succ 0*A 0 j.succ)/(A 0 0))).det:=by
  let L:Matrix (Fin (n+1)) (Fin (n+1)) ℂ:=Matrix.of (fun i j=>
    if i=j then 1 else if j=0 then -(A i 0)/(A 0 0) else 0)
  have hL:L.IsLowerTriangular:=by
    intro i j hij
    have h:i<j:=hij
    have h1:i≠j:=ne_of_lt h
    have h2:j≠0:=by intro he;subst j;exact (not_lt_of_ge (Fin.zero_le i)) h
    simp [L,h1,h2]
  have hLd:L.det=1:=by
    rw [Matrix.det_of_isLowerTriangular L hL]
    simp [L]
  let W:=L*A
  have hW0 (j:Fin (n+1)):W 0 j=A 0 j:=by
    unfold W
    rw [Matrix.mul_apply,Fin.sum_univ_succ]
    have hh : ∀ x : Fin n, (0 : Fin (n+1)) ≠ x.succ :=
      fun x => (Fin.succ_ne_zero x).symm
    simp [L,hh]
  have hWs (i:Fin n) (j:Fin (n+1)):
      W i.succ j=A i.succ j-(A i.succ 0*A 0 j)/(A 0 0):=by
    unfold W
    rw [Matrix.mul_apply,Fin.sum_univ_succ]
    simp only [L,Matrix.of_apply,Fin.succ_ne_zero,if_false,if_true,Fin.succ_inj,
      ite_mul,one_mul,zero_mul]
    simp
    ring
  have hwcol (i:Fin n):W i.succ 0=0:=by
    rw [hWs]
    field_simp [ha] <;> ring
  calc
    A.det=W.det:=by unfold W;rw [Matrix.det_mul,hLd,one_mul]
    _=W 0 0*(W.submatrix Fin.succ Fin.succ).det:=by
      rw [Matrix.det_succ_column_zero,Fin.sum_univ_succ]
      simp [hwcol,Fin.succAbove_zero]
    _=_:=by
      have hsub : W.submatrix Fin.succ Fin.succ = Matrix.of (fun i j : Fin n =>
          A i.succ j.succ-(A i.succ 0*A 0 j.succ)/(A 0 0)) := by
        ext i j
        exact hWs i j.succ
      rw [hW0,hsub]

def diskCrossProduct {n:ℕ}(z:Fin n→ℂ):ℝ:=
  ∏i,∏j,‖1-z i*star (z j)‖

lemma disk_cross_symmetric (x y:ℂ):‖1-x*star y‖=‖1-y*star x‖:=by
  rw [←norm_star (1-x*star y)]
  simp [mul_comm]

lemma disk_cross_succ {n:ℕ}(z:Fin (n+1)→ℂ):
    diskCrossProduct z=‖1-z 0*star (z 0)‖*
      (∏i:Fin n,‖1-z i.succ*star (z 0)‖)^2*
      diskCrossProduct (z∘Fin.succ):=by
  let D (i j:Fin (n+1)):=‖1-z i*star (z j)‖
  change (∏i,∏j,D i j)=D 0 0*(∏i:Fin n,D i.succ 0)^2*_
  have houter:(∏i,∏j,D i j)=(∏j,D 0 j)*(∏i:Fin n,∏j,D i.succ j):=
    Fin.prod_univ_succ _
  have hfirst:(∏j,D 0 j)=D 0 0*(∏j:Fin n,D 0 j.succ):=Fin.prod_univ_succ _
  have htail:(∏i:Fin n,∏j,D i.succ j)=
      ∏i:Fin n,D i.succ 0*(∏j:Fin n,D i.succ j.succ):=by
    apply Finset.prod_congr rfl
    intro i _
    exact Fin.prod_univ_succ _
  rw [houter,hfirst,htail,Finset.prod_mul_distrib]
  have he:(∏j:Fin n,D 0 j.succ)=(∏j:Fin n,D j.succ 0):=by
    apply Finset.prod_congr rfl
    intro j _
    exact disk_cross_symmetric _ _
  rw [he]
  unfold diskCrossProduct
  simp only [Function.comp_apply,D]
  ring

lemma disk_vandermonde_succ {n:ℕ}(z:Fin (n+1)→ℂ):
    ‖(Matrix.vandermonde z).det‖=
      (∏i:Fin n,‖z i.succ-z 0‖)*‖(Matrix.vandermonde (z∘Fin.succ)).det‖:=by
  rw [Matrix.det_vandermonde,Matrix.det_vandermonde,Fin.prod_univ_succ]
  simp only [Fin.prod_Ioi_zero,Fin.prod_Ioi_succ,Function.comp_apply,norm_mul,norm_prod]

lemma disk_kernel_det_succ {n:ℕ}(z:Fin (n+1)→ℂ) (hz:∀i,‖z i‖<1):
    ‖(diskKernel z).det‖=
      ‖1-z 0*star (z 0)‖⁻¹*
      ((∏i:Fin n,‖z i.succ-z 0‖)/(∏i:Fin n,‖1-z i.succ*star (z 0)‖))^2*
      ‖(diskKernel (z∘Fin.succ)).det‖:=by
  have h0:(diskKernel z) 0 0≠0:=inv_ne_zero (disk_denom_ne (hz 0) (hz 0))
  let f:Fin n→ℂ:=fun i=>(z i.succ-z 0)/(1-z i.succ*star (z 0))
  let K:=diskKernel (z∘Fin.succ)
  have hp:Matrix.of (fun i j:Fin n=>(diskKernel z) i.succ j.succ-
        ((diskKernel z) i.succ 0*(diskKernel z) 0 j.succ)/(diskKernel z) 0 0)=
          Matrix.diagonal f*K*(Matrix.diagonal f)ᴴ:=by
    ext i j
    rw [Matrix.diagonal_conjTranspose,Matrix.mul_diagonal,Matrix.diagonal_mul]
    exact disk_cauchy_pivot (hz i.succ) (hz j.succ) (hz 0)
  rw [disk_det_pivot _ h0,hp,Matrix.det_mul,Matrix.det_mul,Matrix.det_conjTranspose,
    Matrix.det_diagonal,norm_mul,norm_mul,norm_mul,norm_star,norm_prod]
  have hf:(∏i:Fin n,‖f i‖)=(∏i:Fin n,‖z i.succ-z 0‖)/
      (∏i:Fin n,‖1-z i.succ*star (z 0)‖):=by
    simp only [f,norm_div,Finset.prod_div_distrib]
  have h00 : ‖(diskKernel z) 0 0‖ = ‖1-z 0*star (z 0)‖⁻¹ := by
    change ‖(1-z 0*star (z 0))⁻¹‖ = _
    rw [norm_inv]
  rw [hf,h00]
  ring

/-- Literal Cauchy/Vandermonde determinant identity, proved by first-pivot
elimination. Valid even when some of the points coincide. -/
theorem disk_cauchy_vandermonde {n:ℕ}(z:Fin n→ℂ) (hz:∀i,‖z i‖<1):
    ‖(diskKernel z).det‖*diskCrossProduct z=‖(Matrix.vandermonde z).det‖^2:=by
  induction n with
  | zero=>simp [diskKernel,diskCrossProduct]
  | succ n ih=>
    have h0:‖1-z 0*star (z 0)‖≠0:=norm_ne_zero_iff.mpr (disk_denom_ne (hz 0) (hz 0))
    have hden:(∏i:Fin n,‖1-z i.succ*star (z 0)‖)≠0:=
      Finset.prod_ne_zero_iff.mpr (fun i _=>norm_ne_zero_iff.mpr (disk_denom_ne (hz i.succ) (hz 0)))
    rw [disk_kernel_det_succ _ hz,disk_cross_succ,disk_vandermonde_succ]
    have hi:=ih (z∘Fin.succ) (fun i=>hz i.succ)
    calc
      _=(∏i:Fin n,‖z i.succ-z 0‖)^2*
          (‖(diskKernel (z∘Fin.succ)).det‖*diskCrossProduct (z∘Fin.succ)):=by
        let a : ℝ := ‖1-z 0*star (z 0)‖
        let b : ℝ := ∏ i : Fin n, ‖1-z i.succ*star (z 0)‖
        let c : ℝ := ∏ i : Fin n, ‖z i.succ-z 0‖
        let d : ℝ := ‖(diskKernel (z∘Fin.succ)).det‖
        let e : ℝ := diskCrossProduct (z∘Fin.succ)
        change a⁻¹*(c/b)^2*d*(a*b^2*e)=c^2*(d*e)
        have ha:a≠0:=h0
        have hb:b≠0:=hden
        field_simp [ha,hb] <;> ring
      _=_:=by rw [hi];ring

#print axioms disk_cauchy_vandermonde
end Erdos1976RootSum
