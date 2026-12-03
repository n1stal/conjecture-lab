module
public import F12Core
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.Analysis.Complex.Basic
@[expose] public section
noncomputable section
open scoped BigOperators Matrix Kronecker
open Matrix
namespace HybridGPT

set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option maxHeartbeats 5000000

abbrev Ket (ι : Type*) := ι → ℂ
abbrev Op (ι : Type*) := Matrix ι ι ℂ
abbrev Q := Fin 2
abbrev P := Fin 4
abbrev QQ := Q × Q
abbrev PP := P × P

def norm2 {ι : Type*} [Fintype ι] (u : Ket ι) : ℝ := ∑ i, Complex.normSq (u i)
def UnitKet {ι : Type*} [Fintype ι] (u : Ket ι) := norm2 u=1

def proj {ι : Type*} (u : Ket ι) : Op ι := fun i j => u i * star (u j)

theorem proj_herm {ι : Type*} (u : Ket ι) : (proj u).IsHermitian := by
  ext i j
  simp [proj, Matrix.conjTranspose_apply, mul_comm]

theorem trace_proj {ι : Type*} [Fintype ι] (u : Ket ι) :
    (proj u).trace = (norm2 u:ℂ) := by
  simp [proj,norm2,Matrix.trace,Complex.mul_conj,Complex.ofReal_sum]

def ktensor {ι κ : Type*} (u : Ket ι) (v : Ket κ) : Ket (ι × κ) :=
  fun ij => u ij.1 * v ij.2

theorem ktensor_unit {ι κ : Type*} [Fintype ι] [Fintype κ]
    {u : Ket ι} {v : Ket κ} (hu : UnitKet u) (hv : UnitKet v) : UnitKet (ktensor u v) := by
  unfold UnitKet norm2 at *
  simp [ktensor, Complex.normSq_mul, Fintype.sum_prod_type, ←Finset.mul_sum, hv, hu]

theorem proj_ktensor {ι κ : Type*} (u : Ket ι) (v : Ket κ) :
    proj (ktensor u v)=proj u ⊗ₖ proj v := by
  ext i j
  simp [proj,ktensor,Matrix.kronecker_apply,star_mul]
  ring

def pauli (p : P) : Op Q := fun i j =>
  if p=0 then if i=j then 1 else 0
  else if p=1 then if i=j then 0 else 1
  else if p=2 then if i=j then 0 else if i=0 then -Complex.I else Complex.I
  else if i=j then if i=0 then 1 else -1 else 0

theorem pauli_herm (p:P) : (pauli p).IsHermitian := by
  ext i j
  fin_cases p <;> fin_cases i <;> fin_cases j <;>
  norm_num [pauli,Matrix.conjTranspose_apply,Complex.star_def]

@[simp] theorem pauli_zero : pauli 0=1 := by
  ext i j
  simp [pauli,Matrix.one_apply]

theorem pauli_orth (p q:P) :
    Matrix.trace (pauli p*pauli q)=if p=q then 2 else 0 := by
  fin_cases p <;> fin_cases q <;>
    norm_num [pauli,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_two,Complex.I_mul_I]

theorem pauli_complete (i j k l:Q) :
    ∑ p : P, pauli p i j * pauli p k l = if i=l ∧ j=k then 2 else 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [pauli,Fin.sum_univ_four,Complex.I_mul_I]

def pauliPair (p:PP) : Op QQ := pauli p.1 ⊗ₖ pauli p.2

theorem pauliPair_herm (p:PP) : (pauliPair p).IsHermitian := by
  unfold pauliPair Matrix.IsHermitian
  rw [Matrix.conjTranspose_kronecker, (pauli_herm p.1).eq, (pauli_herm p.2).eq]

@[simp] theorem pauliPair_zero : pauliPair (0,0)=1 := by
  simp [pauliPair,Matrix.one_kronecker_one]

theorem pauliPair_orth (p q:PP) :
    Matrix.trace (pauliPair p * pauliPair q)=if p=q then 4 else 0 := by
  rcases p with ⟨p₁,p₂⟩
  rcases q with ⟨q₁,q₂⟩
  rw [pauliPair,pauliPair,←Matrix.mul_kronecker_mul,Matrix.trace_kronecker,pauli_orth,pauli_orth]
  by_cases h₁:p₁=q₁ <;> by_cases h₂:p₂=q₂ <;> norm_num [h₁,h₂,Prod.mk.injEq]

theorem pauliPair_complete (i j k l:QQ) :
    ∑ p : PP, pauliPair p i j*pauliPair p k l=if i=l ∧ j=k then 4 else 0 := by
  rcases i with ⟨i₁,i₂⟩; rcases j with ⟨j₁,j₂⟩
  rcases k with ⟨k₁,k₂⟩; rcases l with ⟨l₁,l₂⟩
  simp only [pauliPair,Matrix.kronecker_apply,Fintype.sum_prod_type]
  calc
    _ = ∑ p₁:P, ∑ p₂:P, (pauli p₁ i₁ j₁ * pauli p₁ k₁ l₁) *
      (pauli p₂ i₂ j₂ * pauli p₂ k₂ l₂) := by
        apply Finset.sum_congr rfl; intro p₁ hp₁
        apply Finset.sum_congr rfl; intro p₂ hp₂; ring
    _ = (∑ p₁:P, pauli p₁ i₁ j₁ * pauli p₁ k₁ l₁) *
        (∑ p₂:P, pauli p₂ i₂ j₂ * pauli p₂ k₂ l₂) := by
        rw [Finset.sum_mul_sum]
    _ = _ := by
      rw [pauli_complete,pauli_complete]
      by_cases a:i₁=l₁ <;> by_cases b:j₁=k₁ <;> by_cases c:i₂=l₂ <;> by_cases d:j₂=k₂ <;>
        norm_num [a,b,c,d,Prod.mk.injEq]

/-- Real coordinates in an actual Hermitian Pauli basis, and inverse decoding. -/
structure PauliBasis (ι κ : Type*) [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] where
  pm : κ → Op ι
  d : ℝ
  dpos : 0<d
  herm : ∀ s, (pm s).IsHermitian
  orth : ∀ s t, Matrix.trace (pm s*pm t)=if s=t then (d:ℂ) else 0
  complete : ∀ i j k l, ∑ s, pm s i j*pm s k l=if i=l ∧ j=k then (d:ℂ) else 0

def PB1 : PauliBasis Q P where
  pm:=pauli; d:=2; dpos:=by norm_num
  herm:=pauli_herm
  orth:=by intro s t; simpa using pauli_orth s t
  complete:=by intro i j k l; simpa using pauli_complete i j k l

def PB2 : PauliBasis QQ PP where
  pm:=pauliPair; d:=4; dpos:=by norm_num
  herm:=pauliPair_herm
  orth:=by intro s t; simpa using pauliPair_orth s t
  complete:=by intro i j k l; simpa using pauliPair_complete i j k l

section Generic
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

def coord (B : PauliBasis ι κ) (A : Op ι) : Vec κ :=
  fun s => (Matrix.trace (A*B.pm s)).re

def decode (B : PauliBasis ι κ) (x : Vec κ) : Op ι :=
  ∑ s, (((x s/B.d):ℝ):ℂ) • B.pm s

theorem trace_herm_mul_real {A C : Op ι} (hA : A.IsHermitian) (hC : C.IsHermitian) :
    (((Matrix.trace (A*C)).re:ℝ):ℂ)=Matrix.trace (A*C) := by
  have hs : star (Matrix.trace (A*C)) = Matrix.trace (A*C) := by
    rw [←Matrix.trace_conjTranspose,Matrix.conjTranspose_mul,hA.eq,hC.eq,Matrix.trace_mul_comm]
  apply Complex.ext
  · simp
  · have hh := congrArg Complex.im hs
    simp [Complex.star_def] at hh
    simp; linarith

theorem decode_herm (B : PauliBasis ι κ) (x : Vec κ) :
    (decode B x).IsHermitian := by
  unfold decode Matrix.IsHermitian
  rw [Matrix.conjTranspose_sum]
  apply Finset.sum_congr rfl
  intro s hs
  simp [Matrix.conjTranspose_smul, B.herm s |>.eq, Complex.star_def]

theorem coord_decode (B : PauliBasis ι κ) (x : Vec κ) : coord B (decode B x)=x := by
  funext t
  unfold coord decode
  rw [Finset.sum_mul]
  simp only [Matrix.smul_mul,Matrix.trace_sum,Matrix.trace_smul,B.orth]
  rw [Finset.sum_eq_single t]
  · simp [B.dpos.ne']
  · intro s hs hne
    simp [hne]
  · simp

theorem decode_coord (B : PauliBasis ι κ) {A : Op ι} (hA : A.IsHermitian) :
    decode B (coord B A)=A := by
  ext i j
  have hd : (B.d:ℂ)≠0 := by exact_mod_cast B.dpos.ne'
  simp only [decode,coord,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Complex.ofReal_div]
  simp_rw [trace_herm_mul_real hA (B.herm _)]
  have h₁ : ∑ s, Matrix.trace (A*B.pm s) / (B.d:ℂ) * B.pm s i j =
      (∑ s, Matrix.trace (A*B.pm s)*B.pm s i j)/(B.d:ℂ) := by
    simp only [div_eq_mul_inv,Finset.sum_mul]
    apply Finset.sum_congr rfl; intro s hs; ring
  rw [h₁]
  have h₂ : ∑ s, Matrix.trace (A*B.pm s)*B.pm s i j =
      ∑ k, ∑ l, A k l * (∑ s, B.pm s l k * B.pm s i j) := by
    simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro l hl
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s hs; ring
  rw [h₂]
  simp_rw [B.complete]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp [hd]
    · intro l hl hne
      simp [hne,Ne.symm hne]
    · simp
  · intro k hk hne
    apply Finset.sum_eq_zero
    intro l hl; simp [hne,Ne.symm hne]
  · simp

def coordL (B : PauliBasis ι κ) : Op ι →ₗ[ℝ] Vec κ where
  toFun := coord B
  map_add' A C := by funext s; simp [coord,add_mul, Complex.add_re]
  map_smul' r A := by funext s; simp [coord, Matrix.smul_mul, Complex.real_smul, Complex.mul_re]

def decodeL (B : PauliBasis ι κ) : Vec κ →ₗ[ℝ] Op ι where
  toFun := decode B
  map_add' x y := by
    ext i j; simp [decode,add_div,Finset.sum_add_distrib,add_mul,Complex.ofReal_add]
  map_smul' t x := by
    ext i j; simp [decode,Finset.mul_sum,Complex.real_smul,Complex.ofReal_mul]
    apply Finset.sum_congr rfl; intro s hs; ring

end Generic

def qcoord (u:Ket Q) : Vec P := coord PB1 (proj u)
def qqcoord (u:Ket QQ) : Vec PP := coord PB2 (proj u)

theorem qcoord_zero (u:Ket Q) : qcoord u 0=norm2 u := by
  simp [qcoord,coord,PB1,trace_proj]

theorem qqcoord_zero (u:Ket QQ) : qqcoord u (0,0)=norm2 u := by
  simp [qqcoord,coord,PB2,trace_proj]

theorem qcoord_tensor (u:Ket Q) (v:Ket Q) :
    qqcoord (ktensor u v) = tensor (qcoord u) (qcoord v) := by
  ext ⟨s,t⟩
  simp only [qqcoord,qcoord,coord,PB1,PB2,proj_ktensor,pauliPair,tensor]
  rw [← Matrix.mul_kronecker_mul,Matrix.trace_kronecker,
    ←trace_herm_mul_real (proj_herm u) (pauli_herm s),
    ←trace_herm_mul_real (proj_herm v) (pauli_herm t)]
  simp [Complex.mul_re]

theorem qcoord_components (u:Ket Q) :
    qcoord u 1=2*((u 0).re*(u 1).re+(u 0).im*(u 1).im) ∧
    qcoord u 2=2*((u 0).re*(u 1).im-(u 0).im*(u 1).re) ∧
    qcoord u 3=Complex.normSq (u 0)-Complex.normSq (u 1) := by
  constructor
  · simp [qcoord,coord,PB1,pauli,proj,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_two,
      Complex.star_def,Complex.mul_re,Complex.mul_im]; ring
  constructor
  · simp [qcoord,coord,PB1,pauli,proj,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_two,
      Complex.star_def,Complex.mul_re,Complex.mul_im]; ring
  · simp [qcoord,coord,PB1,pauli,proj,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_two,
      Complex.star_def,Complex.mul_re,Complex.mul_im,Complex.normSq_apply]; ring

theorem qcoord_sphere (u:Ket Q) (hu: UnitKet u) :
    qcoord u 1^2+qcoord u 2^2+qcoord u 3^2=1 := by
  obtain ⟨h1,h2,h3⟩:=qcoord_components u
  have h : Complex.normSq (u 0)+Complex.normSq (u 1)=1 := by
    simpa [UnitKet,norm2,Fin.sum_univ_two] using hu
  rw [h1,h2,h3]
  simp only [Complex.normSq_apply] at h ⊢
  nlinarith [sq_nonneg ((u 0).re),mul_self_nonneg (u 0).im,
    congrArg (fun x:ℝ => x^2) h]

#print axioms decode_coord
#print axioms qcoord_tensor
end HybridGPT
