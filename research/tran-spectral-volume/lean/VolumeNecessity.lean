module
public import VolumeProfile
@[expose] public section
open Finset Matrix Complex
open scoped BigOperators ComplexConjugate ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace AbsoluteVolume
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.style.haveILetI false
set_option linter.unnecessarySimpa false
set_option maxHeartbeats 2800000
variable {J:Type*}[Fintype J][DecidableEq J]

def permMat(π:Equiv.Perm J):Matrix J J ℂ:=fun i j=>if i=π j then 1 else 0

theorem permMat_star(π:Equiv.Perm J):(permMat π)ᴴ=permMat π.symm:=by
  ext i j
  change star (if j=π i then (1:ℂ) else 0)=if i=π.symm j then 1 else 0
  have e:j=π i ↔ i=π.symm j:=by
    constructor
    · intro h;rw [h,π.symm_apply_apply]
    · intro h;rw [h,π.apply_symm_apply]
  by_cases hh:j=π i
  · rw [ite_eq_left hh,ite_eq_left (e.mp hh),star_one]
  · have hh':¬i=π.symm j:=fun z=>hh (e.mpr z)
    rw [ite_eq_right hh,ite_eq_right hh',star_zero]

theorem permMat_mul(π τ:Equiv.Perm J):
    permMat π*permMat τ=permMat (τ.trans π):=by
  ext i j
  rw [Matrix.mul_apply]
  change (∑k, (if i=π k then (1:ℂ) else 0)*(if k=τ j then 1 else 0))=if i=π (τ j) then 1 else 0
  rw [Finset.sum_eq_single (τ j)]
  · simp
  · intro k _ hk;simp [hk]
  · simp

def permUnitary(π:Equiv.Perm J):unitary (Matrix J J ℂ):=⟨permMat π,by
  constructor
  · change (permMat π)ᴴ*permMat π=1
    rw [permMat_star,permMat_mul]
    ext i j
    simp [permMat,Matrix.one_apply]
  · change permMat π*(permMat π)ᴴ=1
    rw [permMat_star,permMat_mul]
    ext i j
    simp [permMat,Matrix.one_apply]⟩

theorem perm_diag(π:Equiv.Perm J)(l:J→ℂ):
    (permMat π)ᴴ*diagonal l*permMat π=diagonal (fun i=>l (π i)):=by
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal]
  change (∑k,star (if k=π i then (1:ℂ) else 0)*l k*(if k=π j then 1 else 0))=_
  rw [Finset.sum_eq_single (π j)]
  · by_cases h:i=j
    · subst j;simp
    · have hh:π j≠π i:=fun z=>h (π.injective z).symm
      simp [hh,h,Matrix.diagonal_apply]
  · intro k _ hk;simp [hk]
  · simp

def revPhys(m n:ℕ):Equiv.Perm (Fin m×Fin n):=
  (coord m n).trans (Fin.revPerm.trans (coord m n).symm)

theorem revPhys_coord(m n:ℕ)(p:Fin m×Fin n):
    coord m n (revPhys m n p)=(coord m n p).rev:=by simp [revPhys]

/-- A global unitary orbit aligns a prescribed spectrum with the ascending
(eigenvalue-minimizing) eigensystem of the actual maximally-entangled PT witness. -/
theorem absPPT_aligned_pair{m n:ℕ}{x:Fin (physDim m n)→ℝ}(hx:absPPT x):
    0≤∑i,ascendingSwap m n i*x i:=by
  let H:=mesPT m n
  let h:=mesPT_herm m n
  let V:=h.eigenvectorUnitary
  let π:=revPhys m n
  let R:unitary (Phys m n):=permUnitary π
  let U:unitary (Phys m n):=V*R
  let X:Phys m n:=(U:Phys m n)*diagState x*(U:Phys m n)ᴴ
  have hp:(HildebrandPhysical.pt X).PosSemidef:=hx U
  have normPair:=trace_pair_nonneg (ray_pos m n) hp
  rw [←pt_trace_dual] at normPair
  change 0≤(H*X).trace.re at normPair
  have hd:(V:Phys m n)ᴴ*H*(V:Phys m n)=diagonal (fun p=>(h.eigenvalues p:ℂ)):=by
    simpa [H,V,Unitary.conjStarAlgAut_star_apply,Matrix.star_eq_conjTranspose,Function.comp_def] using h.conjStarAlgAut_star_eigenvectorUnitary
  have ha:(U:Phys m n)ᴴ*H*(U:Phys m n)=diagonal (fun p=>(ascendingSwap m n (coord m n p):ℂ)):=by
    change (((V:Phys m n)*permMat π)ᴴ*H*((V:Phys m n)*permMat π))=_
    rw [conjTranspose_mul]
    have eq:((permMat π)ᴴ*(V:Phys m n)ᴴ)*H*((V:Phys m n)*permMat π)=
        (permMat π)ᴴ*((V:Phys m n)ᴴ*H*(V:Phys m n))*permMat π:=by simp [Matrix.mul_assoc]
    rw [eq,hd,perm_diag]
    congr 2
    funext p
    change (h.eigenvalues (π p):ℂ)=(ascendingSwap m n (coord m n p):ℂ)
    unfold Matrix.IsHermitian.eigenvalues ascendingSwap
    change ((mesPT_herm m n).eigenvalues₀ (coord m n (π p)):ℂ)=_
    rw [revPhys_coord]
  have e:(H*X).trace=(((U:Phys m n)ᴴ*H*(U:Phys m n))*diagState x).trace:=by
    dsimp [X]
    rw [←Matrix.mul_assoc H,←Matrix.mul_assoc,Matrix.trace_mul_comm]
    simp [Matrix.mul_assoc]
  rw [e,ha,diagState,Matrix.diagonal_mul_diagonal,Matrix.trace_diagonal,Complex.re_sum] at normPair
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero] at normPair
  rwa [Fintype.sum_equiv (coord m n)
    (fun p=>ascendingSwap m n (coord m n p)*x (coord m n p))
    (fun i=>ascendingSwap m n i*x i) (fun _=>rfl)] at normPair

/-- Exact elementary necessary APPT gap condition. -/
theorem absolutePPT_gap_necessary{m n:ℕ}(hm:2≤m)(hmn:m≤n)(b:ℝ)
    (g:Fin (physDim m n-1)→ℝ)(hp:absPPT (gapSpectrum b g)):
    gapB m (physDim m n) g≤b:=by
  have h:=absPPT_aligned_pair hp
  rw [ascSwap_gap_pair hmn] at h
  have mp:0<(m:ℝ):=by exact_mod_cast (show 0<m by omega)
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h mp)

#print axioms absPPT_aligned_pair
#print axioms absolutePPT_gap_necessary
end
end AbsoluteVolume
