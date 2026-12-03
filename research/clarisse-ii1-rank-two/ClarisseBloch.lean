module
public import ClarisseGram

@[expose] public section
open Finset Matrix Complex PPTBoundary QubitCollar SchmidtTwo
open scoped BigOperators ComplexConjugate ComplexOrder
namespace ClarisseK2
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 1000000

def unit3 (n:Fin 3→ℝ):Prop:=∑k,(n k)^2=1
def dot3 (n m:Fin 3→ℝ):ℝ:=∑k,n k*m k

/-- Exact two-dimensional pure Bloch projector in the standard Pauli
coordinate chart. -/
def blochMatrix (n:Fin 3→ℝ):Matrix (Fin 2) (Fin 2) ℂ:=
  !![(((1+n 2)/2 : ℝ):ℂ),⟨n 0/2,-n 1/2⟩;
     ⟨n 0/2,n 1/2⟩,(((1-n 2)/2 : ℝ):ℂ)]

theorem unit3_coords {n:Fin 3→ℝ}(h:unit3 n):n 0^2+n 1^2+n 2^2=1:=by
  simpa [unit3,Fin.sum_univ_three,add_assoc] using h

theorem bloch_pure (n:Fin 3→ℝ)(hn:unit3 n):
    ∃v:Fin 2→ℂ,dyad v v=blochMatrix n∧mass v=1:=by
  have hs:=unit3_coords hn
  have nzsq:(n 2)^2≤1:=by nlinarith [sq_nonneg (n 0),sq_nonneg (n 1)]
  have nzhi:n 2≤1:=le_of_sq_le_sq (by simpa using nzsq) (by norm_num)
  have nzlo:-1≤n 2:=by
    have hh:(-n 2)^2≤(1:ℝ)^2:=by nlinarith
    have e: -n 2≤1:=le_of_sq_le_sq hh (by norm_num)
    linarith
  have nr:0≤(1+n 2)/2:=by linarith
  let r:=Real.sqrt ((1+n 2)/2)
  have r0:0≤r:=Real.sqrt_nonneg _
  have rs:r^2=(1+n 2)/2:=Real.sq_sqrt nr
  by_cases hr:r=0
  · have nz:n 2=-1:=by rw [hr] at rs;norm_num at rs;linarith
    have nx:n 0=0:=by nlinarith [sq_nonneg (n 0),sq_nonneg (n 1)]
    have ny:n 1=0:=by nlinarith [sq_nonneg (n 0),sq_nonneg (n 1)]
    refine ⟨![0,1],?_,?_⟩
    · ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [dyad_apply,blochMatrix,nx,ny,nz] <;> apply Complex.ext <;> simp
    · simp [mass,Fin.sum_univ_two]
  have rp:0<r:=lt_of_le_of_ne r0 (Ne.symm hr)
  let z:ℂ:=⟨n 0/(2*r),n 1/(2*r)⟩
  let v:Fin 2→ℂ:= ![(r:ℂ),z]
  have hzsq:(n 0/(2*r))^2+(n 1/(2*r))^2=(1-n 2)/2:=by
    have hmul:2*r^2*(1-n 2)=1-(n 2)^2:=by
      rw [rs];ring
    field_simp [hr]
    nlinarith only [hs,hmul]
  have hev:dyad v v=blochMatrix n:=by
    ext i j <;> fin_cases i <;> fin_cases j
    all_goals apply Complex.ext <;>
      simp [dyad_apply,blochMatrix,v,z,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im]
    · nlinarith only [rs]
    · field_simp [hr]
    · field_simp [hr]
    · field_simp [hr]
    · field_simp [hr]
    · nlinarith only [hzsq]
    · ring
  refine ⟨v,hev,?_⟩
  have tr: (blochMatrix n).trace=1:=by simp [blochMatrix,Matrix.trace,Fin.sum_univ_two];ring
  rw [←hev,trace_dyad,linf_mass] at tr
  exact_mod_cast tr

theorem bloch_overlap (n m:Fin 3→ℝ):
    ((blochMatrix n)*(blochMatrix m)).trace.re=(1+dot3 n m)/2:=by
  simp [Matrix.trace,Matrix.mul_apply,Fin.sum_univ_two,Fin.sum_univ_three,
    blochMatrix,dot3,Complex.mul_re,Complex.add_re]
  ring

theorem bloch_inner_norm {n m:Fin 3→ℝ}{v w:Fin 2→ℂ}
    (hv:dyad v v=blochMatrix n)(hw:dyad w w=blochMatrix m):
    normSq (linf v w)=(1+dot3 n m)/2:=by
  have h:=bloch_overlap n m
  rw [←hv,←hw,trace_dd] at h
  have e:linf w v=conj (linf v w):=by rw [←linf_conj]
  rw [e,Complex.mul_conj,Complex.ofReal_re] at h
  exact h

#print axioms bloch_pure
#print axioms bloch_inner_norm
end
end ClarisseK2

