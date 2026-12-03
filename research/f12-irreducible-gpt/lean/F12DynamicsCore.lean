module
public import F12State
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
set_option maxHeartbeats 3000000

section Quantum
variable {ι κ:Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def Unitary (U:Op ι) : Prop := Uᴴ*U=1 ∧ U*Uᴴ=1

theorem unitary_one : Unitary (1:Op ι) := by simp [Unitary]
theorem unitary_star {U:Op ι} (h:Unitary U) : Unitary Uᴴ := by
  simpa [Unitary,and_comm] using h
theorem unitary_mul {U V:Op ι} (hU:Unitary U) (hV:Unitary V) : Unitary (U*V) := by
  rcases hU with ⟨a,b⟩; rcases hV with ⟨c,d⟩
  constructor
  · rw [Matrix.conjTranspose_mul]
    calc
      _ = Vᴴ*(Uᴴ*U)*V:=by simp [Matrix.mul_assoc]
      _=1:=by rw [a,Matrix.mul_one,c]
  · rw [Matrix.conjTranspose_mul]
    calc
      _=U*(V*Vᴴ)*Uᴴ:=by simp [Matrix.mul_assoc]
      _=1:=by rw [d,Matrix.mul_one,b]

theorem conj_herm (U:Op ι) {A:Op ι} (h:A.IsHermitian) : (U*A*Uᴴ).IsHermitian := by
  unfold Matrix.IsHermitian
  simp [Matrix.conjTranspose_mul,h.eq,Matrix.mul_assoc]

theorem proj_mulVec (U:Op ι) (u:Ket ι) :
    proj (U*ᵥu)=U*proj u*Uᴴ := by
  ext i j
  simp only [proj,Matrix.mul_apply,Matrix.mulVec,dotProduct,star_sum,
    star_mul,Matrix.conjTranspose_apply,Finset.sum_mul_sum,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro k hk
  apply Finset.sum_congr rfl; intro l hl
  simp; ring

theorem unitary_mulVec_unit {U:Op ι} (hU:Unitary U) {u:Ket ι} (hu:UnitKet u) :
    UnitKet (U*ᵥu) := by
  have h : Matrix.trace (proj (U*ᵥu))=Matrix.trace (proj u) := by
    rw [proj_mulVec,Matrix.trace_mul_comm,←Matrix.mul_assoc,hU.1,Matrix.one_mul]
  rw [trace_proj,trace_proj] at h
  exact (Complex.ofReal_inj.mp h).trans hu

def conjL (U:Op ι) : Op ι →ₗ[ℝ] Op ι where
  toFun A := U*A*Uᴴ
  map_add' A B := by simp [Matrix.mul_add,Matrix.add_mul]
  map_smul' a A := by simp [Matrix.mul_smul,Matrix.smul_mul]

def qMap (B:PauliBasis ι κ) (U:Op ι) : Vec κ →ₗ[ℝ] Vec κ :=
  (coordL B).comp ((conjL U).comp (decodeL B))

theorem qMap_def (B:PauliBasis ι κ) (U:Op ι) (x:Vec κ) :
    qMap B U x=coord B (U*decode B x*Uᴴ) := rfl

theorem qMap_proj (B:PauliBasis ι κ) (U:Op ι) (u:Ket ι) :
    qMap B U (coord B (proj u))=coord B (proj (U*ᵥu)) := by
  rw [qMap_def,decode_coord B (proj_herm u),proj_mulVec]

theorem qMap_one (B:PauliBasis ι κ) : qMap B 1=LinearMap.id := by
  apply LinearMap.ext; intro x
  rw [qMap_def]; simp [coord_decode]

theorem qMap_comp (B:PauliBasis ι κ) (U V:Op ι) :
    (qMap B U).comp (qMap B V)=qMap B (U*V) := by
  apply LinearMap.ext; intro x
  simp only [LinearMap.comp_apply,qMap_def,Matrix.conjTranspose_mul]
  rw [decode_coord B (conj_herm V (decode_herm B x))]
  simp [Matrix.mul_assoc]

def qEquiv (B:PauliBasis ι κ) (U:Op ι) (hU:Unitary U) : Vec κ ≃ₗ[ℝ] Vec κ :=
  LinearEquiv.ofLinearMap (qMap B U) (qMap B Uᴴ)
    (by rw [qMap_comp,hU.2,qMap_one])
    (by rw [qMap_comp,hU.1,qMap_one])
end Quantum

theorem unitary_kron {U V:Op Q} (hU:Unitary U) (hV:Unitary V) : Unitary (U⊗ₖV) := by
  constructor <;> rw [Matrix.conjTranspose_kronecker,←Matrix.mul_kronecker_mul]
  · rw [hU.1,hV.1,Matrix.one_kronecker_one]
  · rw [hU.2,hV.2,Matrix.one_kronecker_one]

theorem kron_mulVec (U V:Op Q) (a b:Ket Q) :
    (U⊗ₖV)*ᵥktensor a b=ktensor (U*ᵥa) (V*ᵥb) := by
  ext ⟨i,j⟩
  simp only [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Matrix.kronecker_apply,
    ktensor,Finset.sum_mul_sum]
  apply Finset.sum_congr rfl; intro k hk; apply Finset.sum_congr rfl; intro l hl; ring

/-- SU(2) is parametrized by its normalized first column. -/
def su (u:Ket Q) : Op Q := fun i j =>
  if j=0 then u i else if i=0 then -star (u 1) else star (u 0)

theorem su_unitary (u:Ket Q) (hu:UnitKet u) : Unitary (su u) := by
  have h : Complex.normSq (u 0)+Complex.normSq (u 1)=1 := by
    simpa [UnitKet,norm2,Fin.sum_univ_two] using hu
  simp only [Complex.normSq_apply] at h
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [su,Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_two,Matrix.one_apply,
      Complex.star_def,Complex.mul_re,Complex.mul_im] <;> nlinarith [h]

theorem su_first (u:Ket Q) : su u*ᵥketZp=u := by
  ext i
  simp [su,ketZp,Matrix.mulVec,dotProduct,Fin.sum_univ_two]

theorem su_one : su ketZp=1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [su,ketZp,Matrix.one_apply]

theorem su_comp (u v:Ket Q) : su u*su v=su (su u*ᵥv) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [su,Matrix.mul_apply,Matrix.mulVec,dotProduct,
    Fin.sum_univ_two,star_add,star_mul] <;> ring

theorem su_inv (u:Ket Q) :
    (su u)ᴴ=su (fun i=>if i=0 then star (u 0) else -u 1) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [su,Matrix.conjTranspose_apply]
theorem su_inv_unit {u:Ket Q} (hu:UnitKet u) :
    UnitKet (fun i:Q=>if i=0 then star (u 0) else -u 1) := by
  simpa [UnitKet,norm2,Fin.sum_univ_two,Complex.star_def] using hu

theorem su_transitive {u v:Ket Q} (hu:UnitKet u) (hv:UnitKet v) :
    ∃a:Ket Q,UnitKet a ∧ su a*ᵥu=v := by
  let u':Ket Q:=fun i=>if i=0 then star (u 0) else -u 1
  let a := su v*ᵥu'
  refine ⟨a,unitary_mulVec_unit (su_unitary v hv) (su_inv_unit hu),?_⟩
  change su (su v*ᵥu')*ᵥu=v
  have hs : su u'=(su u)ᴴ := (su_inv u).symm
  rw [←su_comp,hs]
  calc
    _=(su v*(su u)ᴴ)*ᵥ(su u*ᵥketZp):=by rw [su_first]
    _=v:=by rw [Matrix.mulVec_mulVec,Matrix.mul_assoc,(su_unitary u hu).1,Matrix.mul_one,su_first]

def rot (z w:ℂ) : Vec D →ₗ[ℝ] Vec D where
  toFun a := fun i=> if i=0 then a 0 else if i=1 then z.re*a 1-z.im*a 2
    else if i=2 then z.im*a 1+z.re*a 2
    else if i=3 then w.re*a 3-w.im*a 4
    else w.im*a 3+w.re*a 4
  map_add' a b := by
    funext i; fin_cases i <;> simp <;> ring
  map_smul' r a := by
    funext i; fin_cases i <;> simp <;> ring

theorem rot_gval (z w a b:ℂ) : rot z w (gval a b)=gval (z*a) (w*b) := by
  ext i; fin_cases i <;> simp [rot,gval,Complex.mul_re,Complex.mul_im] <;> ring
theorem rot_one : rot 1 1=LinearMap.id := by
  apply LinearMap.ext; intro a; funext i; fin_cases i <;> simp [rot]
theorem rot_comp (z w a b:ℂ) : (rot z w).comp (rot a b)=rot (z*a) (w*b) := by
  apply LinearMap.ext; intro x; funext i
  fin_cases i <;> simp [rot,Complex.mul_re,Complex.mul_im] <;> ring
theorem circle_mul {z w:ℂ} (hz:Circle z) (hw:Circle w) : Circle (z*w) := by
  simp [Circle,Complex.normSq_mul] at *; rw [hz,hw]; norm_num
theorem circle_star {z:ℂ} (hz:Circle z) : Circle (star z) := by
  simpa [Circle,Complex.star_def] using hz
theorem circle_star_mul {z:ℂ} (hz:Circle z) : star z*z=1 ∧ z*star z=1 := by
  rw [Circle] at hz
  have h: z*star z=1 := by simpa [Complex.star_def,hz] using Complex.mul_conj z
  exact ⟨by rw [mul_comm,h],h⟩
theorem circle_transitive {a b:ℂ} (ha:Circle a) (hb:Circle b) :
    ∃z:ℂ,Circle z ∧ z*a=b := by
  refine ⟨b*star a,circle_mul hb (circle_star ha),?_⟩
  rw [mul_assoc,(circle_star_mul ha).1,mul_one]

def rotEquiv (z w:ℂ) (hz:Circle z) (hw:Circle w) : Vec D ≃ₗ[ℝ] Vec D :=
  LinearEquiv.ofLinearMap (rot z w) (rot (star z) (star w))
    (by rw [rot_comp,(circle_star_mul hz).2,(circle_star_mul hw).2,rot_one])
    (by rw [rot_comp,(circle_star_mul hz).1,(circle_star_mul hw).1,rot_one])

#print axioms qEquiv
#print axioms su_transitive
end HybridGPT
