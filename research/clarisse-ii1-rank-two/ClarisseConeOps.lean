module
public import SNkComplete

@[expose] public section
open Finset Matrix Complex PPTBoundary QubitCollar SchmidtTwo SchmidtK
open scoped BigOperators ComplexConjugate ComplexOrder
namespace ClarisseK2
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1000000
variable {A B I:Type*}[Fintype A][Fintype B][Fintype I]
  [DecidableEq A][DecidableEq B][DecidableEq I]

theorem SN2_add [Nonempty A][Nonempty B]{X Y:Mat A B}
    (hx:schmidtK 2 X)(hy:schmidtK 2 Y):schmidtK 2 (X+Y):=
  (radial_iff_SNk (by decide) _).1 (radialK_add (by decide)
    ((radial_iff_SNk (by decide) X).2 hx) ((radial_iff_SNk (by decide) Y).2 hy))

theorem SN2_sum [Nonempty A][Nonempty B]{T:Type*}[Fintype T](X:T→Mat A B)
    (h:∀i,schmidtK 2 (X i)):schmidtK 2 (∑i,X i):=
  (radial_iff_SNk (by decide) _).1 (radialK_sum (by decide) _
    (fun i=>(radial_iff_SNk (by decide) _).2 (h i)))

theorem SN2_ray [Nonempty A][Nonempty B](z:A×B→ℂ)(h:rankK 2 z):schmidtK 2 (dyad z z):=
  (radial_iff_SNk (by decide) _).1 (radialK_ray (by decide) z h)

def coordRay (p:A×B):A×B→ℂ:=Pi.single p 1
theorem coordRay_prod (p:A×B):
    coordRay p=prodVec (Pi.single p.1 1) (Pi.single p.2 1):=by
  ext q
  rcases p with ⟨i,j⟩
  rcases q with ⟨k,l⟩
  by_cases hi:k=i <;> by_cases hj:l=j <;>
    simp [coordRay,prodVec,Pi.single_apply,Prod.mk.injEq,hi,hj]
theorem coordRank (p:A×B):rankK 2 (coordRay p):=by
  rw [coordRay_prod]
  exact rankK_prod _ (by decide) _ _

theorem coordDyad (p q r:A×B):
    dyad (coordRay r) (coordRay r) p q=if p=r∧q=r then 1 else 0:=by
  by_cases hp:p=r <;> by_cases hq:q=r <;>
    simp [dyad_apply,coordRay,Pi.single_apply,hp,hq]
theorem diag_sum_coord (d:A×B→ℝ):
    diagonal (fun p=>(d p:ℂ))=∑p,d p •dyad (coordRay p) (coordRay p):=by
  ext p q
  simp only [Matrix.diagonal_apply,Matrix.sum_apply,Matrix.smul_apply,coordDyad,Complex.real_smul]
  by_cases h:p=q
  · subst q
    rw [sum_eq_single p]
    · simp
    · intro r _ hr;simp [Ne.symm hr]
    · simp
  · simp only [h,ite_eq_right]
    symm
    apply sum_eq_zero
    intro r _
    have ne:¬(p=r∧q=r):=fun h'=>h (h'.1.trans h'.2.symm)
    simp [ne]
theorem SN2_diagonal [Nonempty A][Nonempty B](d:A×B→ℝ)(hd:∀p,0≤d p):
    schmidtK 2 (diagonal (fun p=>(d p:ℂ))):=by
  rw [diag_sum_coord]
  apply SN2_sum
  intro p
  exact SNk_smul (SN2_ray _ (coordRank p)) _ (hd p)
theorem SN2_one [Nonempty A][Nonempty B]:schmidtK 2 (1:Mat A B):=by
  simpa using SN2_diagonal (A:=A) (B:=B) (fun _=>1) (fun _=>by norm_num)

def diagVec (a:I→ℝ):I×I→ℂ:=fun p=>if p.1=p.2 then (a p.1:ℂ) else 0
def diagPanel :Mat I I:=diagonal (fun p:I×I=>if p.1=p.2 then 1 else 0)
def diagBasis (i:I):I×I→ℂ:=coordRay (i,i)

theorem diagVec_diag (a:I→ℝ)(i:I):diagVec a (i,i)=(a i:ℂ):=by simp [diagVec]
theorem diagVec_offdiag (a:I→ℝ)(p:I×I)(h:p.1≠p.2):diagVec a p=0:=by simp [diagVec,h]

theorem diagBasis_sum (a:I→ℝ):diagVec a=∑i,(a i:ℂ) •diagBasis i:=by
  ext p
  rcases p with ⟨i,j⟩
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,diagBasis,coordRay,Pi.single_apply,Prod.mk.injEq]
  by_cases h:i=j
  · subst j
    rw [sum_eq_single i]
    · simp [diagVec]
    · intro k _ hk;simp [Ne.symm hk]
    · simp
  · rw [diagVec_offdiag _ _ h]
    symm;apply sum_eq_zero
    intro k _
    have ne:¬(i=k∧j=k):=fun h'=>h (h'.1.trans h'.2.symm)
    simp [ne]

#print axioms SN2_diagonal
end
end ClarisseK2

