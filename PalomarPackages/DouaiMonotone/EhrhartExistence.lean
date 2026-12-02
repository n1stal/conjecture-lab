module
public import CellEnumeration

@[expose] public section
namespace DouaiCanonical
open Finset Polynomial
variable {A:Type*} {m r:ℕ}

noncomputable def geom (N:ℕ) : ℤ[X] := ∑ i∈range (N+1),X^i

theorem geom_pow_assign (F:Finset (Fin m)) (N:ℕ) :
    (geom N)^F.card = ∑ g:↥F→Fin (N+1),(X:ℤ[X])^(∑ i,(g i:ℕ)) := by
  classical
  calc
    _ = ∏ i:↥F,∑ j:Fin (N+1),(X:ℤ[X])^(j:ℕ) := by
      rw [prod_const,card_univ,Fintype.card_coe,Fin.sum_univ_eq_sum_range]
      rfl
    _ = _ := by
      rw [Fintype.prod_sum]
      exact sum_congr rfl fun g _=> (prod_pow_eq_pow_sum univ (fun i=>(g i:ℕ)) X)

noncomputable def cellTrunc (P:Presentation A m r) (N:ℕ) : ℤ[X] :=
  ∑ c:CellType P,X^(cellGrade P c)*(geom N)^(CellFree P c).card

theorem cellTrunc_expand (P:Presentation A m r) (N:ℕ) :
    cellTrunc P N = ∑ a:Assignment P N,(X:ℤ[X])^(P.grade (assignEval P a)) := by
  classical
  unfold cellTrunc
  rw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro c _
  rw [geom_pow_assign,mul_sum]
  apply sum_congr rfl
  intro g _
  rw [←pow_add]
  congr 1
  exact (assign_grade P ⟨c,g⟩).symm

theorem cellTrunc_coeff (P:Presentation A m r) (N j:ℕ) :
    (cellTrunc P N).coeff j =
      (Nat.card {a:Assignment P N // P.grade (assignEval P a)=j}:ℤ) := by
  classical
  rw [cellTrunc_expand,finsetSum_coeff]
  simp_rw [coeff_X_pow,eq_comm (a:=j)]
  rw [sum_boole,Nat.card_eq_fintype_card,Fintype.card_subtype]

noncomputable def cellNumerator (P:Presentation A m r) (d:ℕ) : ℤ[X] :=
  ∑ c:CellType P,X^(cellGrade P c)*(1-X)^(d-(CellFree P c).card)

theorem cellNumerator_clear (P:Presentation A m r) (d N:ℕ)
    (hd:∀ c:CellType P,(CellFree P c).card≤d) :
    (X:ℤ[X])^(N+1) ∣ (1-X)^d*cellTrunc P N-cellNumerator P d := by
  classical
  unfold cellTrunc cellNumerator
  rw [mul_sum]
  apply DouaiBarycentric.poly_congr_sum
  intro c _
  let u:ℕ:=(CellFree P c).card
  let v:ℕ:=cellGrade P c
  have hdu:u≤d:=hd c
  have hgeom:(1-X:ℤ[X])*geom N=1-X^(N+1):=by
    unfold geom
    rw [mul_comm,geom_sum_mul_neg]
  have hfact :
      (1-X:ℤ[X])^d*(X^v*(geom N)^u) - X^v*(1-X)^(d-u) =
      (X^v*(1-X)^(d-u))*((1-X^(N+1))^u-1) := by
    conv_lhs =>
      lhs
      rw [←Nat.sub_add_cancel hdu,pow_add]
    rw [show ((1-X:ℤ[X])^(d-u)*(1-X)^u)*(X^v*(geom N)^u)
        = (X^v*(1-X)^(d-u))*((1-X)^u*(geom N)^u) by ring,
      ←mul_pow,hgeom]
    ring
  rw [hfact]
  have hh := sub_dvd_pow_sub_pow (1-(X:ℤ[X])^(N+1)) 1 u
  rw [show (1-(X:ℤ[X])^(N+1))-1=-(X^(N+1)) by ring,one_pow] at hh
  obtain ⟨p,hp⟩:=hh
  refine ⟨ -(X^v*(1-X)^(d-u)*p),?_⟩
  rw [hp]
  ring

#print axioms cellNumerator_clear
end DouaiCanonical

namespace DouaiBarycentric
open DouaiCanonical Finset Polynomial
open DouaiStellar DouaiStar
variable {D:Type*} [Fintype D] [DecidableEq D]

theorem canonical_count (P:ReflexiveHV D) (N j:ℕ) (hj:j≤N) :
    (cellTrunc (actualPresentation P) N).coeff j=(P.dilateCount j:ℤ) := by
  classical
  let C:=actualPresentation P
  rw [cellTrunc_coeff]
  let S:Type _ := {a:Assignment C N//C.grade (assignEval C a)=j}
  let T:Type _ := {x:LV D//P.height x≤j}
  let f:S→T := fun a=>⟨(assignEval C a.val).1,by
    have hh:=actualPresentation_valid P a.val.1.val.1
      (extend a.val.1.val.2 (CellFree C a.val.1) (fun i=>(a.val.2 i:ℕ)))
    change P.height (assignEval C a.val).1≤(assignEval C a.val).2 at hh
    have he:(assignEval C a.val).2=j:=a.property
    exact hh.trans_eq he⟩
  have hf:Function.Bijective f:=by
    constructor
    · intro a b h
      apply Subtype.ext
      apply assign_injective C N
      apply Prod.ext
      · exact congrArg Subtype.val h
      · exact a.property.trans b.property.symm
    · intro x
      have hx:∃ b e,C.eval b e=(x.val,j):=
        actualPresentation_surj P x.val j x.property
      have hh:C.grade (x.val,j)≤N:=hj
      obtain ⟨a,ha⟩:=assign_surjective_of_le C N (x.val,j) hx hh
      have hgrade:C.grade (assignEval C a)=j:=congrArg C.grade ha
      exact ⟨⟨a,hgrade⟩,Subtype.ext (congrArg Prod.fst ha)⟩
  have hcard:Nat.card S=Nat.card T:=Nat.card_congr (Equiv.ofBijective f hf)
  exact_mod_cast hcard

/-- Actual existence of the Ehrhart numerator in ℤ[X] follows from the
finite degree-one canonical cells, each of whose free generators is an
integer-linearly independent subset of augmented lattice vertices. -/
theorem ReflexiveHV.exists_ehrhartNumerator (P:ReflexiveHV D) :
    ∃ H:ℤ[X], IsEhrhartNumerator P H := by
  classical
  let C:=actualPresentation P
  let d:=Fintype.card D+1
  refine ⟨cellNumerator C d,?_⟩
  intro k
  have hfree:∀ c:CellType C,(CellFree C c).card≤d := by
    intro c
    exact cell_free_card_le (fun i=>(vertexEnum P i).val)
      (fun b=>(residualEnum P b).val) c.val.1 c.val.2 c.property
  have hcoeff:(cellNumerator C d).coeff k =
      ((1-X)^d*cellTrunc C k).coeff k:=
    (coeff_eq_of_Xpow_dvd_sub k k le_rfl (cellNumerator_clear C d k hfree)).symm
  rw [hcoeff]
  apply same_coeff_mul_left
  intro j hj
  rw [canonical_count P k j hj,dilatePoly_coeff P k j hj]

#print axioms ReflexiveHV.exists_ehrhartNumerator
end DouaiBarycentric

