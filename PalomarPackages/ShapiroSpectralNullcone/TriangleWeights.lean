module
public import TriangleSquare
@[expose] public section
namespace ShapiroNullcone
open Equiv Matrix Polynomial ThieryHSOP
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {V K J:Type*} [hV:Fintype V] [hD:DecidableEq V] [hK:Field K] [hJ:Fintype J] [hDJ:DecidableEq J]

def edgePair (a b:V)(h:a≠b):Edge V:=⟨s(a,b),by simpa [Sym2.mk_isDiag_iff] using h⟩

def edgeSwap (e:Edge V):Equiv.Perm V:=
  Sym2.lift ⟨fun a b:V=>Equiv.swap a b,Equiv.swap_comm⟩ e.val

@[simp] theorem edgeSwap_pair (a b:V)(h:a≠b):edgeSwap (edgePair a b h)=Equiv.swap a b:=by
  rfl

theorem edgePair_ne {a b c:V}(hab:a≠b)(hbc:b≠c)(hca:c≠a):
    edgePair a b hab≠edgePair b c hbc:=by
  intro he
  have hv:=congrArg Subtype.val he
  change s(a,b)=s(b,c) at hv
  have hv':= (Sym2.mk_eq_mk_iff (p:=(a,b)) (q:=(b,c))).mp hv
  rcases hv' with h|h
  · exact hab (congrArg Prod.fst h)
  · exact hca ((congrArg Prod.fst h).symm)

def triangleWeight {a b c:V}(hab:a≠b)(hbc:b≠c)(hca:c≠a)(w:K)(e:Edge V):K:=
  (if e=edgePair a b hab then 1 else 0)+
  (if e=edgePair b c hbc then w else 0)+
  (if e=edgePair c a hca then w^2 else 0)

def weightedMatrix (x:Edge V→K)(ρ:Equiv.Perm V→*Matrix J J K):Matrix J J K:=
  ∑ e,x e • ρ (edgeSwap e)

theorem triangle_matrix {a b c:V}(hab:a≠b)(hbc:b≠c)(hca:c≠a)(w:K)
    (ρ:Equiv.Perm V→*Matrix J J K):
    weightedMatrix (triangleWeight hab hbc hca w) ρ=
    ρ (Equiv.swap a b)+w•ρ (Equiv.swap b c)+w^2•ρ (Equiv.swap c a):=by
  classical
  unfold weightedMatrix triangleWeight
  simp only [add_smul,Finset.sum_add_distrib,ite_smul,zero_smul]
  simp

theorem triangle_sum {a b c:V}(hab:a≠b)(hbc:b≠c)(hca:c≠a)(w:K)
    (hs:1+w+w^2=0):ThieryField.edgePower (triangleWeight hab hbc hca w) 1=0:=by
  classical
  unfold ThieryField.edgePower triangleWeight
  simpa [Finset.sum_add_distrib] using hs

theorem triangle_cube_sum [CharZero K]{a b c:V}(hab:a≠b)(hbc:b≠c)(hca:c≠a)
    (w:K)(hw:w^3=1):ThieryField.edgePower (triangleWeight hab hbc hca w) 3=3:=by
  classical
  have h12:=edgePair_ne hab hbc hca
  have h23:=edgePair_ne hbc hca hab
  have h31:=edgePair_ne hca hab hbc
  have h6:(w^2)^3=1:=by rw [←pow_mul,show 2*3=3*2 by decide,pow_mul,hw,one_pow]
  unfold ThieryField.edgePower
  have he (e:Edge V):(triangleWeight hab hbc hca w e)^3 =
      (if e=edgePair a b hab then 1 else 0)+(if e=edgePair b c hbc then 1 else 0)+
      (if e=edgePair c a hca then 1 else 0):=by
    by_cases h:e=edgePair a b hab
    · subst e;simp [triangleWeight,h12,h31.symm]
    by_cases h':e=edgePair b c hbc
    · subst e;simp [triangleWeight,h12.symm,h23,hw]
    by_cases h'':e=edgePair c a hca
    · subst e;simp [triangleWeight,h31,h23.symm,h6]
    · simp [triangleWeight,h,h',h'']
  simp_rw [he]
  simp [Finset.sum_add_distrib]
  norm_num

theorem triangle_charpoly {a b c:V}(hab:a≠b)(hbc:b≠c)(hca:c≠a)(w:K)
    (hw:w^3=1)(hs:1+w+w^2=0)(ρ:Equiv.Perm V→*Matrix J J K):
    (weightedMatrix (triangleWeight hab hbc hca w) ρ).charpoly=X^(Fintype.card J):=by
  have hnil:IsNilpotent (weightedMatrix (triangleWeight hab hbc hca w) ρ):=
    ⟨2,by rw [triangle_matrix];exact triangle_square ρ hab hbc hca w hw hs⟩
  exact sub_eq_zero.mp (isNilpotent_iff_eq_zero.mp
    (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hnil))

end
end ShapiroNullcone
