module
public import MomentSplitInterpolation

@[expose] public section
open Polynomial Finset
open scoped BigOperators
namespace WangMomentSharp
variable {J:Type*}[Fintype J][DecidableEq J]

omit [DecidableEq J] in
theorem supported_weight_poly_zero (y w:J→ℝ)(a:ℝ)(k:ℕ)
    (hm:∀j<k,a^3*(a^2)^j+∑i,w i*(y i)^j=0)
    (p:ℝ[X])(hp:p.natDegree<k):
    a^3*p.eval (a^2)+∑i,w i*p.eval (y i)=0:=by
  simp_rw [eval_eq_sum_range' hp,mul_sum]
  rw [Finset.sum_comm,←Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro j hj
  have he:(∑i,w i*(p.coeff j*(y i)^j))=
      p.coeff j*(∑i,w i*(y i)^j):=by
    rw [mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [he]
  have hh:=hm j (mem_range.mp hj)
  calc
    _ = p.coeff j*(a^3*(a^2)^j+∑i,w i*(y i)^j) := by ring
    _=0:=by rw [hh,mul_zero]

noncomputable def splitA (y m:J→ℝ)(a:ℝ)(i:J):ℝ:=m i*y i*(a^2-y i)

theorem moment_constant_product (y r m:J→ℝ)(a:ℝ)
    (_hy:Function.Injective y)(_hya:∀i,y i<a^2)(hr:∀i,(r i)^2=y i)
    (hm:∀j<Fintype.card J,a^3*(a^2)^j+∑i,m i*(r i)^3*(y i)^j=0)
    (i:J):
    r i*D y i*splitA y m a i=
      -a^3*((Lagrange.nodal univ y).eval (a^2)):=by
  let p:=Lagrange.nodal (univ.erase i) y
  have hdeg:p.natDegree<Fintype.card J:=by
    rw [show p=Lagrange.nodal (univ.erase i) y by rfl,Lagrange.natDegree_nodal,Finset.card_erase_of_mem (mem_univ i),card_univ]
    have hcard:Fintype.card J>0:=Fintype.card_pos_iff.mpr ⟨i⟩
    omega
  have hzero:=supported_weight_poly_zero y (fun i=>m i*(r i)^3) a _ hm p hdeg
  have hisum:(∑j,m j*(r j)^3*p.eval (y j))=m i*(r i)^3*D y i:=by
    rw [Finset.sum_eq_single i]
    · change m i*(r i)^3*(Lagrange.nodal (univ.erase i) y).eval (y i)=_
      rw [Lagrange.eval_nodal,D,nodeDen]
    · intro j hj hji
      change m j*(r j)^3*(Lagrange.nodal (univ.erase i) y).eval (y j)=0
      rw [Lagrange.eval_nodal_at_node (mem_erase.mpr ⟨hji,hj⟩),mul_zero]
    · simp
  rw [hisum] at hzero
  have he:(Lagrange.nodal univ y).eval (a^2)=(a^2-y i)*p.eval (a^2):=by
    rw [Lagrange.nodal_eq_mul_nodal_erase (mem_univ i),eval_mul,eval_sub,eval_X,eval_C]
  have hh := congrArg (fun x:ℝ=>x*(a^2-y i)) hzero
  rw [←hr i] at hh
  rw [he,splitA,←hr i]
  nlinarith only [hh]

theorem moment_ratio_product (y r m:J→ℝ)(a:ℝ)
    (hy:Function.Injective y)(hy0:∀i,0<y i)(hya:∀i,y i<a^2)
    (hr:∀i,(r i)^2=y i)(hm0:∀i,0<m i)
    (hm:∀j<Fintype.card J,a^3*(a^2)^j+∑i,m i*(r i)^3*(y i)^j=0)
    (i j:J):
    r i*D y i/(r j*D y j)=splitA y m a j/splitA y m a i:=by
  have h1:=moment_constant_product y r m a hy hya hr hm i
  have h2:=moment_constant_product y r m a hy hya hr hm j
  have hrne:r j≠0:=by intro h;have hh:=hr j;rw [h] at hh;nlinarith [hy0 j]
  have hA:0<splitA y m a i:=mul_pos (mul_pos (hm0 i) (hy0 i)) (sub_pos.mpr (hya i))
  apply (div_eq_div_iff (mul_ne_zero hrne (Dne y hy j)) hA.ne').2
  linarith

#print axioms moment_ratio_product
end WangMomentSharp
