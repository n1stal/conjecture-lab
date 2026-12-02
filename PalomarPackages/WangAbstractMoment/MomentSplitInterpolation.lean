module
public import MomentTailMultiplicity
public import MomentLagrange

@[expose] public section
open Polynomial Finset
open scoped BigOperators
namespace WangMomentSharp
variable {J:Type*}[Fintype J][DecidableEq J]

noncomputable def D (y:J→ℝ)(i:J):ℝ:=nodeDen univ y i

theorem Dne (y:J→ℝ)(hy:Function.Injective y)(i:J):D y i≠0:=
  nodeDen_ne_zero univ y hy i


theorem nodal_double_erase_eval (y:J→ℝ)(hy:Function.Injective y)(i j:J)(hne:i≠j):
    (Lagrange.nodal ((univ.erase i).erase j) y).eval (y i)=D y i/(y i-y j):=by
  have hj:j∈(Finset.univ : Finset J).erase i:=by simp [hne.symm]
  have he:(Lagrange.nodal ((univ.erase i).erase j) y).eval (y i)*(y i-y j)=D y i:=by
    rw [Lagrange.eval_nodal,D,nodeDen,←Finset.prod_erase_mul _ _ hj]
  exact (eq_div_iff (sub_ne_zero.mpr (hy.ne hne))).2 he

theorem nodal_derivative_diag (y:J→ℝ)(hy:Function.Injective y)(i:J):
    (Lagrange.nodal (univ.erase i) y).derivative.eval (y i)=
      ∑ j∈univ.erase i,D y i/(y i-y j):=by
  rw [Lagrange.derivative_nodal,eval_finsetSum]
  apply Finset.sum_congr rfl
  intro j hj
  exact nodal_double_erase_eval y hy i j (mem_erase.mp hj).1.symm

theorem nodal_derivative_off (y:J→ℝ)(hy:Function.Injective y)(i j:J)(hne:i≠j):
    (Lagrange.nodal (univ.erase j) y).derivative.eval (y i)=
      D y i/(y i-y j):=by
  rw [Lagrange.eval_nodal_derivative_eval_node_eq (by simp [hne])]
  have he:((Finset.univ.erase j).erase i)=(Finset.univ.erase i).erase j:=by ext z; simp [and_comm]
  rw [he]
  exact nodal_double_erase_eval y hy i j hne

/-- Lagrange derivative formula specialized to distinct residual nodes. -/
theorem derivative_node_formula (y:J→ℝ)(hy:Function.Injective y)(g:ℝ[X])
    (hd:g.natDegree<Fintype.card J)(i:J):
    g.derivative.eval (y i)=
      g.eval (y i)*(∑ j∈univ.erase i,(y i-y j)⁻¹)+
      ∑ j∈univ.erase i,g.eval (y j)/D y j*(D y i/(y i-y j)):=by
  have hdeg:g.degree<(Finset.univ : Finset J).card:=by
    apply lt_of_le_of_lt degree_le_natDegree
    simpa using hd
  have hinterp:=Lagrange.eq_interpolate (s:=Finset.univ) hy.injOn hdeg
  conv_lhs => rw [hinterp,Lagrange.interpolate_eq_sum,derivative_sum]
  simp only [derivative_C_mul,eval_finsetSum,eval_mul,eval_C]
  change (∑ j,(g.eval (y j)/D y j)*
      (Lagrange.nodal (univ.erase j) y).derivative.eval (y i))=_
  rw [←Finset.sum_erase_add _ _ (mem_univ i),nodal_derivative_diag y hy]
  have ho:(∑ j∈univ.erase i,g.eval (y j)/D y j*
      (Lagrange.nodal (univ.erase j) y).derivative.eval (y i))=
      ∑ j∈univ.erase i,g.eval (y j)/D y j*(D y i/(y i-y j)):=by
    apply Finset.sum_congr rfl
    intro j hj
    rw [nodal_derivative_off y hy i j (mem_erase.mp hj).1.symm]
  rw [ho]
  have he : g.eval (y i)/D y i*(∑ j∈univ.erase i,D y i/(y i-y j))=
      g.eval (y i)*(∑ j∈univ.erase i,(y i-y j)⁻¹):=by
    rw [Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    field_simp [Dne y hy i]
  linarith

#print axioms derivative_node_formula
end WangMomentSharp
