module
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Tactic.Linarith
@[expose] public section
open Finset Filter Set UnitAddTorus Complex
open scoped Topology
namespace EhrhartCluster
variable {ι:Type*} [Fintype ι]
theorem mono_at_add (w:ι→ℤ)(x y:UnitAddTorus ι):
    mFourier w (x+y)=mFourier w x*mFourier w y:=by
  simp only [mFourier, ContinuousMap.coe_mk,Pi.add_apply, fourier_apply,smul_add,
    AddCircle.toCircle_add,Circle.coe_mul,prod_mul_distrib]
theorem coset_character_zero (G:AddSubgroup (UnitAddTorus ι)) [Fintype G]
    (o:UnitAddTorus ι)(w:ι→ℤ)(bad:∃g:G,mFourier w g.val≠1):
    ∑g:G,mFourier w (o+g.val)=0:=by
  obtain ⟨z,hz⟩:=bad
  let S:=∑g:G,mFourier w (o+g.val)
  have he: S*mFourier w z.val=S:=by
    dsimp only [S]
    rw [sum_mul]
    simp only [←mono_at_add,add_assoc]
    exact Equiv.sum_comp (Equiv.addRight z) (fun g:G=>mFourier w (o+g.val))
  rcases mul_eq_zero.mp (show S*(mFourier w z.val-1)=0 by rw [mul_sub,he,mul_one,sub_self]) with e|e
  · exact e
  · exact False.elim (hz (sub_eq_zero.mp e))
/-- Convergence of norm-one averages when each frequency test agrees eventually.
For a changing coset of a finite subgroup, the preceding lemma gives this
frequency test as soon as the dual characters escape. -/
theorem fourier_eventual_test (F:ℕ→C(UnitAddTorus ι, ℂ) →ₗ[ℂ] ℂ)
    (L:C(UnitAddTorus ι, ℂ) →ₗ[ℂ] ℂ)
    (fpos:∀n f,‖F n f‖≤‖f‖)(lpos:∀f,‖L f‖≤‖f‖)
    (tests:∀w:ι→ℤ,∀ᶠ n in atTop,F n (mFourier w)=L (mFourier w)):
    ∀f,Tendsto (fun n=>F n f) atTop (𝓝 (L f)):=by
  classical
  let U:=Submodule.span ℂ (range (mFourier (d:=ι)))
  have eqU (p:C(UnitAddTorus ι, ℂ))(hp:p∈U):∀ᶠ n in atTop,F n p=L p:=by
    induction hp using Submodule.span_induction with
    | mem x hx=>obtain ⟨w,rfl⟩:=hx;exact tests w
    | zero=>simp
    | add x y _ _ hx hy=>filter_upwards [hx,hy] with n a b;simp [map_add,a,b]
    | smul a x _ hx=>filter_upwards [hx] with n e;simp [e]
  intro f;apply Metric.tendsto_nhds.mpr;intro ε he
  have hc:f∈closure (U:Set C(UnitAddTorus ι, ℂ)):=by
    change f∈(Submodule.span ℂ (range (mFourier (d:=ι)))).topologicalClosure
    rw [span_mFourier_closure_eq_top];trivial
  obtain ⟨q,hq,err⟩:=Metric.mem_closure_iff.mp hc (ε/2) (by linarith)
  filter_upwards [eqU q hq] with n en
  calc
    _≤dist (F n f) (F n q)+dist (F n q) (L f):=dist_triangle _ _ _
    _=‖F n (f-q)‖+‖L (q-f)‖:=by rw [dist_eq_norm,dist_eq_norm,map_sub,map_sub,en]
    _≤‖f-q‖+‖q-f‖:=add_le_add (fpos n _) (lpos _)
    _<ε:=by rw [←dist_eq_norm,←dist_eq_norm,dist_comm q f];linarith
#print axioms coset_character_zero
#print axioms fourier_eventual_test
end EhrhartCluster
