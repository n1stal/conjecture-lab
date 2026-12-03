module
public import OrdinarySwaps
@[expose] public section
namespace OrdinaryExcess
open InfiniteEquality ExcessSharp
open scoped BigOperators
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
attribute [local instance] Classical.propDecidable
theorem spare3 (a b c:L0):∃q:L0,q≠a∧q≠b∧q≠c:=by
  obtain ⟨h,ha,hb,hc⟩:=pal_avoid (n:=0) (0:P) a b c
  exact ⟨pal 0 h,ha,hb,hc⟩
theorem table_additive (M:L0→L0→ℝ)(Z:RectZero M):
    ∃R S U:L0→ℝ,∀a b,M a b=R a+S b+(if a=b then U a else 0):=by
  classical
  have Q (u:L0):∃q:L0,q≠u∧q≠0:=by
    obtain ⟨q,h1,h2,h3⟩:=spare3 u 0 0
    exact ⟨q,h1,h2⟩
  choose q hq using Q
  let R (u:L0):ℝ:=if u=0 then 0 else M u (q u)-M 0 (q u)
  let S (v:L0):ℝ:=if v=0 then M 1 0-R 1 else M 0 v
  let U (u:L0):ℝ:=M u u-R u-S u
  have off1 (u v:L0)(uv:u≠v)(v0:v≠0):M u v=R u+S v:=by
    by_cases u0:u=0
    · subst u;simp[R,S,v0]
    · by_cases vq:v=q u
      · subst v;simp[R,S,u0,(hq u).2]
      · have h:=Z u 0 v (q u) u0 uv (hq u).1.symm v0.symm (hq u).2.symm vq
        simp[R,S,u0,v0]
        linarith
  have off (u v:L0)(uv:u≠v):M u v=R u+S v:=by
    by_cases v0:v=0
    · subst v
      by_cases u1:u=1
      · subst u;simp[S]
      · obtain ⟨z,zu,z1,z0⟩:=spare3 u 1 0
        have a:=off1 u z zu.symm z0
        have b:=off1 1 z z1.symm z0
        have m:=Z u 1 0 z u1 uv zu.symm (by decide) z1.symm z0.symm
        simp[S]
        linarith
    · exact off1 u v uv v0
  refine ⟨R,S,U,?_⟩
  intro a b
  by_cases h:a=b
  · subst b;simp[U]
  · simp[h,off a b h]
structure DiagForm where
  c:ℝ
  A:I→L0→ℝ
  B:J→L0→ℝ
  U:I→J→L0→ℝ
def DiagForm.eval (g:DiagForm)(a:I→L0)(b:J→L0):ℝ:=
  g.c+(∑x,g.A x (a x))+(∑y,g.B y (b y))+∑x,∑y,if a x=b y then g.U x y (a x) else 0
def DNormal (g:DiagForm)(H:ℝ):Prop:=∀a b,IndexedTight a b→g.eval a b=H
theorem diagonalise (f:F0)(Z:∀x y,RectZero (f.F x y)):
    ∃g:DiagForm,∀a b,f.eval a b=g.eval a b:=by
  choose R S U h using fun x y=>table_additive (f.F x y) (Z x y)
  let g : DiagForm := {
    c := f.c,
    A := fun x u => f.A x u + (∑ y, R x y u),
    B := fun y v => f.B y v + (∑ x, S x y v),
    U := U }
  refine ⟨g,?_⟩
  intro a b
  unfold OrdForm.eval DiagForm.eval
  simp only[h,g,Finset.sum_add_distrib]
  have e:(∑x:I,∑y:J,S x y (b y))=∑y:J,∑x:I,S x y (b y):=Finset.sum_comm
  rw[e]
  ring
theorem swap_delta (M:L0→ℝ)(u:L0):
    M u-M (σ u)=(M 0-M 1)*(hfun u:ℝ):=by
  fin_cases u <;>norm_num[σ,Equiv.swap_apply_def,hfun]
theorem swap_diag_delta (M:L0→ℝ)(u v:L0):
    (if u=v then M u else 0)-(if σ u=σ v then M (σ u) else 0)=
      (M 0-M 1)*(gh u v:ℝ):=by
  by_cases h:u=v
  · subst v;simpa[gh] using swap_delta M u
  · simp[h,σ.injective.ne h,gh]
theorem diag_swap (g:DiagForm)(a:I→L0)(b:J→L0):
    g.eval a b-g.eval (σ∘a) (σ∘b)=
    withMarg (fun x y=>g.U x y 0-g.U x y 1) (fun x=>g.A x 0-g.A x 1) (fun y=>g.B y 0-g.B y 1) a b:=by
  unfold DiagForm.eval withMarg joint
  simp only[Function.comp_apply]
  have A:(∑x,g.A x (a x))-(∑x,g.A x (σ (a x)))=∑x,(g.A x 0-g.A x 1)*(hfun (a x):ℝ):=by
    rw[←Finset.sum_sub_distrib];simp only[swap_delta]
  have B:(∑y,g.B y (b y))-(∑y,g.B y (σ (b y)))=∑y,(g.B y 0-g.B y 1)*(hfun (b y):ℝ):=by
    rw[←Finset.sum_sub_distrib];simp only[swap_delta]
  have J:(∑x,∑y,if a x=b y then g.U x y (a x) else 0)-
    (∑x,∑y,if σ (a x)=σ (b y) then g.U x y (σ (a x)) else 0)=
    ∑x,∑y,(g.U x y 0-g.U x y 1)*(gh (a x) (b y):ℝ):=by
    simp only[←Finset.sum_sub_distrib,swap_diag_delta]
  linarith
def relabelDiag (g:DiagForm)(π:Equiv.Perm L0):DiagForm where
  c:=g.c
  A:=fun x u=>g.A x (π u)
  B:=fun y v=>g.B y (π v)
  U:=fun x y u=>g.U x y (π u)
theorem relabelDiag_eval (g:DiagForm)(π:Equiv.Perm L0)(a:I→L0)(b:J→L0):
    (relabelDiag g π).eval a b=g.eval (π∘a) (π∘b):=by
  classical
  unfold DiagForm.eval relabelDiag
  simp[Function.comp_apply,π.injective.eq_iff]
theorem diag_label_const
    (Hrank:∀c:I→J→ℝ,∀α:I→ℝ,∀β:J→ℝ,NullMarg c α β→(∀x y,c x y=0)∧(∀x,α x=0)∧∀y,β y=0)
    (g:DiagForm)(H:ℝ)(N:DNormal g H):
    (∀x y a b,g.U x y a=g.U x y b)∧(∀x a b,g.A x a=g.A x b)∧∀y a b,g.B y a=g.B y b:=by
  have one (a b:L0)(ne:a≠b):
      (∀x y,g.U x y a=g.U x y b)∧(∀x,g.A x a=g.A x b)∧∀y,g.B y a=g.B y b:=by
    obtain ⟨π,p0,p1⟩:=perm_two a b ne
    let G:=relabelDiag g π
    have N':DNormal G H:=by
      intro a' b' t;rw[relabelDiag_eval];exact N _ _ (perm_tight π a' b' t)
    have NN:NullMarg (fun x y=>G.U x y 0-G.U x y 1) (fun x=>G.A x 0-G.A x 1) (fun y=>G.B y 0-G.B y 1):=by
      intro a' b' t
      rw[←diag_swap,N' _ _ t,N' _ _ (perm_tight σ a' b' t),sub_self]
    obtain ⟨C,A,B⟩:=Hrank _ _ _ NN
    refine ⟨?_,?_,?_⟩
    · intro x y;exact sub_eq_zero.mp (by simpa[G,relabelDiag,p0,p1] using C x y)
    · intro x;exact sub_eq_zero.mp (by simpa[G,relabelDiag,p0,p1] using A x)
    · intro y;exact sub_eq_zero.mp (by simpa[G,relabelDiag,p0,p1] using B y)
  refine ⟨?_,?_,?_⟩
  · intro x y a b;by_cases h:a=b
    · subst b;rfl
    · exact (one a b h).1 x y
  · intro x a b;by_cases h:a=b
    · subst b;rfl
    · exact (one a b h).2.1 x
  · intro y a b;by_cases h:a=b
    · subst b;rfl
    · exact (one a b h).2.2 y
theorem indexed_reduce
    (S:∀c:I→J→ℝ,NullJoint gs c→∀x y,c x y=0)
    (A:∀c:I→J→ℝ,NullJoint ga c→∀x y,c x y=0)
    (Hrank:∀c:I→J→ℝ,∀α:I→ℝ,∀β:J→ℝ,NullMarg c α β→(∀x y,c x y=0)∧(∀x,α x=0)∧∀y,β y=0)
    (f:F0)(H:ℝ)(N:INormal f H):
    ∃U:I→J→ℝ,∃K:ℝ,∀a b,f.eval a b=K+∑x,∑y,if a x=b y then U x y else 0:=by
  obtain ⟨g,E⟩:=diagonalise f (fun x y=>all_rect_zero S A f H N x y)
  have N':DNormal g H:=fun a b t=>(E a b).symm.trans (N a b t)
  obtain ⟨D,A',B'⟩:=diag_label_const Hrank g H N'
  refine ⟨fun x y=>g.U x y 0,g.c+(∑x,g.A x 0)+(∑y,g.B y 0),?_⟩
  intro a b;rw[E];unfold DiagForm.eval
  simp only[D _ _ _ 0,A' _ _ 0,B' _ _ 0]
def idxForm (f:OrdForm A0 B0 L0):F0 where
  c:=f.c
  A:=fun i c=>f.A (ax.symm i) c
  B:=fun j c=>f.B (byx.symm j) c
  F:=fun i j c d=>f.F (ax.symm i) (byx.symm j) c d
theorem idx_eval (f:OrdForm A0 B0 L0)(a:I→L0)(b:J→L0):
    (idxForm f).eval a b=f.eval (a∘ax) (b∘byx):=by
  unfold OrdForm.eval idxForm
  simp only[Function.comp_apply]
  have A:(∑i:I,f.A (ax.symm i) (a i))=∑x:A0,f.A x (a (ax x)):=
    Fintype.sum_equiv ax.symm _ _ (fun i=>by simp)
  have B:(∑j:J,f.B (byx.symm j) (b j))=∑y:B0,f.B y (b (byx y)):=
    Fintype.sum_equiv byx.symm _ _ (fun i=>by simp)
  have F:(∑i:I,∑j:J,f.F (ax.symm i) (byx.symm j) (a i) (b j))=
    ∑x:A0,∑y:B0,f.F x y (a (ax x)) (b (byx y)):=by
    apply Fintype.sum_equiv ax.symm
    intro i
    apply Fintype.sum_equiv byx.symm
    intro j;simp
  rw[A,B,F]
theorem idx_lin (U:I→J→ℝ)(a:I→L0)(b:J→L0):
    (∑i:I,∑j:J,if a i=b j then U i j else 0)=
    lin (fun p:A0×B0=>U (ax p.1) (byx p.2)) (a∘ax) (b∘byx):=by
  classical
  unfold lin;simp only[Fintype.sum_prod_type,Function.comp_apply]
  apply Fintype.sum_equiv ax.symm
  intro i
  apply Fintype.sum_equiv byx.symm
  intro j
  by_cases h:a i=b j <;>simp[h]
theorem ordinary_normal_from
    (S:∀c:I→J→ℝ,NullJoint gs c→∀x y,c x y=0)
    (A:∀c:I→J→ℝ,NullJoint ga c→∀x y,c x y=0)
    (Hrank:∀c:I→J→ℝ,∀α:I→ℝ,∀β:J→ℝ,NullMarg c α β→(∀x y,c x y=0)∧(∀x,α x=0)∧∀y,β y=0):
    ordinaryNormal (C:=L0) (w 0):=by
  classical
  intro f H N
  have IN:INormal (idxForm f) H:=by intro a b t;rw[idx_eval];exact N _ _ t
  obtain ⟨U,K,E⟩:=indexed_reduce S A Hrank (idxForm f) H IN
  let v:Arr A0 B0:=fun p=>U (ax p.1) (byx p.2)
  have expr (a:A0→L0)(b:B0→L0):f.eval a b=K+lin v a b:=by
    have h:=E (a∘ax.symm) (b∘byx.symm)
    rw[idx_eval,idx_lin] at h
    simpa[v,Function.comp_def] using h
  have Nv (a:A0→L0)(b:B0→L0)(t:loss (w 0) a b=1):lin v a b=H-K:=by
    have h:=expr a b;rw[N _ _ t] at h;linarith
  obtain ⟨q,Hq⟩:=full_normal 0 v (H-K) Nv
  refine ⟨q,K,?_⟩
  intro a b
  have e:lin v a b=q*lin (realW (w 0)) a b:=by
    unfold lin;rw[Finset.mul_sum]
    apply Finset.sum_congr rfl;intro p _
    by_cases h:a p.1=b p.2 <;>simp[h,Hq]
  rw[expr,e];ring
#print axioms ordinary_normal_from
end
end OrdinaryExcess
