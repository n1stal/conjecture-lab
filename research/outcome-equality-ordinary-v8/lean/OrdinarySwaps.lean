module
public import OrdinaryRankCore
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
abbrev F0:=OrdForm I J L0
def INormal (f:F0)(H:ℝ):Prop:=∀a b,IndexedTight a b→f.eval a b=H
def relabel (f:F0)(π:Equiv.Perm L0):F0 where
  c:=f.c
  A:=fun x u=>f.A x (π u)
  B:=fun y v=>f.B y (π v)
  F:=fun x y u v=>f.F x y (π u) (π v)
theorem relabel_eval (f:F0)(π:Equiv.Perm L0)(a:I→L0)(b:J→L0):
    (relabel f π).eval a b=f.eval (π∘a) (π∘b):=rfl
theorem perm_tight (π:Equiv.Perm L0)(a:I→L0)(b:J→L0)(h:IndexedTight a b):
    IndexedTight (π∘a) (π∘b):=by
  unfold IndexedTight at *
  change loss (w 0) (π∘(a∘ax)) (π∘(b∘byx))=1
  rw[loss_embed π π.injective,h]
theorem relabel_normal (f:F0)(H:ℝ)(N:INormal f H)(π:Equiv.Perm L0):INormal (relabel f π) H:=by
  intro a b h;rw[relabel_eval];exact N _ _ (perm_tight π a b h)
def σ:Equiv.Perm L0:=Equiv.swap 0 1
def τ:Equiv.Perm L0:=Equiv.swap 2 3
def ρ:Equiv.Perm L0:=(Equiv.swap 0 2).trans (Equiv.swap 1 3)
def hs (u v:L0):ℤ:=hfun u*sfun v
def sh (u v:L0):ℤ:=sfun u*hfun v
def D (f:F0)(x:I)(y:J):ℝ:=f.F x y 0 2-f.F x y 1 2-f.F x y 0 3+f.F x y 1 3
def E (f:F0)(x:I)(y:J):ℝ:=f.F x y 2 0-f.F x y 3 0-f.F x y 2 1+f.F x y 3 1
theorem dd_marg (M:L0→ℝ)(u:L0):
    M u-M (σ u)-M (τ u)+M (σ (τ u))=0:=by
  fin_cases u <;>norm_num[σ,τ,Equiv.swap_apply_def]
theorem dd_table (M:L0→L0→ℝ)(u v:L0):
    M u v-M (σ u) (σ v)-M (τ u) (τ v)+M (σ (τ u)) (σ (τ v))=
      (M 0 2-M 1 2-M 0 3+M 1 3)*(hs u v:ℝ)+
      (M 2 0-M 3 0-M 2 1+M 3 1)*(sh u v:ℝ):=by
  fin_cases u <;>fin_cases v <;>norm_num[σ,τ,Equiv.swap_apply_def,hs,sh,hfun,sfun] <;>ring
theorem rho_h (u:L0):hfun (ρ u)=sfun u:=by
  fin_cases u <;>decide
theorem rho_s (u:L0):sfun (ρ u)=hfun u:=by
  fin_cases u <;>decide
theorem dd_normal (f:F0)(H:ℝ)(N:INormal f H)(a:I→L0)(b:J→L0)(t:IndexedTight a b):
    joint hs (D f) a b+joint sh (E f) a b=0:=by
  have h0:=N a b t
  have h1:=N _ _ (perm_tight σ a b t)
  have h2:=N _ _ (perm_tight τ a b t)
  have h3:=N _ _ (perm_tight σ _ _ (perm_tight τ a b t))
  have H0:f.eval a b-f.eval (σ∘a) (σ∘b)-f.eval (τ∘a) (τ∘b)+f.eval (σ∘τ∘a) (σ∘τ∘b)=0:=by
    rw[h0,h1,h2,h3];ring
  have A:(∑x,f.A x (a x))-(∑x,f.A x (σ (a x)))-(∑x,f.A x (τ (a x)))+
    (∑x,f.A x (σ (τ (a x))))=0:=by
      rw[←Finset.sum_sub_distrib,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
      simp[dd_marg]
  have B:(∑y,f.B y (b y))-(∑y,f.B y (σ (b y)))-(∑y,f.B y (τ (b y)))+
    (∑y,f.B y (σ (τ (b y))))=0:=by
      rw[←Finset.sum_sub_distrib,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
      simp[dd_marg]
  have J:(∑x,∑y,f.F x y (a x) (b y))-(∑x,∑y,f.F x y (σ (a x)) (σ (b y)))-
    (∑x,∑y,f.F x y (τ (a x)) (τ (b y)))+
    (∑x,∑y,f.F x y (σ (τ (a x))) (σ (τ (b y))))=
    joint hs (D f) a b+joint sh (E f) a b:=by
      simp only[←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
      unfold joint
      rw[←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl;intro x _
      rw[←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl;intro y _
      exact dd_table (f.F x y) (a x) (b y)
  unfold OrdForm.eval at H0
  simp only[Function.comp_apply] at H0
  linarith
theorem pair_swap_normal (f:F0)(H:ℝ)(N:INormal f H)(a:I→L0)(b:J→L0)(t:IndexedTight a b):
    joint sh (D f) a b+joint hs (E f) a b=0:=by
  have z:=dd_normal f H N _ _ (perm_tight ρ a b t)
  simpa[joint,hs,sh,rho_h,rho_s,Function.comp_apply] using z
theorem joint_coeff_add (g:L0→L0→ℤ)(c d:I→J→ℝ)(a:I→L0)(b:J→L0):
    joint g (fun x y=>c x y+d x y) a b=joint g c a b+joint g d a b:=by
  simp[joint,add_mul,Finset.sum_add_distrib]
theorem joint_coeff_sub (g:L0→L0→ℤ)(c d:I→J→ℝ)(a:I→L0)(b:J→L0):
    joint g (fun x y=>c x y-d x y) a b=joint g c a b-joint g d a b:=by
  simp[joint,sub_mul,Finset.sum_sub_distrib]
theorem joint_func_add (g h:L0→L0→ℤ)(c:I→J→ℝ)(a:I→L0)(b:J→L0):
    joint (fun u v=>g u v+h u v) c a b=joint g c a b+joint h c a b:=by
  simp[joint,mul_add,Finset.sum_add_distrib]
theorem joint_func_sub (g h:L0→L0→ℤ)(c:I→J→ℝ)(a:I→L0)(b:J→L0):
    joint (fun u v=>g u v-h u v) c a b=joint g c a b-joint h c a b:=by
  simp[joint,mul_sub,Finset.sum_sub_distrib]
theorem null_rectS (f:F0)(H:ℝ)(N:INormal f H):NullJoint gs (fun x y=>D f x y+E f x y):=by
  intro a b t
  have z:=dd_normal f H N a b t
  have z':=pair_swap_normal f H N a b t
  change joint (fun u v=>hs u v+sh u v) (fun x y=>D f x y+E f x y) a b=0
  rw[joint_func_add,joint_coeff_add,joint_coeff_add]
  linarith
theorem null_rectA (f:F0)(H:ℝ)(N:INormal f H):NullJoint ga (fun x y=>D f x y-E f x y):=by
  intro a b t
  have z:=dd_normal f H N a b t
  have z':=pair_swap_normal f H N a b t
  change joint (fun u v=>hs u v-sh u v) (fun x y=>D f x y-E f x y) a b=0
  rw[joint_func_sub,joint_coeff_sub,joint_coeff_sub]
  linarith
def setPerm (π:Equiv.Perm L0)(s t:L0):Equiv.Perm L0:=π.trans (Equiv.swap (π s) t)
theorem setPerm_here (π:Equiv.Perm L0)(s t:L0):setPerm π s t s=t:=by simp[setPerm]
theorem setPerm_fix (π:Equiv.Perm L0)(s t z:L0)(ne:z≠s)(he:π z≠t):
    setPerm π s t z=π z:=by
  simp[setPerm,Equiv.swap_apply_def,π.injective.ne ne,he]
theorem perm_two (a b:L0)(ab:a≠b):∃π:Equiv.Perm L0,π 0=a∧π 1=b:=by
  let p:=setPerm (Equiv.refl L0) 0 a
  have p0:p 0=a:=setPerm_here _ _ _
  let q:=setPerm p 1 b
  have q0:q 0=a:=by rw[show q 0=p 0 from setPerm_fix p 1 b 0 (by decide) (by rwa[p0]),p0]
  exact ⟨q,q0,setPerm_here _ _ _⟩
theorem perm_four (a b c d:L0)(ab:a≠b)(ac:a≠c)(ad:a≠d)(bc:b≠c)(bd:b≠d)(cd:c≠d):
    ∃π:Equiv.Perm L0,π 0=a∧π 1=b∧π 2=c∧π 3=d:=by
  obtain ⟨p,p0,p1⟩:=perm_two a b ab
  let q:=setPerm p 2 c
  have q0:q 0=a:=by rw[show q 0=p 0 from setPerm_fix p 2 c 0 (by decide) (by rwa[p0]),p0]
  have q1:q 1=b:=by rw[show q 1=p 1 from setPerm_fix p 2 c 1 (by decide) (by rwa[p1]),p1]
  have q2:q 2=c:=setPerm_here _ _ _
  let r:=setPerm q 3 d
  have r0:r 0=a:=by rw[show r 0=q 0 from setPerm_fix q 3 d 0 (by decide) (by rwa[q0]),q0]
  have r1:r 1=b:=by rw[show r 1=q 1 from setPerm_fix q 3 d 1 (by decide) (by rwa[q1]),q1]
  have r2:r 2=c:=by rw[show r 2=q 2 from setPerm_fix q 3 d 2 (by decide) (by rwa[q2]),q2]
  exact ⟨r,r0,r1,r2,setPerm_here _ _ _⟩
def RectZero (M:L0→L0→ℝ):Prop:=∀a b c d,a≠b→a≠c→a≠d→b≠c→b≠d→c≠d→M a c-M b c-M a d+M b d=0
theorem all_rect_zero
    (S:∀c:I→J→ℝ,NullJoint gs c→∀x y,c x y=0)
    (A:∀c:I→J→ℝ,NullJoint ga c→∀x y,c x y=0)
    (f:F0)(H:ℝ)(N:INormal f H)(x:I)(y:J):RectZero (f.F x y):=by
  intro a b c d ab ac ad bc bd cd
  obtain ⟨π,p0,p1,p2,p3⟩:=perm_four a b c d ab ac ad bc bd cd
  let F:=relabel f π
  have NN:=relabel_normal f H N π
  have z:=S _ (null_rectS F H NN) x y
  have z':=A _ (null_rectA F H NN) x y
  have e:D F x y=0:=by linarith
  simpa[D,F,relabel,p0,p1,p2,p3] using e
#print axioms all_rect_zero
end
end OrdinaryExcess
