module
public import InfiniteNormal
public import Mathlib.Data.Fintype.Card
@[expose] public section
namespace InfiniteEquality
open scoped BigOperators
noncomputable section
set_option maxRecDepth 5000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
variable {X Y C Z V:Type} [Fintype X][Fintype Y]
/-- Any ordinary full-probability score, allowing redundant one-party
coordinates and a constant. This avoids normalization-gauge choices
during the induction. -/
structure OrdForm (X Y C:Type) where
  c:ℝ
  A:X→C→ℝ
  B:Y→C→ℝ
  F:X→Y→C→C→ℝ
def OrdForm.eval (f:OrdForm X Y C)(a:X→C)(b:Y→C):ℝ:=
  f.c+(∑x,f.A x (a x))+(∑y,f.B y (b y))+∑x,∑y,f.F x y (a x) (b y)
def eqForm (w:Table X Y):OrdForm X Y C:=by
  classical exact ⟨0,fun _ _=>0,fun _ _=>0,fun x y u v=>if u=v then realW w (x,y) else 0⟩
theorem eqForm_eval (w:Table X Y)(a:X→C)(b:Y→C):(eqForm w).eval a b=lin (realW w) a b:=by
  classical simp[OrdForm.eval,eqForm,lin,Fintype.sum_prod_type]
def subtractForm (f:OrdForm X Y C)(t:ℝ)(w:Table X Y):OrdForm X Y C:=
  {f with F:=fun x y u v=>f.F x y u v-t*(eqForm w).F x y u v}
theorem subtract_eval (f:OrdForm X Y C)(t:ℝ)(w:Table X Y)(a:X→C)(b:Y→C):
    (subtractForm f t w).eval a b=f.eval a b-t*lin (realW w) a b:=by
  rw[←eqForm_eval w a b]
  simp[OrdForm.eval,subtractForm,eqForm,Finset.sum_sub_distrib,Finset.mul_sum]
  ring
def ordinaryNormal {X Y C:Type}[Fintype X][Fintype Y](w:Table X Y):Prop:=
  ∀f:OrdForm X Y C,∀c:ℝ,(∀a:X→C,∀b:Y→C,loss w a b=1→f.eval a b=c)→
  ∃t k:ℝ,∀a b,f.eval a b=t*lin (realW w) a b+k
def patch {X C:Type}(a:X→C)(x:X)(u:C):X→C:=by
  classical exact fun i=>if i=x then u else a i
theorem patch_self {X C:Type}(a:X→C)(x:X)(u:C):patch a x u x=u:=by classical simp[patch]
theorem patch_ne {X C:Type}(a:X→C){x i:X}(h:i≠x)(u:C):patch a x u i=a i:=by classical simp[patch,h]
theorem patch_sum {X C:Type}[Fintype X](f:X→C→ℝ)(a:X→C)(x:X)(u v:C):
    (∑i,f i (patch a x u i))-(∑i,f i (patch a x v i))=f x u-f x v:=by
  classical rw[←Finset.sum_sub_distrib,Finset.sum_eq_single x]
  · simp[patch_self]
  · intro i _ hi;simp[patch_ne a hi]
  · simp
theorem eval_diffA (f:OrdForm X Y C)(a:X→C)(b:Y→C)(x:X)(u v:C):
    f.eval (patch a x u) b-f.eval (patch a x v) b=
    f.A x u-f.A x v+∑y,(f.F x y u (b y)-f.F x y v (b y)):=by
  have h:=patch_sum f.A a x u v
  have h':=patch_sum (fun i u=>∑y,f.F i y u (b y)) a x u v
  rw[Finset.sum_sub_distrib] 
  unfold OrdForm.eval
  linarith
def mix (f:OrdForm X Y C)(x:X)(y:Y)(u u' v v':C):ℝ:=
  (f.F x y u v-f.F x y u' v)-(f.F x y u v'-f.F x y u' v')
theorem eval_mix (f:OrdForm X Y C)(a:X→C)(b:Y→C)(x:X)(y:Y)(u u' v v':C):
    (f.eval (patch a x u) (patch b y v)-f.eval (patch a x u') (patch b y v))-
    (f.eval (patch a x u) (patch b y v')-f.eval (patch a x u') (patch b y v'))=
      mix f x y u u' v v':=by
  rw[eval_diffA,eval_diffA]
  have h:=patch_sum (fun j t=>f.F x j u t-f.F x j u' t) b y v v'
  unfold mix
  linarith
omit [Fintype X][Fintype Y] in
theorem mix_subtract (f:OrdForm X Y C)(t:ℝ)(w:Table X Y)(x:X)(y:Y)(u u' v v':C):
    mix (subtractForm f t w) x y u u' v v'=mix f x y u u' v v'-t*mix (eqForm w) x y u u' v v':=by
  unfold mix subtractForm;ring
omit [Fintype X][Fintype Y] in
theorem eq_mix (w:Table X Y)(x:X)(y:Y)(u v:C)(h:u≠v):
    mix (eqForm w) x y u v u v=2*realW w (x,y):=by
  classical
  simp[eqForm,mix,h,h.symm];ring
theorem loss_embed(f:C→Z)(hf:Function.Injective f)(w:Table X Y)(a:X→C)(b:Y→C):
    loss w (f∘a) (f∘b)=loss w a b:=by
  classical unfold loss
  apply Finset.sum_congr rfl;intro p _
  have H:=pass_embed f hf w a b p
  by_cases h:pass w a b p
  · rw[err_zero (H.mpr h),err_zero h]
  · rw[err_one (fun z=>h (H.mp z)),err_one h]
theorem lin_embed(f:C→Z)(hf:Function.Injective f)(w:Arr X Y)(a:X→C)(b:Y→C):
    lin w (f∘a) (f∘b)=lin w a b:=by
  classical simp[lin,hf.eq_iff]
/-- A parametrization of all letters except the chosen reserved letter. -/
def avoid (r:Option C)(u:C):Option C:=by classical exact Equiv.swap none r (some u)
omit [Fintype X][Fintype Y] in
theorem avoid_inj (r:Option C):Function.Injective (avoid r):=by
  classical
  intro u v h
  exact Option.some.inj ((Equiv.swap none r).injective h)
omit [Fintype X][Fintype Y] in
theorem avoid_ne (r:Option C)(u:C):avoid r u≠r:=by
  classical
  intro h
  have e:Equiv.swap none r (some u)=Equiv.swap none r none:=by simpa[avoid] using h
  have z:some u=(none:Option C):=(Equiv.swap none r).injective e
  contradiction
omit [Fintype X][Fintype Y] in
theorem avoid_surj (r u:Option C)(h:u≠r):∃v:C,avoid r v=u:=by
  classical
  let π:Equiv.Perm (Option C):=Equiv.swap none r
  cases e:π.symm u with
  | none =>have z:=congrArg π e; simp[π] at z;exact (h z).elim
  | some v =>exact ⟨v,by change π (some v)=u;rw[←e,Equiv.apply_symm_apply]⟩
def restrictForm (f:OrdForm (Option X) (Option Y) (Option C))(r:Option C):OrdForm X Y C where
  c:=f.c+f.A none r+f.B none r+f.F none none r r
  A:=fun x u=>f.A (some x) (avoid r u)+f.F (some x) none (avoid r u) r
  B:=fun y v=>f.B (some y) (avoid r v)+f.F none (some y) r (avoid r v)
  F:=fun x y u v=>f.F (some x) (some y) (avoid r u) (avoid r v)
theorem restrict_eval (f:OrdForm (Option X) (Option Y) (Option C))(r:Option C)(a:X→C)(b:Y→C):
    (restrictForm f r).eval a b=f.eval (attach (avoid r∘a) r) (attach (avoid r∘b) r):=by
  classical simp[restrictForm,OrdForm.eval,attach,Fintype.sum_option,Finset.sum_add_distrib]
  ring
theorem reserved_loss (D:Shape X Y V)(r:Option C)(a:X→Option C)(b:Y→Option C)
    (ha:∀x,a x≠r)(hb:∀y,b y≠r):
    loss (liftW D) (attach a r) (attach b r)=loss D.w a b:=by
  classical
  unfold loss;simp only[Fintype.sum_prod_type,Fintype.sum_option]
  have A(x:X):err (liftW D) (attach a r) (attach b r) (some x,none)=0:=by
    apply err_zero;cases h:D.ma x<;>simp[pass,liftW,attach,h,ha]
  have B(y:Y):err (liftW D) (attach a r) (attach b r) (none,some y)=0:=by
    apply err_zero;cases h:D.mb y<;>simp[pass,liftW,attach,h,(hb y).symm]
  have nn:err (liftW D) (attach a r) (attach b r) (none,none)=0:=by apply err_zero;simp[pass,liftW,attach]
  have H(x:X)(y:Y):err (liftW D) (attach a r) (attach b r) (some x,some y)=err D.w a b (x,y):=by
    have q:pass (liftW D) (attach a r) (attach b r) (some x,some y)↔pass D.w a b (x,y):=by simp[pass,liftW,attach]
    by_cases t:pass D.w a b (x,y)
    · rw[err_zero (q.mpr t),err_zero t]
    · rw[err_one (fun z=>t (q.mp z)),err_one t]
  simp only[A,B,nn,H,Finset.sum_const_zero,zero_add,add_zero]
theorem reserved_score (D:Shape X Y V)(r:Option C)(a:X→Option C)(b:Y→Option C)
    (ha:∀x,a x≠r)(hb:∀y,b y≠r):
    lin (realW (liftW D)) (attach a r) (attach b r)=lin (realW D.w) a b+1:=by
  have h:=score_loss (liftShape D).signs (attach a r) (attach b r)
  change lin (realW (liftW D)) (attach a r) (attach b r)=(posCount (liftW D):ℝ)-(loss (liftW D) (attach a r) (attach b r):ℝ) at h
  rw[h,reserved_loss D r a b ha hb,lift_posCount,score_loss D.signs]
  push_cast;ring
theorem restrict_normal (D:Shape X Y V)(N:ordinaryNormal (C:=C) D.w)
    (f:OrdForm (Option X) (Option Y) (Option C))(c:ℝ)
    (con:∀a b,loss (liftW D) a b=1→f.eval a b=c):
    ∀r:Option C,∃t k:ℝ,∀a:X→Option C,∀b:Y→Option C,
      (∀x,a x≠r)→(∀y,b y≠r)→f.eval (attach a r) (attach b r)=t*lin (realW D.w) a b+k:=by
  classical intro r
  have h(a:X→C)(b:Y→C)(T:loss D.w a b=1):(restrictForm f r).eval a b=c:=by
    rw[restrict_eval]
    apply con
    exact (reserved_loss D r (avoid r∘a) (avoid r∘b) (fun x=>avoid_ne r (a x)) (fun y=>avoid_ne r (b y))).trans ((loss_embed _ (avoid_inj r) D.w a b).trans T)
  obtain ⟨t,k,H⟩:=N _ c h
  refine ⟨t,k,?_⟩
  intro a b ha hb
  choose A hA using fun x=>avoid_surj r (a x) (ha x)
  choose B hB using fun y=>avoid_surj r (b y) (hb y)
  have ea:avoid r∘A=a:=funext hA
  have eb:avoid r∘B=b:=funext hB
  have z:=H A B
  rw[restrict_eval,ea,eb] at z
  have E:lin (realW D.w) a b=lin (realW D.w) A B:=by rw[←ea,←eb,lin_embed _ (avoid_inj r)]
  exact z.trans (by rw[E])
end
end InfiniteEquality

