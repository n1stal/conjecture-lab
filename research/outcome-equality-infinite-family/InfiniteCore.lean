module
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
@[expose] public section
namespace InfiniteEquality
open scoped BigOperators
noncomputable section
abbrev Table (X Y:Type):=X×Y→ℤ
abbrev Arr (X Y:Type):=X×Y→ℝ
def signed {X Y:Type}(w:Table X Y):Prop:=∀p,w p=1∨w p=0∨w p= -1
def pass {X Y C:Type}(w:Table X Y)(a:X→C)(b:Y→C)(p:X×Y):Prop:=
  (w p=1→a p.1=b p.2)∧(w p= -1→a p.1≠b p.2)
def perfect {X Y C:Type}(w:Table X Y)(a:X→C)(b:Y→C):Prop:=∀p,pass w a b p
def err {X Y C:Type}(w:Table X Y)(a:X→C)(b:Y→C)(p:X×Y):ℕ:=by
  classical exact if pass w a b p then 0 else 1
def loss {X Y C:Type}[Fintype X][Fintype Y](w:Table X Y)(a:X→C)(b:Y→C):ℕ:=∑p,err w a b p
def posCount {X Y:Type}[Fintype X][Fintype Y](w:Table X Y):ℕ:=∑p,if w p=1 then 1 else 0
def lin {X Y C:Type}[Fintype X][Fintype Y](f:Arr X Y)(a:X→C)(b:Y→C):ℝ:=by
  classical exact ∑p,if a p.1=b p.2 then f p else 0
def realW {X Y:Type}(w:Table X Y):Arr X Y:=fun p=>(w p:ℝ)
def normalProperty {X Y C:Type}[Fintype X][Fintype Y](w:Table X Y):Prop:=
  ∀f:Arr X Y,∀c:ℝ,(∀a:X→C,∀b:Y→C,loss w a b=1→lin f a b=c)→∃t:ℝ,∀p,f p=t*realW w p
variable {X Y C V:Type}
theorem err_zero {w:Table X Y}{a:X→C}{b:Y→C}{p:X×Y}(h:pass w a b p):err w a b p=0:=by
  classical simp[err,h]
theorem err_one {w:Table X Y}{a:X→C}{b:Y→C}{p:X×Y}(h:¬pass w a b p):err w a b p=1:=by
  classical simp[err,h]
theorem pass_embed {Z:Type}(f:C→Z)(inj:Function.Injective f)(w:Table X Y)(a:X→C)(b:Y→C)(p:X×Y):
    pass w (f∘a) (f∘b) p↔pass w a b p:=by
  simp[pass,inj.eq_iff]
theorem pass_neg {w:Table X Y}{a:X→C}{b:Y→C}{p:X×Y}(h:w p≠1)(hne:a p.1≠b p.2):
    pass w a b p:=⟨fun e=>(h e).elim,fun _=>hne⟩
theorem pass_pos {w:Table X Y}{a:X→C}{b:Y→C}{p:X×Y}(h:w p≠ -1)(he:a p.1=b p.2):
    pass w a b p:=⟨fun _=>he,fun e=>(h e).elim⟩
theorem pass_zero {w:Table X Y}{a:X→C}{b:Y→C}{p:X×Y}(h:w p=0):
    pass w a b p:=by simp[pass,h]
theorem loss_zero_iff [Fintype X][Fintype Y](w:Table X Y)(a:X→C)(b:Y→C):
    loss w a b=0↔perfect w a b:=by
  classical
  rw[loss,Finset.sum_eq_zero_iff]
  simp[err,perfect]
theorem only_fail [Fintype X][Fintype Y](w:Table X Y)(a:X→C)(b:Y→C)(e:X×Y)
    (h:¬pass w a b e)(all:∀p,p≠e→pass w a b p):loss w a b=1:=by
  classical
  unfold loss
  rw[Finset.sum_eq_single e]
  · exact err_one h
  · intro p _ hn;exact err_zero (all p hn)
  · simp
theorem lin_add [Fintype X][Fintype Y](f g:Arr X Y)(a:X→C)(b:Y→C):
    lin (f+g) a b=lin f a b+lin g a b:=by
  classical
  unfold lin;rw[←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  by_cases e:a p.1=b p.2 <;>simp[e]
theorem lin_submul [Fintype X][Fintype Y](f g:Arr X Y)(t:ℝ)(a:X→C)(b:Y→C):
    lin (fun p=>f p-t*g p) a b=lin f a b-t*lin g a b:=by
  classical
  unfold lin;rw[Finset.mul_sum,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p _
  by_cases e:a p.1=b p.2 <;>simp[e]
theorem score_loss [Fintype X][Fintype Y]{w:Table X Y}(h:signed w)(a:X→C)(b:Y→C):
    lin (realW w) a b=(posCount w:ℝ)-(loss w a b:ℝ):=by
  classical
  unfold lin realW posCount loss
  simp only [Nat.cast_sum]
  rw[←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl;intro p _
  rcases h p with z|z|z <;>by_cases e:a p.1=b p.2 <;>simp[err,pass,z,e]
/-- One monitor per underlying vertex. Duplicated settings are joined
by exactly the positive tests, every other test negative or absent. -/
structure Shape (X Y V:Type) where
  w:Table X Y
  va:X→V
  vb:Y→V
  ma:X→Bool
  mb:Y→Bool
  ai:Function.Injective va
  bi:Function.Injective vb
  signs:signed w
  pos:∀x y,w (x,y)=1↔va x=vb y
  cov:∀v:V,(∃x:X,ma x=true∧va x=v)∨(∃y:Y,mb y=true∧vb y=v)
  ex:∀x y,va x=vb y→(ma x=true↔mb y=false)
theorem Shape.partnerA (D:Shape X Y V)(x:X)(h:D.ma x=false):∃y:Y,D.mb y=true∧D.va x=D.vb y:=by
  rcases D.cov (D.va x) with ⟨i,mi,vi⟩|⟨j,mj,vj⟩
  · have e:=D.ai vi;subst i;simp[h] at mi
  · exact ⟨j,mj,vj.symm⟩
theorem Shape.partnerB (D:Shape X Y V)(y:Y)(h:D.mb y=false):∃x:X,D.ma x=true∧D.va x=D.vb y:=by
  rcases D.cov (D.vb y) with ⟨i,mi,vi⟩|⟨j,mj,vj⟩
  · exact ⟨i,mi,vi⟩
  · have e:=D.bi vj;subst j;simp[h] at mj
theorem Shape.otherMonA (D:Shape X Y V){x:X}(h:D.ma x=true){y:Y}(e:D.vb y=D.va x):D.mb y=false:=(D.ex x y e.symm).mp h
theorem Shape.otherMonB (D:Shape X Y V){y:Y}(h:D.mb y=true){x:X}(e:D.va x=D.vb y):D.ma x=false:=by
  cases m:D.ma x
  · rfl
  · have z: D.mb y=false:=(D.ex x y e).mp m
    simp[h] at z
def liftW (D:Shape X Y V):Table (Option X) (Option Y)
  | (some x,some y)=>D.w (x,y)
  | (some x,none)=>if D.ma x then -1 else 0
  | (none,some y)=>if D.mb y then -1 else 0
  | (none,none)=>1
def liftShape (D:Shape X Y V):Shape (Option X) (Option Y) (Option V) where
  w:=liftW D
  va:=Option.map D.va
  vb:=Option.map D.vb
  ma:=fun x=>x.elim true D.ma
  mb:=fun y=>y.elim false D.mb
  ai:=by intro i j h;cases i<;>cases j<;>simp_all[D.ai.eq_iff]
  bi:=by intro i j h;cases i<;>cases j<;>simp_all[D.bi.eq_iff]
  signs:=by
    rintro ⟨x,y⟩;cases x<;>cases y
    · simp[liftW]
    · simp[liftW]
    · simp[liftW]
    · exact D.signs _
  pos:=by
    intro x y;cases x<;>cases y
    · simp[liftW]
    · simp[liftW];split <;>simp
    · simp[liftW];split <;>simp
    · simp[liftW,D.pos]
  cov:=by
    intro v;cases v with
    | none=>exact Or.inl ⟨none,rfl,rfl⟩
    | some v=>
      rcases D.cov v with ⟨x,h,e⟩|⟨y,h,e⟩
      · exact Or.inl ⟨some x,h,congrArg some e⟩
      · exact Or.inr ⟨some y,h,congrArg some e⟩
  ex:=by
    intro x y h;cases x<;>cases y
    · simp
    · simp at h
    · simp at h
    · exact D.ex _ _ (Option.some.inj h)
/-- Append a new setting while embedding all old colours. -/
def reserve (a:X→C):Option X→Option C
  | none=>none
  | some x=>some (a x)
def attach (a:X→C)(c:C):Option X→C:=fun x=>x.elim c a
theorem lift_posCount [Fintype X][Fintype Y](D:Shape X Y V):
    posCount (liftW D)=posCount D.w+1:=by
  classical
  unfold posCount
  simp only[Fintype.sum_prod_type,Fintype.sum_option]
  have A(x:X):(if liftW D (some x,none)=1 then (1:ℕ) else 0)=0:=by cases h:D.ma x<;>simp[liftW,h]
  have B(y:Y):(if liftW D (none,some y)=1 then (1:ℕ) else 0)=0:=by cases h:D.mb y<;>simp[liftW,h]
  have C(x:X)(y:Y):(if liftW D (some x,some y)=1 then (1:ℕ) else 0)=(if D.w (x,y)=1 then 1 else 0):=rfl
  have dd:(if liftW D (none,none)=1 then (1:ℕ) else 0)=1:=rfl
  simp only[A,B,C,dd,Finset.sum_const_zero,zero_add,add_zero]
  omega
theorem reserve_loss [Fintype X][Fintype Y](D:Shape X Y V)(a:X→C)(b:Y→C):
    loss (liftW D) (reserve a) (reserve b)=loss D.w a b:=by
  classical
  unfold loss
  simp only[Fintype.sum_prod_type,Fintype.sum_option]
  have e(x:X)(y:Y):err (liftW D) (reserve a) (reserve b) (some x,some y)=err D.w a b (x,y):=by
    have z:pass (liftW D) (reserve a) (reserve b) (some x,some y)↔pass D.w a b (x,y):=by simp[pass,reserve,liftW]
    by_cases h:pass D.w a b (x,y)
    · rw[err_zero (z.mpr h),err_zero h]
    · rw[err_one (fun e=>h (z.mp e)),err_one h]
  have A(x:X):err (liftW D) (reserve a) (reserve b) (some x,none)=0:=by
    cases h:D.ma x<;>simp[err,pass,liftW,reserve,h]
  have B(y:Y):err (liftW D) (reserve a) (reserve b) (none,some y)=0:=by
    cases h:D.mb y<;>simp[err,pass,liftW,reserve,h]
  have nn:err (liftW D) (reserve a) (reserve b) (none,none)=0:=by simp[err,pass,liftW,reserve]
  simp only[e,A,B,nn,Finset.sum_const_zero,zero_add,add_zero]
theorem reserve_lin [Fintype X][Fintype Y](f:Arr (Option X) (Option Y))(a:X→C)(b:Y→C):
    lin f (reserve a) (reserve b)=f (none,none)+lin (fun p:X×Y=>f (some p.1,some p.2)) a b:=by
  classical
  unfold lin
  simp[Fintype.sum_prod_type,Fintype.sum_option,reserve]
theorem lin_new [Fintype X][Fintype Y][DecidableEq C](f:Arr (Option X) (Option Y))
    (a:Option X→C)(b:Option Y→C)
    (old:∀x y,f (some x,some y)=0):
    lin f a b=(if a none=b none then f (none,none) else 0)+
      (∑x,if a (some x)=b none then f (some x,none) else 0)+
      ∑y,if a none=b (some y) then f (none,some y) else 0:=by
  classical
  unfold lin
  simp only[Fintype.sum_prod_type,Fintype.sum_option]
  simp only[old,ite_self,Finset.sum_const_zero,add_zero]
  ring
end
end InfiniteEquality
