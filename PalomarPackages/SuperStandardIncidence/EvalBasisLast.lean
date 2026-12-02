module
public import Model
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Ring
@[expose] public section
namespace SuperStandardIncidence
open scoped BigOperators
noncomputable section

def lastFamily {n:ℕ}(F:Word (n+1)→Prop)(b:Bool)(x:Word n):Prop :=
  if b then F (Fin.snoc x false) ∧ F (Fin.snoc x true)
  else F (Fin.snoc x false) ∨ F (Fin.snoc x true)

theorem game_head (n:ℕ)(F:Word (n+1)→Prop)(c:Bool)(a:Word n):
    GameWin (n+1) F (Fin.cons c a) ↔
      (if c then GameWin n (fun x=>F (Fin.cons false x)) a ∧
                GameWin n (fun x=>F (Fin.cons true x)) a
       else GameWin n (fun x=>F (Fin.cons false x)) a ∨
                GameWin n (fun x=>F (Fin.cons true x)) a):=by
  rw [GameWin]
  simp only [Fin.cons_zero,Fin.tail_cons]

theorem game_last (n:ℕ)(F:Word (n+1)→Prop)(a:Word n)(b:Bool):
    GameWin (n+1) F (Fin.snoc a b)↔GameWin n (lastFamily F b) a:=by
  induction n with
  | zero =>
    have h (c:Bool):(Fin.cons c a : Word 1)=(Fin.snoc a c : Word 1):=by
      funext i
      have hi:i=0:=Fin.ext (by have:=i.isLt;omega)
      rw [hi,Fin.cons_zero,Fin.snoc_zero]
    rw [←h b,game_head]
    change (if b then F (Fin.cons false a) ∧ F (Fin.cons true a)
      else F (Fin.cons false a) ∨ F (Fin.cons true a)) ↔ lastFamily F b a
    rw [h false,h true]
    rfl
  | succ n ih =>
    let t:=Fin.tail a
    let c:=a 0
    have ha:a=Fin.cons c t:=(Fin.cons_self_tail a).symm
    rw [ha,←Fin.cons_snoc_eq_snoc_cons,game_head,game_head]
    have hchild (e:Bool):lastFamily (fun x=>F (Fin.cons e x)) b=
        (fun x:Word n=>lastFamily F b (Fin.cons e x)):=by
      funext x
      cases b <;> simp [lastFamily,Fin.cons_snoc_eq_snoc_cons]
    rw [ih (fun x=>F (Fin.cons false x)) t,ih (fun x=>F (Fin.cons true x)) t,
        hchild false,hchild true]

def snocWordEquiv (n:ℕ):Word n × Bool ≃ Word (n+1) where
  toFun x:=Fin.snoc x.1 x.2
  invFun x:=(Fin.init x,x (Fin.last n))
  left_inv x:=by rcases x with ⟨a,b⟩;simp
  right_inv x:=Fin.snoc_init_self x

theorem sum_word_snoc {K:Type*}[AddCommMonoid K]{n:ℕ}(f:Word (n+1)→K):
    (∑ a:Word (n+1),f a)=(∑ a:Word n,f (Fin.snoc a false))+
      ∑ a:Word n,f (Fin.snoc a true):=by
  calc
    _ = ∑ y:Word n × Bool,f (Fin.snoc y.1 y.2):=by
      apply Fintype.sum_equiv (snocWordEquiv n).symm
      intro x
      change f x=f ((snocWordEquiv n) ((snocWordEquiv n).symm x))
      rw [Equiv.apply_symm_apply]
    _ = _:=by
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_bool,Finset.sum_add_distrib]
      ac_rfl

def evalEntryK (K:Type*)[CommRing K]{n:ℕ}(a b:Word n):K :=
  if ∀i,a i=true→b i=true then 1 else 0

theorem evalEntryK_snoc (K:Type*)[CommRing K]{n:ℕ}(a x:Word n)(b c:Bool):
    evalEntryK K (Fin.snoc a b) (Fin.snoc x c)=
      if b then (if c then evalEntryK K a x else 0) else evalEntryK K a x:=by
  have H:(∀ i:Fin (n+1),(Fin.snoc a b : Word (n+1)) i=true→(Fin.snoc x c : Word (n+1)) i=true)↔
      (∀i,a i=true→x i=true) ∧ (b=true→c=true):=by
    constructor
    · intro h
      refine ⟨fun i=>?_,?_⟩
      · simpa using h i.castSucc
      · simpa using h (Fin.last n)
    · rintro ⟨h,hbc⟩ i
      refine Fin.lastCases ?_ (fun j=>?_) i
      · simpa using hbc
      · simpa using h j
  cases b <;> cases c <;> simp [evalEntryK,H]

def evalSumK {K:Type*}[CommRing K]{n:ℕ}(c:Word n→K)(b:Word n):K :=
  ∑ a:Word n,c a*evalEntryK K a b

theorem evalSumK_snoc_false {K:Type*}[CommRing K]{n:ℕ}(c:Word (n+1)→K)(b:Word n):
    evalSumK c (Fin.snoc b false)=evalSumK (fun a=>c (Fin.snoc a false)) b:=by
  unfold evalSumK
  rw [sum_word_snoc]
  simp [evalEntryK_snoc]

theorem evalSumK_snoc_true {K:Type*}[CommRing K]{n:ℕ}(c:Word (n+1)→K)(b:Word n):
    evalSumK c (Fin.snoc b true)=
      evalSumK (fun a=>c (Fin.snoc a false)+c (Fin.snoc a true)) b:=by
  unfold evalSumK
  rw [sum_word_snoc]
  simp_rw [evalEntryK_snoc]
  simp [add_mul,Finset.sum_add_distrib]

def evalSupport {K:Type*}[CommRing K](n:ℕ)(F:Word n→Prop)(c:Word n→K):Prop :=
  ∀a,¬GameWin n F a→c a=0

theorem evalSumK_add {K:Type*}[CommRing K]{n:ℕ}(c d:Word n→K)(b:Word n):
    evalSumK (fun a=>c a+d a) b=evalSumK c b+evalSumK d b:=by
  simp [evalSumK,add_mul,Finset.sum_add_distrib]

theorem evalSumK_sub {K:Type*}[CommRing K]{n:ℕ}(c d:Word n→K)(b:Word n):
    evalSumK (fun a=>c a-d a) b=evalSumK c b-evalSumK d b:=by
  simp [evalSumK,sub_mul,Finset.sum_sub_distrib]

end
end SuperStandardIncidence
