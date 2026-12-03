module
public import FiniteMomentCore
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section
open Complex Finset
open scoped BigOperators ComplexConjugate
namespace SchmidtCollar
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option maxHeartbeats 700000

variable {Ω J:Type*}[Fintype Ω][Nonempty Ω][Fintype J][DecidableEq J]

def OrthogonalFamily (h:J→Ω→ℂ)(w:J→ℝ):Prop:=
  ∀i j,(𝔼 x,conj (h i x)*h j x)=if i=j then (w i:ℂ) else 0

def familyEval (h:J→Ω→ℂ)(c:J→ℂ)(x:Ω):ℂ:=∑i,c i*h i x

theorem family_parseval {h:J→Ω→ℂ}{w:J→ℝ}(ho:OrthogonalFamily h w)(c:J→ℂ):
    (𝔼 x,normSq (familyEval h c x))=∑i,w i*normSq (c i):=by
  have ex:(𝔼 x,(conj (familyEval h c x))*familyEval h c x)=
      ∑i,∑j,conj (c j)*c i*(𝔼 x,conj (h j x)*h i x):=by
    unfold familyEval
    simp only [map_sum,map_mul,Finset.sum_mul,Finset.mul_sum]
    rw [expect_sum_swap_complex]
    apply sum_congr rfl
    intro i _
    rw [expect_sum_swap_complex]
    apply sum_congr rfl
    intro j _
    rw [Finset.mul_expect]
    apply Finset.expect_congr rfl
    intro x _
    ring
  have hh (i j:J): (𝔼 x,conj (h i x)*h j x)=if i=j then (w i:ℂ) else 0:=ho i j
  simp_rw [hh] at ex
  simp_rw [mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at ex
  have e:=congrArg Complex.re ex
  simp only [←Complex.normSq_eq_conj_mul_self,expect_re,Complex.ofReal_re] at e
  rw [Complex.re_sum] at e
  convert e using 1
  apply sum_congr rfl
  intro i _
  rw [←Complex.ofReal_mul,Complex.ofReal_re]
  ring

theorem family_centered {h:J→Ω→ℂ}{w:J→ℝ}(ho:OrthogonalFamily h w)
    (o:J)(h0:∀x,h o x=1)(i:J)(hne:i≠o):
    (𝔼 x,h i x)=0:=by
  have e:=ho o i
  simpa [h0,Ne.symm hne] using e

def inflate (o:J)(C:ℝ)(w:J→ℝ)(i:J):ℝ:=
  (if i=o then 1 else C)*w i

/-- A one-coordinate orthogonal expansion has a fourth moment bounded
by a weighted coefficient square. Only the nonconstant coefficients
are inflated, which permits a dimension-independent degree bound. -/
theorem family_fourth {h:J→Ω→ℂ}{w:J→ℝ}(ho:OrthogonalFamily h w)
    (o:J)(h0:∀x,h o x=1)(w0:w o=1)(c:J→ℂ):
    (𝔼 x,(normSq (familyEval h c x))^2)≤
       (∑i,inflate o ((Fintype.card Ω:ℝ)+4) w i*normSq (c i))^2:=by
  let c'(i:J):ℂ:=if i=o then 0 else c i
  let s:=familyEval h c'
  let C:ℝ:=(Fintype.card Ω:ℝ)+4
  have split(x:Ω):familyEval h c x=c o+s x:=by
    unfold s familyEval
    have e:(∑i,c i*h i x)=∑i,((if i=o then c o else 0)+c' i*h i x):=by
      apply sum_congr rfl
      intro i _
      by_cases hi:i=o
      · subst i;simp [h0,c']
      · simp [hi,c']
    rw [e,Finset.sum_add_distrib]
    simp
  have hs:(𝔼 x,s x)=0:=by
    unfold s familyEval
    rw [expect_sum_swap_complex]
    apply sum_eq_zero
    intro i _
    rw [←Finset.mul_expect]
    by_cases hi:i=o
    · simp [c',hi]
    · rw [family_centered ho o h0 i hi,mul_zero]
  have sq:=family_parseval ho c'
  have weight_eq:normSq (c o)+C*(∑i,w i*normSq (c' i))=
        ∑i,inflate o C w i*normSq (c i):=by
    rw [Finset.mul_sum]
    calc
      _=(∑i,(if i=o then normSq (c o) else 0:ℝ))+∑i,C*(w i*normSq (c' i)):=by simp
      _=∑i,((if i=o then normSq (c o) else 0)+C*(w i*normSq (c' i))):=by rw [sum_add_distrib]
      _=_:=by
        apply sum_congr rfl
        intro i _
        by_cases hi:i=o
        · subst i;simp [inflate,c',w0]
        · simp [inflate,hi,c'];ring
  simp_rw [split]
  have H:=fourth_centered (c o) s hs
  change _≤(normSq (c o)+C*(𝔼 x,normSq (s x)))^2 at H
  rw [show (𝔼 x,normSq (s x))=(𝔼 x,normSq (familyEval h c' x)) by rfl,sq,weight_eq] at H
  exact H

def tupleSplit (n:ℕ)(T:Type*):(Fin (n+1)→T)≃T×(Fin n→T) where
  toFun a:=(a 0,Fin.tail a)
  invFun p:=Fin.cons p.1 p.2
  left_inv a:=by funext i;refine Fin.cases ?_ (fun j=>?_) i <;> simp [Fin.tail]
  right_inv p:=by ext <;> simp [Fin.tail]

theorem sum_tuple_cons {R T:Type*}[AddCommMonoid R][Fintype T]
    (n:ℕ)(f:(Fin (n+1)→T)→R):
    (∑a,f a)=∑i,∑a,f (Fin.cons i a):=by
  calc
    _=∑p:T×(Fin n→T),f (Fin.cons p.1 p.2):=Fintype.sum_equiv (tupleSplit n T) f (fun p=>f (Fin.cons p.1 p.2))
      (fun a=>congrArg f ((tupleSplit n T).left_inv a).symm)
    _=_:=Fintype.sum_prod_type _

theorem expect_tuple_cons (n:ℕ)(f:(Fin (n+1)→Ω)→ℝ):
    (𝔼 a,f a)=𝔼 i,𝔼 a,f (Fin.cons i a):=by
  have e:=Fintype.expect_equiv (tupleSplit n Ω) f (fun p=>f (Fin.cons p.1 p.2))
    (fun a=>congrArg f ((tupleSplit n Ω).left_inv a).symm)
  rw [e,←Finset.univ_product_univ]
  exact Finset.expect_product univ univ (fun p:Ω×(Fin n→Ω)=>f (Fin.cons p.1 p.2))
  
#print axioms family_parseval
#print axioms family_fourth
end
end SchmidtCollar
