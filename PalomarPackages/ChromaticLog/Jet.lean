module
public import ThetaPoly
public import Mathlib.Data.Rat.Cast.Order
@[expose] public section
namespace ChromaticLog
open Polynomial

abbrev Jet (R : Type*) := R × R × R
def jAdd {R : Type*} [Add R] (a b : Jet R) : Jet R :=
  (a.1+b.1,a.2.1+b.2.1,a.2.2+b.2.2)
def jMul {R : Type*} [CommRing R] (a b : Jet R) : Jet R :=
  (a.1*b.1,a.2.1*b.1+a.1*b.2.1,a.2.2*b.1+2*a.2.1*b.2.1+a.1*b.2.2)
def jConst {R : Type*} [Zero R] (c : R) : Jet R := (c,0,0)
def jVar {R : Type*} [Zero R] [One R] (x : R) : Jet R := (x,1,0)
def jPow {R : Type*} [CommRing R] (a : Jet R) : ℕ → Jet R
  | 0 => jConst 1
  | n+1 => jMul (jPow a n) a

def pathJet {R : Type*} [CommRing R] (x : R) : ℕ → Jet R × Jet R
  | 0 => (jConst 1,jConst 0)
  | s+1 =>
    let p := pathJet x s
    (jMul (jVar (x-1)) p.2, jAdd p.1 (jMul (jVar (x-2)) p.2))

def thetaJet {R : Type*} [CommRing R] (x : R) (m s : ℕ) : Jet R :=
  let p := pathJet x (s+1)
  jAdd (jMul (jVar x) (jPow p.1 m))
       (jMul (jMul (jVar x) (jVar (x-1))) (jPow p.2 m))

noncomputable def evalJet (x : ℝ) (p : Polynomial ℝ) : Jet ℝ :=
  (p.eval x,p.derivative.eval x,p.derivative.derivative.eval x)

theorem evalJet_add (x : ℝ) (p q : Polynomial ℝ) :
    evalJet x (p+q)=jAdd (evalJet x p) (evalJet x q) := by
  simp [evalJet,jAdd,Polynomial.derivative_add]

theorem evalJet_mul (x : ℝ) (p q : Polynomial ℝ) :
    evalJet x (p*q)=jMul (evalJet x p) (evalJet x q) := by
  simp [evalJet,jMul,Polynomial.derivative_mul,Polynomial.derivative_add]
  ring

theorem evalJet_one (x : ℝ) : evalJet x 1=jConst 1 := by simp [evalJet,jConst]
theorem evalJet_zero (x : ℝ) : evalJet x 0=jConst 0 := by simp [evalJet,jConst]
theorem evalJet_X (x : ℝ) : evalJet x X=jVar x := by simp [evalJet,jVar]
theorem evalJet_X_sub_one (x : ℝ) : evalJet x (X-1)=jVar (x-1) := by
  simp [evalJet,jVar,Polynomial.derivative_sub]
theorem evalJet_X_sub_two (x : ℝ) : evalJet x (X-2)=jVar (x-2) := by
  simp [evalJet,jVar,Polynomial.derivative_sub]

theorem evalJet_pow (x : ℝ) (p : Polynomial ℝ) (n : ℕ) :
    evalJet x (p^n)=jPow (evalJet x p) n := by
  induction n with
  | zero => simp [jPow,evalJet_one]
  | succ n ih => rw [pow_succ,evalJet_mul,ih,jPow]

theorem evalJet_path (x : ℝ) (n : ℕ) :
    (evalJet x (pathPoly n).1,evalJet x (pathPoly n).2)=pathJet x n := by
  induction n with
  | zero => simp [pathPoly,pathJet,evalJet_one,evalJet_zero]
  | succ n ih =>
    have h1 := congrArg Prod.fst ih
    have h2 := congrArg Prod.snd ih
    change evalJet x (pathPoly n).1=(pathJet x n).1 at h1
    change evalJet x (pathPoly n).2=(pathJet x n).2 at h2
    simp [pathPoly,pathJet,evalJet_mul,evalJet_add,evalJet_X_sub_one,evalJet_X_sub_two,h1,h2]

theorem evalJet_theta (x : ℝ) (m s : ℕ) :
    evalJet x (thetaPoly m s)=thetaJet x m s := by
  have h1 := congrArg Prod.fst (evalJet_path x (s+1))
  have h2 := congrArg Prod.snd (evalJet_path x (s+1))
  change evalJet x (pathPoly (s+1)).1=(pathJet x (s+1)).1 at h1
  change evalJet x (pathPoly (s+1)).2=(pathJet x (s+1)).2 at h2
  simp [thetaPoly,thetaJet,evalJet_add,evalJet_mul,evalJet_pow,evalJet_X,
    evalJet_X_sub_one,h1,h2]

def mapJet {R S : Type*} (f : R→S) (a : Jet R) : Jet S := (f a.1,f a.2.1,f a.2.2)
theorem mapJet_add {R S : Type*} [CommRing R] [CommRing S] (f : R→+*S) (a b : Jet R) :
    mapJet f (jAdd a b)=jAdd (mapJet f a) (mapJet f b) := by simp [mapJet,jAdd]
theorem mapJet_mul {R S : Type*} [CommRing R] [CommRing S] (f : R→+*S) (a b : Jet R) :
    mapJet f (jMul a b)=jMul (mapJet f a) (mapJet f b) := by simp [mapJet,jMul,show f (2:R)=(2:S) by rw [← one_add_one_eq_two, map_add, map_one, one_add_one_eq_two]]
theorem mapJet_const {R S : Type*} [CommRing R] [CommRing S] (f : R→+*S) (c : R) :
    mapJet f (jConst c)=jConst (f c) := by simp [mapJet,jConst]
theorem mapJet_var {R S : Type*} [CommRing R] [CommRing S] (f : R→+*S) (x : R) :
    mapJet f (jVar x)=jVar (f x) := by simp [mapJet,jVar]
theorem mapJet_pow {R S : Type*} [CommRing R] [CommRing S] (f : R→+*S) (a : Jet R) (n : ℕ) :
    mapJet f (jPow a n)=jPow (mapJet f a) n := by
  induction n with
  | zero => simp [jPow,mapJet_const]
  | succ n ih => rw [jPow,mapJet_mul,ih,jPow]

theorem mapJet_path {R S : Type*} [CommRing R] [CommRing S] (f : R→+*S) (x : R) (n : ℕ) :
    (mapJet f (pathJet x n).1,mapJet f (pathJet x n).2)=pathJet (f x) n := by
  induction n with
  | zero => simp [pathJet,mapJet_const]
  | succ n ih =>
    have h1 := congrArg Prod.fst ih
    have h2 := congrArg Prod.snd ih
    change mapJet f (pathJet x n).1=(pathJet (f x) n).1 at h1
    change mapJet f (pathJet x n).2=(pathJet (f x) n).2 at h2
    simp [pathJet,mapJet_mul,mapJet_add,mapJet_var,h1,h2,show f (2:R)=(2:S) by rw [← one_add_one_eq_two, map_add, map_one, one_add_one_eq_two]]

theorem mapJet_theta {R S : Type*} [CommRing R] [CommRing S] (f : R→+*S) (x : R) (m s : ℕ) :
    mapJet f (thetaJet x m s)=thetaJet (f x) m s := by
  have h1 := congrArg Prod.fst (mapJet_path f x (s+1))
  have h2 := congrArg Prod.snd (mapJet_path f x (s+1))
  change mapJet f (pathJet x (s+1)).1=(pathJet (f x) (s+1)).1 at h1
  change mapJet f (pathJet x (s+1)).2=(pathJet (f x) (s+1)).2 at h2
  simp [thetaJet,mapJet_add,mapJet_mul,mapJet_var,mapJet_pow,h1,h2]

end ChromaticLog
