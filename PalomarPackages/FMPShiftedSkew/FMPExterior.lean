module
public import Mathlib.Algebra.Ring.Basic
public import Mathlib.Algebra.Ring.Commute
public import Mathlib.Algebra.BigOperators.Group.List.Lemmas
public import Mathlib.Tactic.Abel
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Tactic.NoncommRing
@[expose] public section
namespace FMPExterior

variable {R:Type*} [Ring R]

/-- Ordered subset products, with each chosen element kept in list order. -/
def orderedCoeff (v:List R) : ℕ→R
  | 0 => 1
  | k+1 => match v with
    | [] => 0
    | x::xs => orderedCoeff xs (k+1)+x*orderedCoeff xs k
termination_by v.length

def pairSum : List R→R
  | [] => 0
  | x::xs => x*xs.sum+pairSum xs

def Anti (v:List R) : Prop :=
  (∀ x∈v,x*x=0) ∧ ∀ x∈v,∀ y∈v,x*y=-(y*x)

theorem anti_tail {x:R} {xs:List R} (h:Anti (x::xs)) : Anti xs :=
  ⟨fun a ha=>h.1 a (by simp [ha]),fun a ha b hb=>h.2 a (by simp [ha]) b (by simp [hb])⟩

theorem anti_sum {x:R} {ys:List R} (h:∀ y∈ys,x*y=-(y*x)) :
    x*ys.sum=-(ys.sum*x) := by
  induction ys with
  | nil => simp
  | cons y ys ih =>
    have hy:=h y (by simp)
    have ht:=ih (fun z hz=>h z (by simp [hz]))
    simp only [List.sum_cons,mul_add,add_mul,hy,ht]
    abel

theorem sum_sq {xs:List R} (h:Anti xs) : xs.sum*xs.sum=0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx:=h.1 x (by simp)
    have ha:=anti_sum (x:=x) (ys:=xs) (fun y hy=>h.2 x (by simp) y (by simp [hy]))
    have hs:=ih (anti_tail h)
    simp only [List.sum_cons,mul_add,add_mul,hx,ha,hs]
    abel

theorem pair_commute {xs:List R} {x:R}
    (h:∀ y∈xs,x*y=-(y*x)) : Commute x (pairSum xs) := by
  induction xs with
  | nil => exact Commute.zero_right _
  | cons y ys ih =>
    have hy:=h y (by simp)
    have ht : ∀ z∈ys,x*z=-(z*x) := fun z hz=>h z (by simp [hz])
    have hsum:=anti_sum (x:=x) (ys:=ys) ht
    have hc:Commute x (y*ys.sum) := by
      show x*(y*ys.sum)=(y*ys.sum)*x
      calc
        _=(x*y)*ys.sum := by noncomm_ring
        _=-(y*x)*ys.sum := by rw [hy]
        _=-(y*(x*ys.sum)) := by noncomm_ring
        _=-(y*(-(ys.sum*x))) := by rw [hsum]
        _=_ := by noncomm_ring
    exact hc.add_right (ih ht)

theorem list_sum_commute {xs:List R} {a:R} (h:∀ x∈xs,Commute x a) : Commute xs.sum a := by
  induction xs with
  | nil => exact Commute.zero_left _
  | cons x xs ih =>
    rw [List.sum_cons]
    exact (h x (by simp)).add_left (ih (fun y hy=>h y (by simp [hy])))

theorem sum_commute_pair {xs:List R} (h:Anti xs) : Commute xs.sum (pairSum xs) :=
  list_sum_commute (fun x hx=>pair_commute (fun y hy=>h.2 x hx y hy))

theorem tail_pair_commute {x:R} {xs:List R} (h:Anti (x::xs)) :
    Commute (pairSum xs) (x*xs.sum) := by
  have hx:=pair_commute (x:=x) (xs:=xs) (fun y hy=>h.2 x (by simp) y (by simp [hy]))
  have hs:=sum_commute_pair (anti_tail h)
  exact hx.symm.mul_right hs.symm

theorem pair_cross_sq {x:R} {xs:List R} (h:Anti (x::xs)) :
    (x*xs.sum)*(x*xs.sum)=0 := by
  have hx:=h.1 x (by simp)
  have ha:=anti_sum (x:=x) (ys:=xs) (fun y hy=>h.2 x (by simp) y (by simp [hy]))
  have hs:xs.sum*x=-(x*xs.sum):=by rw [ha]; simp
  calc
    _=x*(xs.sum*x)*xs.sum := by noncomm_ring
    _=x*(-(x*xs.sum))*xs.sum := by rw [hs]
    _=-(x*x*xs.sum*xs.sum) := by noncomm_ring
    _=0 := by rw [hx]; simp

theorem sum_cross_zero {x:R} {xs:List R} (h:Anti (x::xs)) :
    (x+xs.sum)*(x*xs.sum)=0 := by
  have hx:=h.1 x (by simp)
  have ha:=anti_sum (x:=x) (ys:=xs) (fun y hy=>h.2 x (by simp) y (by simp [hy]))
  have hs:=sum_sq (anti_tail h)
  have hax:xs.sum*x=-(x*xs.sum):=by rw [ha]; simp
  calc
    _=(x*x)*xs.sum+(xs.sum*x)*xs.sum := by noncomm_ring
    _=0*xs.sum+(-(x*xs.sum))*xs.sum := by rw [hx,hax]
    _=-(x*(xs.sum*xs.sum)) := by noncomm_ring
    _=0 := by rw [hs]; simp

theorem nsmul_mul_aux (k:ℕ) (a b:R) : (k•a)*b=k•(a*b) := by
  induction k with
  | zero => simp
  | succ k ih => rw [succ_nsmul,succ_nsmul,add_mul,ih]

theorem mul_nsmul_aux (k:ℕ) (a b:R) : a*(k•b)=k•(a*b) := by
  induction k with
  | zero => simp
  | succ k ih => rw [succ_nsmul,succ_nsmul,mul_add,ih]

/-- Binomial expansion when the second summand is square-zero. -/
theorem pow_add_square_zero (a b:R) (h:Commute a b) (hb:b*b=0) (k:ℕ) :
    (a+b)^(k+1)=a^(k+1)+(k+1)•(b*a^k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,ih]
    have hc : a^k*b=b*a^k := (h.pow_left k).eq
    have hc' : a^(k+1)*b=b*a^(k+1) := (h.pow_left (k+1)).eq
    calc
      _=a^(k+1)*a+a^(k+1)*b+
        ((k+1)•(b*a^k))*a+((k+1)•(b*a^k))*b := by noncomm_ring
      _=a^(k+2)+b*a^(k+1)+(k+1)•(b*a^(k+1)) := by
        rw [hc',nsmul_mul_aux,nsmul_mul_aux]
        have hz:(b*a^k)*b=0:=by
          calc
            _=b*(a^k*b):=by noncomm_ring
            _=b*(b*a^k):=by rw [hc]
            _=0:=by rw [←mul_assoc,hb,zero_mul]
        rw [hz,nsmul_zero,add_zero,←pow_succ,show (b*a^k)*a=b*a^(k+1) by simp [pow_succ,mul_assoc]]
      _=a^(k+2)+(k+2)•(b*a^(k+1)) := by
        have he : (k+2)•(b*a^(k+1)) = (k+1)•(b*a^(k+1))+b*a^(k+1) := by
          exact succ_nsmul _ _
        rw [he]
        abel

theorem scalar_mul_nsmul (a b:ℕ) (z:R) : (a*b)•z=a•(b•z) := by
  induction a with
  | zero => simp
  | succ a ih => rw [Nat.succ_mul,add_nsmul,ih,succ_nsmul]

theorem orderedCoeff_zero (xs:List R) : orderedCoeff xs 0=1 := by rw [orderedCoeff.eq_def]

theorem orderedCoeff_nil_succ (q:ℕ) : orderedCoeff ([]:List R) (q+1)=0 := by
  rw [orderedCoeff.eq_def]

theorem orderedCoeff_cons_succ (x:R) (xs:List R) (q:ℕ) :
    orderedCoeff (x::xs) (q+1)=orderedCoeff xs (q+1)+x*orderedCoeff xs q := by
  rw [orderedCoeff.eq_def]

/-- Finite exterior exponential identity, entirely algebraic and without division. -/
theorem factorial_coeff (xs:List R) (h:Anti xs) (k:ℕ) :
    k.factorial•orderedCoeff xs (2*k)=(pairSum xs)^k ∧
    k.factorial•orderedCoeff xs (2*k+1)=xs.sum*(pairSum xs)^k := by
  induction xs generalizing k with
  | nil =>
    cases k with
    | zero =>
      simp [orderedCoeff_zero,orderedCoeff_nil_succ,pairSum]
    | succ k =>
      have he:2*(k+1)=2*k+1+1:=by omega
      rw [he,orderedCoeff_nil_succ,orderedCoeff_nil_succ]
      simp [pairSum]
  | cons x xs ih =>
    have ht:=anti_tail h
    have hc:=tail_pair_commute h
    have hb:=pair_cross_sq h
    have hz:=sum_cross_zero h
    cases k with
    | zero =>
      have he:=ih ht 0
      simp only [Nat.factorial_zero,one_nsmul,Nat.mul_zero,Nat.zero_add,pow_zero,
        orderedCoeff_zero,mul_one,List.sum_cons] at he ⊢
      rw [orderedCoeff_cons_succ,orderedCoeff_zero,he.2,mul_one,add_comm]
      simp
    | succ k =>
      have he:=ih ht (k+1)
      have hprev:=ih ht k
      have hA : (pairSum (x::xs))^(k+1) =
          (pairSum xs)^(k+1)+(k+1)•((x*xs.sum)*(pairSum xs)^k) := by
        rw [pairSum,add_comm (x*xs.sum),pow_add_square_zero _ _ hc hb]
      have hEven : (k+1).factorial•orderedCoeff (x::xs) (2*(k+1)) =
          (pairSum (x::xs))^(k+1) := by
        have hindex:2*(k+1)=2*k+1+1:=by omega
        rw [hindex,orderedCoeff_cons_succ,nsmul_add,←hindex,he.1,←mul_nsmul_aux,hA]
        congr 1
        rw [Nat.factorial_succ,scalar_mul_nsmul,hprev.2,mul_nsmul_aux]
        congr 1
        noncomm_ring
      refine ⟨hEven,?_⟩
      rw [orderedCoeff_cons_succ,nsmul_add,he.2,←mul_nsmul_aux,he.1,List.sum_cons,hA]
      have hC : (x+xs.sum)*((x*xs.sum)*(pairSum xs)^k)=0 := by
        rw [←mul_assoc,hz,zero_mul]
      rw [mul_add,mul_nsmul_aux,hC,nsmul_zero,add_zero]
      noncomm_ring

#print axioms factorial_coeff
#print axioms pow_add_square_zero
end FMPExterior
