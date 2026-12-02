module
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Tactic.Ring

@[expose] public section
namespace BinaryTwoClub
open Finset Matrix
open scoped BigOperators

def moore {R:Type*}[CommRing R]{n:ℕ}(v:Fin n→R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j=>v j^(2^i.val)

def binarySum {R:Type*}[CommRing R]{n:ℕ}(v:Fin n→R)(s:Fin n→ZMod 2) : R :=
  ∑ i, if s i=0 then 0 else v i

noncomputable def mooreProd {R:Type*}[CommRing R]{n:ℕ}(v:Fin n→R) : R :=
  ∏ s:Fin n→ZMod 2, if s=0 then 1 else binarySum v s

theorem moore_det_succ {R:Type*}[CommRing R][CharP R 2](n:ℕ)(v:Fin (n+1)→R) :
    (moore v).det = v 0 * (moore fun j:Fin n=>(v j.succ)^2+v 0*v j.succ).det := by
  let A := moore v
  let B : Matrix (Fin (n+1)) (Fin (n+1)) R :=
    Matrix.of fun i j=>Fin.cases (v j) (fun k=>(v j^2+v 0*v j)^(2^k.val)) i
  have hdet : A.det=B.det := by
    apply Matrix.det_eq_of_forall_row_eq_smul_add_pred (fun i=>v 0^(2^i.val))
    · intro j
      simp [A,B,moore]
    · intro i j
      simp only [A,B,moore,Matrix.of_apply,Fin.cases_succ,Fin.val_succ,Fin.val_castSucc]
      rw [add_pow_char_pow (p:=2),mul_pow,pow_succ']
      have htwo : (2:R)=0 := CharP.cast_eq_zero R 2
      rw [←pow_mul]
      have hdouble : v 0^(2^i.val)*v j^(2^i.val)+v 0^(2^i.val)*v j^(2^i.val)=0 := by
        rw [←two_mul,htwo,zero_mul]
      rw [add_assoc,hdouble,add_zero]
  change A.det=_
  rw [hdet,Matrix.det_succ_column_zero,Fin.sum_univ_succ]
  have hzero (i:Fin n) : B i.succ 0=0 := by
    have htwo : (2:R)=0 := CharP.cast_eq_zero R 2
    simp only [B,of_apply,Fin.cases_succ]
    have h : v 0^2+v 0*v 0=0 := by rw [pow_two,←two_mul,htwo,zero_mul]
    rw [h,zero_pow (by positivity)]
  simp only [hzero,mul_zero,zero_mul,sum_const_zero,add_zero,Fin.val_zero,pow_zero,one_mul]
  congr 1

def splitBinary (n:ℕ) : (Fin (n+1)→ZMod 2) ≃ ((Fin n→ZMod 2)×ZMod 2) where
  toFun s := (fun i=>s i.succ,s 0)
  invFun p := Fin.cons (α:=fun _=>ZMod 2) p.2 p.1
  left_inv s := by funext i; refine Fin.cases ?_ (fun i=>?_) i <;> simp
  right_inv p := by ext i <;> simp

theorem binarySum_cons {R:Type*}[CommRing R]{n:ℕ}(v:Fin (n+1)→R)(s:Fin n→ZMod 2)(a:ZMod 2):
    binarySum v (Fin.cons (α:=fun _=>ZMod 2) a s)= (if a=0 then 0 else v 0)+binarySum (fun i:Fin n=>v i.succ) s := by
  simp [binarySum,Fin.sum_univ_succ]

theorem cons_zero_iff {n:ℕ}(s:Fin n→ZMod 2)(a:ZMod 2) :
    Fin.cons (α:=fun _=>ZMod 2) a s=0 ↔ a=0 ∧ s=0 := by
  constructor
  · intro h
    exact ⟨congrFun h 0,funext fun i=>congrFun h i.succ⟩
  · rintro ⟨rfl,rfl⟩
    funext i
    refine Fin.cases ?_ (fun j=>?_) i <;> rfl

theorem binarySum_zero {R:Type*}[CommRing R]{n:ℕ}(v:Fin n→R) : binarySum v 0=0 := by
  simp [binarySum]

theorem binarySum_quad {R:Type*}[CommRing R][CharP R 2]{n:ℕ}(v:Fin n→R)(s:Fin n→ZMod 2)(a:R) :
    binarySum (fun i=>v i^2+a*v i) s =
      binarySum v s * (a+binarySum v s) := by
  unfold binarySum
  rw [mul_add,←pow_two,sum_pow_char (p:=2),Finset.sum_mul]
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  split <;> simp_all
  ring

theorem mooreProd_succ {R:Type*}[CommRing R][CharP R 2](n:ℕ)(v:Fin (n+1)→R) :
    mooreProd v = v 0 * mooreProd (fun j:Fin n=>v j.succ^2+v 0*v j.succ) := by
  classical
  let w : Fin n→R := fun j=>v j.succ^2+v 0*v j.succ
  unfold mooreProd
  rw [Fintype.prod_equiv (splitBinary n) _ (fun p=>if Fin.cons (α:=fun _=>ZMod 2) p.2 p.1=0 then 1 else binarySum v (Fin.cons (α:=fun _=>ZMod 2) p.2 p.1))]
  · rw [Fintype.prod_prod_type]
    have h (s:Fin n→ZMod 2) :
        (∏ a:ZMod 2, if Fin.cons (α:=fun _=>ZMod 2) a s=0 then 1 else binarySum v (Fin.cons (α:=fun _=>ZMod 2) a s)) =
          (if s=0 then v 0 else 1)*(if s=0 then 1 else binarySum w s) := by
      rw [show (Finset.univ:Finset (ZMod 2))={0,1} by decide,Finset.prod_insert (by decide),Finset.prod_singleton]
      simp only [cons_zero_iff,binarySum_cons]
      by_cases hs:s=0
      · simp [hs,binarySum_zero]
      · simp [hs,binarySum_quad,w]
    simp_rw [h]
    rw [Finset.prod_mul_distrib]
    congr 1
    · rw [Finset.prod_eq_single (0:Fin n→ZMod 2)]
      · simp
      · intro s _ hs; simp [hs]
      · simp
  · intro s
    rw [show Fin.cons (α:=fun _=>ZMod 2) ((splitBinary n) s).2 ((splitBinary n) s).1=s from (splitBinary n).left_inv s]

theorem moore_product {R:Type*}[CommRing R][CharP R 2]{n:ℕ}(v:Fin n→R) :
    (moore v).det=mooreProd v := by
  induction n with
  | zero =>
    have h : ∀ s:Fin 0→ZMod 2,s=0 := fun s=>funext fun i=>Fin.elim0 i
    rw [Matrix.det_isEmpty]
    unfold mooreProd
    simp only [h]; simp
  | succ n ih =>
    rw [moore_det_succ,mooreProd_succ,ih]

#print axioms moore_product
end BinaryTwoClub
