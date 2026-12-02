module
public import Means
public import Mathlib.Algebra.BigOperators.Fin
@[expose] public section

open scoped BigOperators
namespace RobustSumset

def mapWord {p q d : ℕ} (h : Fin p → Fin q) (w : Word p d) : Word q d :=
  fun i => h (w i)

theorem mapWord_cons {p q d : ℕ} (h:Fin p→Fin q) (a:Fin p) (w:Word p d) :
    mapWord h (Fin.cons a w) = Fin.cons (h a) (mapWord h w) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> rfl

theorem avg_mapWord {p q : ℕ} (h:Fin p→Fin q)
    (hbal:∀ f:Fin q→ℝ, (∑ a:Fin p, f (h a))/(p:ℝ)=(∑ b:Fin q,f b)/q)
    (d:ℕ) (f:Word q d→ℝ):
    avg p d (fun w=>f (mapWord h w))=avg q d f := by
  induction d with
  | zero =>
      rw [avg_zero,avg_zero]
      congr 1
      exact Subsingleton.elim _ _
  | succ d ih =>
      rw [avg_succ,avg_succ]
      simp_rw [mapWord_cons]
      calc
        (∑ a:Fin p,avg p d (fun w=>f (Fin.cons (h a) (mapWord h w))))/(p:ℝ)=
          (∑ a:Fin p,avg q d (fun w=>f (Fin.cons (h a) w)))/p := by
            congr 1
            exact Finset.sum_congr rfl (fun a _ => ih (fun w => f (Fin.cons (h a) w)))
        _ = _ := hbal (fun a => avg q d (fun w => f (Fin.cons a w)))

def leftBit (a:Fin 6):Fin 2 := if a.val<3 then 0 else 1

def rightBit (a:Fin 6):Fin 2 := if a.val=0 ∨ a.val=1 ∨ a.val=3 then 0 else 1

def sumBit (a b:Fin 2):Fin 3 := ⟨a.val+b.val,by omega⟩

def sumDigit (a:Fin 6):Fin 3 := sumBit (leftBit a) (rightBit a)

theorem left_bal (f:Fin 2→ℝ):
    (∑ a:Fin 6,f (leftBit a))/6=(∑ a:Fin 2,f a)/2 := by
  simp [Fin.sum_univ_succ,leftBit]; ring

theorem right_bal (f:Fin 2→ℝ):
    (∑ a:Fin 6,f (rightBit a))/6=(∑ a:Fin 2,f a)/2 := by
  simp [Fin.sum_univ_succ,rightBit]; ring

theorem sum_bal (f:Fin 3→ℝ):
    (∑ a:Fin 6,f (sumDigit a))/6=(∑ a:Fin 3,f a)/3 := by
  simp [Fin.sum_univ_succ,sumDigit,sumBit,leftBit,rightBit]
  ring

def bitSum {d:ℕ} (x y:Word 2 d):Word 3 d := fun i=>sumBit (x i) (y i)

noncomputable def joint (d:ℕ) (h:Word 2 d→Word 2 d→ℝ):ℝ :=
  avg 6 d (fun w=>h (mapWord leftBit w) (mapWord rightBit w))

noncomputable def pair (d:ℕ) (f g:Word 2 d→ℝ):ℝ :=
  joint d (fun x y=>f x * g y)

theorem joint_left (d:ℕ) (f:Word 2 d→ℝ):
    joint d (fun x _=>f x)=avg 2 d f := avg_mapWord leftBit left_bal d f

theorem joint_right (d:ℕ) (f:Word 2 d→ℝ):
    joint d (fun _ y=>f y)=avg 2 d f := avg_mapWord rightBit right_bal d f

theorem joint_sum (d:ℕ) (f:Word 3 d→ℝ):
    joint d (fun x y=>f (bitSum x y))=avg 3 d f := avg_mapWord sumDigit sum_bal d f

theorem joint_mono (d:ℕ) (h k:Word 2 d→Word 2 d→ℝ) (hle:∀ x y,h x y≤k x y):
    joint d h≤joint d k := avg_mono _ _ _ _ (fun _w=>hle _ _)

theorem joint_add (d:ℕ) (h k:Word 2 d→Word 2 d→ℝ):
    joint d (fun x y=>h x y+k x y)=joint d h+joint d k :=
  avg_add _ _ _ _

theorem joint_mul (d:ℕ) (c:ℝ) (h:Word 2 d→Word 2 d→ℝ):
    joint d (fun x y=>c*h x y)=c*joint d h := avg_mul _ _ _ _

theorem joint_succ (d:ℕ) (h:Word 2 (d+1)→Word 2 (d+1)→ℝ):
    joint (d+1) h=
      (2*joint d (fun x y=>h (Fin.cons 0 x) (Fin.cons 0 y))+
         joint d (fun x y=>h (Fin.cons 0 x) (Fin.cons 1 y))+
         joint d (fun x y=>h (Fin.cons 1 x) (Fin.cons 0 y))+
       2*joint d (fun x y=>h (Fin.cons 1 x) (Fin.cons 1 y)))/6 := by
  unfold joint
  rw [avg_succ]
  simp_rw [mapWord_cons]
  simp [Fin.sum_univ_succ,leftBit,rightBit]
  ring

theorem avg_two_succ (d:ℕ)(f:Word 2 (d+1)→ℝ):
    avg 2 (d+1) f =
      avg 2 d (fun w=>(f (Fin.cons 0 w)+f (Fin.cons 1 w))/2) := by
  rw [avg_succ]
  simp only [Fin.sum_univ_two]
  rw [div_eq_mul_inv]
  symm
  calc
    avg 2 d (fun w=>(f (Fin.cons 0 w)+f (Fin.cons 1 w))/2)=
        avg 2 d (fun w=>(1/2:ℝ)*(f (Fin.cons 0 w)+f (Fin.cons 1 w))) := by
      congr 1; funext w; ring
    _ = _ := by rw [avg_mul,avg_add]; ring

end RobustSumset
