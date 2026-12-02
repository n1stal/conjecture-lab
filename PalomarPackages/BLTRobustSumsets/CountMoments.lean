module
public import Coupling

@[expose] public section
namespace RobustSumset
open Finset
open scoped BigOperators

noncomputable def hits {q d:ℕ} (y w:Word q d) : ℝ :=
  ∑ i:Fin d, if w i=y i then 1 else 0

noncomputable def centerDigit {q:ℕ}(b a:Fin q):ℝ :=
  (if a=b then 1 else 0)-1/(q:ℝ)

noncomputable def centerHits {q d:ℕ}(y w:Word q d):ℝ :=
  ∑ i:Fin d,centerDigit (y i) (w i)

theorem centerHits_eq {q d:ℕ}(y w:Word q d):
    centerHits y w = hits y w - (d:ℝ)/q := by
  simp [centerHits,centerDigit,hits,sum_sub_distrib,div_eq_mul_inv]

theorem center_cons {q d:ℕ}(y:Word q (d+1))(a:Fin q)(w:Word q d):
    centerHits y (Fin.cons a w)=centerDigit (y 0) a+centerHits (fun i=>y i.succ) w := by
  rw [centerHits,Fin.sum_univ_succ]
  rfl

theorem centerDigit_sum {q:ℕ}(hq:0<q)(b:Fin q):
    (∑ a:Fin q, centerDigit b a)=0 := by
  classical
  simp [centerDigit,sum_sub_distrib]
  field_simp; ring

theorem centerDigit_sq_sum {q:ℕ}(hq:0<q)(b:Fin q):
    (∑ a:Fin q,(centerDigit b a)^2)=(1:ℝ)-1/q := by
  classical
  have he (a:Fin q): (centerDigit b a)^2 =
      (if a=b then (1:ℝ) else 0)*(1-2/(q:ℝ))+(1/(q:ℝ))^2 := by
    unfold centerDigit
    split <;> ring
  simp_rw [he]
  simp [sum_add_distrib]
  field_simp; ring

theorem centerHits_mean {q:ℕ}(hq:0<q)(d:ℕ)(y:Word q d):
    avg q d (centerHits y)=0 := by
  induction d with
  | zero => simp [avg_zero,centerHits]
  | succ d ih =>
    rw [avg_succ]
    simp_rw [center_cons]
    have h (a:Fin q):avg q d (fun w=>centerDigit (y 0) a+centerHits (fun i=>y i.succ) w)=
        centerDigit (y 0) a := by
      rw [avg_add,avg_const _ _ hq,ih,add_zero]
    simp_rw [h]
    rw [centerDigit_sum hq,zero_div]

theorem centerHits_square {q:ℕ}(hq:0<q)(d:ℕ)(y:Word q d):
    avg q d (fun w=>centerHits y w ^ 2)=(d:ℝ)*(1-1/(q:ℝ))/q := by
  induction d with
  | zero => simp [avg_zero,centerHits]
  | succ d ih =>
    rw [avg_succ]
    have h (a:Fin q):
        avg q d (fun w=>centerHits y (Fin.cons a w)^2)=
          centerDigit (y 0) a ^ 2 + (d:ℝ)*(1-1/(q:ℝ))/q := by
      simp_rw [center_cons]
      have he : (fun w:Word q d=>(centerDigit (y 0) a+centerHits (fun i=>y i.succ) w)^2)=
          (fun w=>centerDigit (y 0) a^2 + (2*centerDigit (y 0) a)*centerHits (fun i=>y i.succ) w+
            centerHits (fun i=>y i.succ) w^2) := by
        funext w; ring
      rw [he,avg_add,avg_add,avg_const _ _ hq,avg_mul,centerHits_mean hq,ih,mul_zero,add_zero]
    simp_rw [h]
    rw [sum_add_distrib,centerDigit_sq_sum hq,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    push_cast
    have hq' : (q:ℝ)≠0 := by positivity
    field_simp
    ring

#print axioms centerHits_square
end RobustSumset
