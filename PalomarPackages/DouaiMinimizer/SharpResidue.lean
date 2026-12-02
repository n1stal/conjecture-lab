module
public import SharpCircuit
public import SharpResidueCore
@[expose] public section
namespace DouaiSharp
open Finset
def residue {n:ℕ}(u:ℕ→Fin n→ℤ)(i:ℕ):Fin n→ZMod 2:=fun j=>(u i j:ZMod 2)
theorem den_mod_two {d:ℕ}(h:1≤d):(den d:ZMod 2)=0:=
  (ZMod.natCast_eq_zero_iff _ _).mpr (den_dvd (i:=1) h)
theorem coef_succ (k i:ℕ)(hi:i<k):coef (k+1) i=(den k+1)*coef k i:=by
  unfold coef;rw [den,mul_comm (den k),Nat.mul_div_assoc]
  exact dvd_trans (dvd_mul_left _ (den i)) (den_dvd (show i+1≤k by omega))
theorem coef_diag (k:ℕ):coef (k+1) k=den k:=by
  unfold coef;rw [den,Nat.mul_div_cancel _ (by omega)]
theorem greedy_mod_sum {d:ℕ}(hd:1≤d)(u:ℕ→ℤ):
    (∑i∈range d,(coef d i:ZMod 2)*(u i:ZMod 2))=(u 0:ZMod 2):=by
  induction d,hd using Nat.le_induction with
  | base=>norm_num [sum_range_succ,coef,den]
  | succ k hk ih=>
    rw [sum_range_succ,coef_diag,den_mod_two hk,zero_mul,add_zero,←ih]
    apply sum_congr rfl;intro i hi;rw [coef_succ _ _ (mem_range.mp hi)]
    push_cast;rw [den_mod_two hk];simp
theorem greedy_collision_of_balance {d:ℕ}(hd:1≤d)(u:ℕ→ℤ)
    (h:(∑i∈range (d+1),model d i*(u i:ℝ))=0):(u 0:ZMod 2)=(u d:ZMod 2):=by
  have hp:(0:ℝ)<den d:=by exact_mod_cast den_pos d
  rw [sum_range_succ] at h
  have hm:∀i∈range d,(coef d i:ℝ)*(u i:ℝ)=(den d:ℝ)*(model d i*(u i:ℝ)):=by
    intro i hi;rw [coef_eq d i (mem_range.mp hi)];simp [model,mem_range.mp hi,mul_assoc]
  have hi:(∑i∈range d,(coef d i:ℝ)*(u i:ℝ))+(u d:ℝ)=0:=by
    rw [sum_congr rfl hm,←mul_sum]
    simp only [model,lt_self_iff_false,ite_false] at h
    field_simp [hp.ne'] at h
    simpa [model] using h
  have hz:(∑i∈range d,(coef d i:ℤ)*u i)+u d=0:=by exact_mod_cast hi
  have he:=congrArg (fun z:ℤ=>(z:ZMod 2)) hz
  push_cast at he
  rw [greedy_mod_sum hd u] at he
  have hh: -(u d:ZMod 2)=(u d:ZMod 2):=by
    exact neg_eq_iff_add_eq_zero.mpr (by rw [←two_mul,show (2:ZMod 2)=0 by decide,zero_mul])
  exact ((eq_neg_of_add_eq_zero_left he).trans hh)

theorem greedy_sharp {d:ℕ}(hd:2≤d)(v:ℝ)
    (h:v≤(∑i∈range (d+1),(model d i)^2)-2*model d 0*model d d):
    v<(∑i∈range d,(term i)^2):=by
  have p:(1:ℝ)<den d:=by exact_mod_cast den_strict (show 0<d by omega)
  rw [model_square_sum] at h
  have e:model d 0=1/2:=by norm_num [model,show 0<d by omega,term,den]
  rw [e] at h
  simp only [model,lt_self_iff_false,ite_false] at h
  have H:1/(den d:ℝ)^2<1/(den d:ℝ):=by
    apply one_div_lt_one_div_of_lt (by linarith)
    nlinarith [mul_pos (show 0<(den d:ℝ) by linarith) (sub_pos.mpr p)]
  linarith
theorem model_penalty {n d:ℕ}(hd:2≤d)(u:ℕ→Fin n→ℤ)
    (hu:∀j,(∑i∈range (d+1),model d i*(u i j:ℝ))=0):
    penalty (range (d+1)) (residue u) (model d)<∑i∈range d,(term i)^2:=by
  apply greedy_sharp hd
  apply penalty_pair
  · intro i _;unfold model;split <;> first | exact (term_pos _).le | positivity
  · simp
  · simp
  · omega
  · exact funext (fun j=>greedy_collision_of_balance (d:=d) (by omega) (fun i=>u i j) (hu j))
end DouaiSharp
#print axioms DouaiSharp.greedy_collision_of_balance
