module
public import FieldLine
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.GroupTheory.Perm.Basic
@[expose] public section
namespace ShapiroNullcone
open Equiv Matrix Polynomial
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {V K J:Type*} [hV:DecidableEq V] [hK:Field K] [hJ:Fintype J] [hDJ:DecidableEq J]

theorem swap_cycle {a b c:V}(hab:a≠b)(hbc:b≠c)(hca:c≠a):
    Equiv.swap a b * Equiv.swap b c = Equiv.swap b c * Equiv.swap c a :=by
  ext x
  by_cases ha:x=a
  · subst x; simp [Equiv.swap_apply_def,hab,hbc,hca,Ne.symm hab,Ne.symm hbc,Ne.symm hca]
  by_cases hb:x=b
  · subst x; simp [Equiv.swap_apply_def,hab,hbc,hca,Ne.symm hab,Ne.symm hbc,Ne.symm hca]
  by_cases hc:x=c
  · subst x; simp [Equiv.swap_apply_def,hab,hbc,hca,Ne.symm hab,Ne.symm hbc,Ne.symm hca]
  · simp [Equiv.swap_apply_def,ha,hb,hc]

theorem triangle_square (ρ:Equiv.Perm V→*Matrix J J K){a b c:V}
    (hab:a≠b)(hbc:b≠c)(hca:c≠a)(w:K)(hw:w^3=1)(hs:1+w+w^2=0):
    (ρ (Equiv.swap a b) + w • ρ (Equiv.swap b c) + w^2 • ρ (Equiv.swap c a))^2=0 :=by
  let A:=ρ (Equiv.swap a b)
  let B:=ρ (Equiv.swap b c)
  let C:=ρ (Equiv.swap c a)
  change (A+w•B+w^2•C)^2=0
  have hAA:A*A=1:=by simp [A,←map_mul]
  have hBB:B*B=1:=by simp [B,←map_mul]
  have hCC:C*C=1:=by simp [C,←map_mul]
  have hAB:A*B=B*C:=by simp only [A,B,C,←map_mul,swap_cycle hab hbc hca]
  have hBC:B*C=C*A:=by simp only [A,B,C,←map_mul,swap_cycle hbc hca hab]
  have hBA:B*A=A*C:=by
    simp only [A,B,C,←map_mul]
    rw [Equiv.swap_comm b c,Equiv.swap_comm a b,Equiv.swap_comm c a]
    exact congrArg ρ (swap_cycle hbc.symm hab.symm hca.symm)
  have hAC:A*C=C*B:=by
    simp only [A,B,C,←map_mul]
    rw [Equiv.swap_comm a b,Equiv.swap_comm c a,Equiv.swap_comm b c]
    exact congrArg ρ (swap_cycle hab.symm hca.symm hbc.symm)
  have hs2:1+w*w+w^2*w^2=0:=by
    have hw4:w^2*w^2=w:=by
      calc _ = w^3*w := by ring
           _ = w := by rw [hw,one_mul]
    rw [show w*w=w^2 by ring,hw4]
    linear_combination hs
  have hsw:w+w^2+w*w^2=0:=by
    rw [show w*w^2=w^3 by ring,hw]
    linear_combination hs
  rw [pow_two]
  simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,smul_add,smul_smul,hAA,hBB,hCC,
    ←hAB,←hBC,←hBA,←hAC]
  -- regroup the three cyclic-product contributions and three identity terms
  have hh:(1:Matrix J J K)+ (w*w) • 1+(w^2*w^2) • 1=0:=by
    calc _ = (1+w*w+w^2*w^2) • (1:Matrix J J K) := by simp [add_smul]
         _ = 0 := by rw [hs2,zero_smul]
  have hh1:w • (A*B)+w^2 • (A*B)+(w*w^2) • (A*B)=0:=by
    rw [←add_smul,←add_smul,hsw,zero_smul]
  have hh2:w • (B*A)+w^2 • (B*A)+(w*w^2) • (B*A)=0:=by
    rw [←add_smul,←add_smul,hsw,zero_smul]
  -- normalize coefficients and all products
  rw [mul_comm (w^2) w]
  calc _ = (1:Matrix J J K)+ (w*w) • 1+(w^2*w^2) • 1+
      (w • (A*B)+w^2 • (A*B)+(w*w^2) • (A*B))+
      (w • (B*A)+w^2 • (B*A)+(w*w^2) • (B*A)) := by abel
       _ = 0 := by rw [hh,hh1,hh2];simp

end
end ShapiroNullcone
