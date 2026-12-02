module
public import MizziQuotient
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.Dynamics.PeriodicPts.Defs
@[expose] public section
namespace Mizzi
open Equiv Equiv.Perm

def Anti {V : Type*} (A : V→V→Prop) (p : Equiv.Perm V) : Prop :=
  ∀ u v, A (p u) (p⁻¹ v) ↔ A u v

theorem anti_pow {V : Type*} {A : V→V→Prop} {p : Equiv.Perm V} (h : Anti A p)
    (n : ℤ) (u v : V) : A ((p^n) u) ((p^(-n)) v) ↔ A u v := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [show (n:ℤ)+1 = 1+n by ring, show -(1+(n:ℤ)) = -1+(-n) by ring]
    simp only [zpow_add,zpow_one,zpow_neg_one,mul_apply]
    exact (h _ _).trans ih
  | pred n ih =>
    rw [show -(n:ℤ)-1 = -1+(-n) by ring, show -(-1+(-(n:ℤ))) = 1+(-(-n)) by ring]
    simp only [zpow_add,zpow_one,zpow_neg_one,mul_apply]
    -- simplify direct inverse generator rule
    have hinv (x y : V) : A (p⁻¹ x) (p y) ↔ A x y := by
      simpa using (h (p⁻¹ x) (p y)).symm
    exact (hinv _ _).trans ih

abbrev OrbitIndex {V : Type*} (p : Equiv.Perm V) := Quotient (Equiv.Perm.SameCycle.setoid p)

noncomputable def permM {V : Type*} (p : Equiv.Perm V) (i : OrbitIndex p) : ℕ :=
    Function.minimalPeriod (fun x=>p x) i.out

theorem permM_dvd_order {V : Type*} (p : Equiv.Perm V) (i : OrbitIndex p) :
    permM p i ∣ orderOf p := by
  have h : p ^ orderOf p • i.out = i.out := by rw [pow_orderOf_eq_one,one_smul]
  simpa [permM,Equiv.Perm.smul_def] using (MulAction.pow_smul_eq_iff_minimalPeriod_dvd.mp h)

theorem permM_pos {V : Type*} [Finite V] (p : Equiv.Perm V) (i : OrbitIndex p) : 0<permM p i := by
  have hd := permM_dvd_order p i
  have hp := orderOf_pos p
  by_contra hn
  have hz : permM p i=0 := by omega
  rw [hz,zero_dvd_iff] at hd
  omega

theorem zpow_eq_sub {V : Type*} (p : Equiv.Perm V) (x y : ℤ) (v : V) :
    (p^x) v = (p^y) v ↔ (p^(x-y)) v = v := by
  constructor
  · intro h
    have hh := congrArg (fun a => (p^(-y)) a) h
    rw [← mul_apply,← zpow_add,←mul_apply,←zpow_add] at hh
    rw [show -y+x=x-y by ring,show -y+y=0 by ring,zpow_zero,one_apply] at hh
    exact hh
  · intro h
    have hh := congrArg (fun a => (p^y) a) h
    rw [← mul_apply,← zpow_add,show y+(x-y)=x by ring] at hh
    exact hh

noncomputable def permModel {V : Type*} [Finite V] (p : Equiv.Perm V) :
    OrbitModel V (OrbitIndex p) where
  m := permM p
  m_pos := permM_pos p
  point i z := (p^z) i.out
  eq_iff i j x y := by
    constructor
    · intro h
      have hij : i=j := by
        have hsc : p.SameCycle i.out j.out := by
          have hi := Equiv.Perm.sameCycle_zpow_left (f:=p) (n:=x) (x:=i.out) (y:=j.out)
          have hj := Equiv.Perm.sameCycle_zpow_right (f:=p) (n:=y) (x:=(p^x) i.out) (y:=j.out)
          exact hi.mp (hj.mp (h.sameCycle p))
        have hh := Quotient.sound (s:=Equiv.Perm.SameCycle.setoid p) hsc
        simpa using hh
      subst j
      refine ⟨rfl,?_⟩
      have hh := (zpow_eq_sub p x y i.out).1 h
      have hsm : p^(x-y) • i.out = i.out := hh
      exact MulAction.zpow_smul_eq_iff_minimalPeriod_dvd.mp hsm
    · rintro ⟨rfl,hd⟩
      have hh : p^(x-y) • i.out = i.out := MulAction.zpow_smul_eq_iff_minimalPeriod_dvd.mpr hd
      exact (zpow_eq_sub p x y i.out).2 hh
  cover v := by
    let i : OrbitIndex p := Quotient.mk _ v
    have h : p.SameCycle i.out v := Quotient.exact (Quotient.out_eq i)
    obtain ⟨z,hz⟩ := h
    exact ⟨i,z,hz⟩

def permR {V : Type*} (A : V→V→Prop) (p : Equiv.Perm V) (i j : OrbitIndex p) (z : ℤ) : Prop :=
    A i.out ((p^z) j.out)

theorem permFits {V : Type*} [Finite V] {A : V→V→Prop} {p : Equiv.Perm V} (h : Anti A p) :
    (permModel p).Fits (permR A p) A 0 := by
  intro i j x y
  have hh := anti_pow h x i.out ((p^(x+y)) j.out)
  rw [←mul_apply,←zpow_add,show -x+(x+y)=y by ring] at hh
  simpa [permModel,permR] using hh

theorem permFitsTwist {V : Type*} [Finite V] {A B : V→V→Prop} {p : Equiv.Perm V}
    (h : Anti A p) (hB : ∀ u v, B u v ↔ A u (p v)) :
    (permModel p).Fits (permR A p) B 1 := by
  intro i j x y
  rw [hB]
  have hh := permFits h i j x (y+1)
  simp only [permModel] at hh ⊢
  rw [zpow_add,zpow_one] at hh
  have hc : p ((p^y) j.out) = (p^y) (p j.out) := by
    rw [←mul_apply,←mul_apply, (Commute.self_zpow p y).eq]
  rw [hc]
  simpa [add_assoc] using hh

end Mizzi
