module

public import CyclicSlots
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Algebra.Field.GeomSum
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

namespace ThieryHSOP
open scoped BigOperators

abbrev orbitCount (k : ℕ) := k*(12*k+1)
abbrev edgeCount (k : ℕ) := 6*orbitCount k

theorem orbitCount_pos {k : ℕ} (hk : 0<k) : 0<orbitCount k :=
  Nat.mul_pos hk (by omega)

def baseIndex (s : Slot k) : ℕ := s.1.val + (12*k+1)*s.2.1.val

def phase (r : Fin 2) (c : Fin 3) : Fin 6 :=
  ⟨(3*r.val+2*c.val)%6,Nat.mod_lt _ (by decide)⟩

noncomputable def phaseEquiv : Fin 2 × Fin 3 ≃ Fin 6 :=
  Equiv.ofBijective (fun p => phase p.1 p.2) (by decide)

def regroup (k : ℕ) :
    Slot k ≃ (Fin 2 × Fin 3) × (Fin k × Fin (12*k+1)) where
  toFun s := ((s.2.2.1,s.2.2.2),(s.2.1,(ZMod.finEquiv _).symm s.1))
  invFun p := ((ZMod.finEquiv _) p.2.2,p.2.1,p.1.1,p.1.2)
  left_inv s := by rcases s with ⟨t,b,r,c⟩; simp
  right_inv p := by rcases p with ⟨⟨r,c⟩,b,t⟩; simp

noncomputable def exponentEquiv (k : ℕ) : Slot k ≃ Fin (edgeCount k) :=
  (regroup k).trans ((phaseEquiv.prodCongr finProdFinEquiv).trans finProdFinEquiv)

theorem exponent_val (s : Slot k) :
    (exponentEquiv k s).val = baseIndex s + orbitCount k * (phase s.2.2.1 s.2.2.2).val := by
  rfl

def eta (k : ℕ) (ζ : ℂ) : ℂ := ζ ^ orbitCount k

def slotWeight (ζ : ℂ) (s : Slot k) : ℂ :=
  ζ ^ baseIndex s * (eta k ζ ^ 3)^s.2.2.1.val * (eta k ζ ^ 2)^s.2.2.2.val

theorem eta_six {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (edgeCount k)) :
    eta k ζ ^ 6 = 1 := by
  unfold eta
  rw [← pow_mul, mul_comm (orbitCount k) 6]
  exact hζ.pow_eq_one

theorem eta_primitive {ζ : ℂ} (hk : 0<k) (hζ : IsPrimitiveRoot ζ (edgeCount k)) :
    IsPrimitiveRoot (eta k ζ) 6 := by
  have hN := orbitCount_pos hk
  have hd : orbitCount k ∣ edgeCount k := ⟨6, by simp [mul_comm]⟩
  have h := hζ.pow_of_dvd (Nat.ne_of_gt hN) hd
  change IsPrimitiveRoot (eta k ζ) ((6*orbitCount k)/orbitCount k) at h
  rwa [Nat.mul_div_cancel _ hN] at h

theorem row_sum_zero {ζ : ℂ} (hk : 0<k) (hζ : IsPrimitiveRoot ζ (edgeCount k)) :
    ∑ r : Fin 2, (eta k ζ ^ 3)^r.val = 0 := by
  have hη := eta_primitive hk hζ
  have h := hη.pow_of_dvd (p:=3) (by decide) (by decide)
  change IsPrimitiveRoot (eta k ζ ^ 3) 2 at h
  rw [Finset.sum_fin_eq_sum_range]
  exact h.geom_sum_eq_zero (by decide)

theorem col_sum_zero {ζ : ℂ} (hk : 0<k) (hζ : IsPrimitiveRoot ζ (edgeCount k)) :
    ∑ c : Fin 3, (eta k ζ ^ 2)^c.val = 0 := by
  have hη := eta_primitive hk hζ
  have h := hη.pow_of_dvd (p:=2) (by decide) (by decide)
  change IsPrimitiveRoot (eta k ζ ^ 2) 3 at h
  rw [Finset.sum_fin_eq_sum_range]
  exact h.geom_sum_eq_zero (by decide)

theorem slotWeight_eq_pow {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (edgeCount k)) (s : Slot k) :
    slotWeight ζ s = ζ ^ (exponentEquiv k s).val := by
  rw [slotWeight, exponent_val, pow_add, pow_mul, ← eta]
  rw [← pow_mul, ← pow_mul, mul_assoc, ← pow_add]
  congr 1
  let i := 3*s.2.2.1.val+2*s.2.2.2.val
  change eta k ζ ^ i = eta k ζ ^ (i%6)
  calc
    eta k ζ ^ i = eta k ζ ^ (i%6+6*(i/6)) := by rw [Nat.mod_add_div]
    _ = eta k ζ ^ (i%6) := by rw [pow_add,pow_mul,eta_six hζ,one_pow,mul_one]

theorem all_power_sum_zero {ζ : ℂ} (hk : 0<k) (hζ : IsPrimitiveRoot ζ (edgeCount k))
    (j : ℕ) (hj : 0<j) (hjlt : j<edgeCount k) :
    ∑ s : Slot k, slotWeight ζ s ^ j = 0 := by
  calc
    ∑ s : Slot k, slotWeight ζ s ^ j =
        ∑ i : Fin (edgeCount k), ζ ^ (i.val*j) := by
      apply Fintype.sum_equiv (exponentEquiv k)
      intro s
      rw [slotWeight_eq_pow hζ, pow_mul]
    _ = ∑ i ∈ Finset.range (edgeCount k), (ζ^j)^i := by
      rw [Finset.sum_fin_eq_sum_range]
      apply Finset.sum_congr rfl
      intro i hi
      rw [dite_eq_left (Finset.mem_range.mp hi)]
      rw [← pow_mul,mul_comm]
    _ = 0 := by
      have hn : 0<edgeCount k := Nat.mul_pos (by decide) (orbitCount_pos hk)
      have hne : ζ^j≠1 := hζ.pow_ne_one_of_pos_of_lt (Nat.ne_of_gt hj) hjlt
      rw [geom_sum_eq hne]
      rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow, sub_self, zero_div]

theorem slotWeight_ne_zero {ζ : ℂ} (hk : 0<k) (hζ : IsPrimitiveRoot ζ (edgeCount k))
    (s : Slot k) : slotWeight ζ s ≠ 0 := by
  rw [slotWeight_eq_pow hζ]
  exact pow_ne_zero _ (hζ.ne_zero (Nat.ne_of_gt (Nat.mul_pos (by decide) (orbitCount_pos hk))))

end ThieryHSOP
