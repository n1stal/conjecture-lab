module
public import ClarkeNormal
public import ClarkeFixedNormal
public import Mathlib.Data.Fintype.BigOperators
@[expose] public section
namespace ClarkeDilates
open scoped BigOperators
noncomputable section

def fullCount (k:ℕ):ℕ := Nat.card {z:latticeCone // z.val 6=(k:ℤ)}
def fixedCount (k:ℕ):ℕ := Nat.card {z:fixedLatticeCone // z.val 3=(k:ℤ)}
def actualFixedCount (k:ℕ):ℕ :=
  Nat.card {z:latticeCone // z.val 6=(k:ℤ) ∧ z.val 0=z.val 3 ∧ z.val 1=z.val 4 ∧ z.val 2=z.val 5}

def shiftCount (d k s:ℕ):ℕ :=
  if s≤k then (d+(k-s)-1).choose (k-s) else 0

theorem finite_weighted_shift (d k s m:ℕ)(hm:0<m) :
    Finite {a:Fin d→ℕ // m*(∑i,a i)+s=k} := by
  let f (a:{a:Fin d→ℕ // m*(∑i,a i)+s=k}):Fin d→Fin (k+1) :=
    fun i=>⟨a.val i,by
      have hi : a.val i≤∑j,a.val j := Finset.single_le_sum (fun _ _=>Nat.zero_le _) (Finset.mem_univ i)
      have hsum : (∑j,a.val j)≤m*(∑j,a.val j) := by
        simpa using Nat.mul_le_mul_right (∑j,a.val j) (show 1≤m by omega)
      have ha:=a.property
      omega⟩
  apply Finite.of_injective f
  intro a b h
  apply Subtype.ext
  funext i
  exact congrArg Fin.val (congrFun h i)

theorem card_weighted_shift (d k s m:ℕ)(hm:0<m) :
    Nat.card {a:Fin d→ℕ // m*(∑i,a i)+s=k} =
      if s≤k ∧ (k-s)%m=0 then (d+((k-s)/m)-1).choose ((k-s)/m) else 0 := by
  split_ifs with h
  · let e:{a:Fin d→ℕ // m*(∑i,a i)+s=k} ≃ Comp d ((k-s)/m) :=
      Equiv.subtypeEquivRight fun a=>by
        have hdiv := Nat.mod_add_div (k-s) m
        rw [h.2,zero_add] at hdiv
        constructor
        · intro ha
          apply Nat.eq_of_mul_eq_mul_left hm
          omega
        · intro ha
          rw [ha,hdiv]
          omega
    rw [Nat.card_congr e,card_comp]
  · apply Nat.card_eq_zero.mpr
    left
    constructor
    intro a
    apply h
    have ha:=a.property
    refine ⟨by omega,?_⟩
    have hx:k-s=m*(∑i,a.val i) := by omega
    rw [hx,Nat.mul_mod_right]

theorem fullCount_formula (k:ℕ):
    fullCount k=shiftCount 7 k 0+shiftCount 7 k 1+shiftCount 7 k 3+shiftCount 7 k 4 := by
  let e : {p:FullParam // (∑i,p.2.2 i)+fullHeight p.1 p.2.1=k} ≃
      {z:latticeCone // z.val 6=(k:ℤ)} :=
    fullEquiv.subtypeEquiv (fun p=>by
      change (∑i,p.2.2 i)+fullHeight p.1 p.2.1=k ↔ fullPoint p 6=(k:ℤ)
      rw [fullPoint_height]
      exact_mod_cast (Iff.rfl : (∑i,p.2.2 i)+fullHeight p.1 p.2.1=k ↔ _))
  let e' : {p:FullParam // (∑i,p.2.2 i)+fullHeight p.1 p.2.1=k} ≃
      Σ r:Bool×Bool,{a:Fin 7→ℕ // (∑i,a i)+fullHeight r.1 r.2=k} :=
    { toFun := fun p=>⟨(p.val.1,p.val.2.1),⟨p.val.2.2,p.property⟩⟩
      invFun := fun p=>⟨(p.1.1,p.1.2,p.2.val),p.2.property⟩
      left_inv := fun _=>rfl
      right_inv := fun _=>rfl }
  have (r:Bool×Bool) : Finite {a:Fin 7→ℕ // (∑i,a i)+fullHeight r.1 r.2=k} := by
    simpa only [one_mul] using finite_weighted_shift 7 k (fullHeight r.1 r.2) 1 (by decide)
  unfold fullCount
  rw [←Nat.card_congr e,Nat.card_congr e',Nat.card_sigma,Fintype.sum_prod_type]
  simp_rw [card_comp_shift]
  simp [shiftCount,fullHeight]
  ac_rfl

def fixedShift (k s:ℕ):ℕ :=
  if s≤k ∧ (k-s)%2=0 then (4+((k-s)/2)-1).choose ((k-s)/2) else 0

theorem fixedCount_formula (k:ℕ):
    fixedCount k=fixedShift k 0+fixedShift k 2+fixedShift k 3+fixedShift k 5 := by
  let e : {p:FixedParam // 2*(∑i,p.2 i)+fixedHeight p.1=k} ≃
      {z:fixedLatticeCone // z.val 3=(k:ℤ)} :=
    fixedEquiv.subtypeEquiv (fun p=>by
      change 2*(∑i,p.2 i)+fixedHeight p.1=k ↔ fixedPoint p 3=(k:ℤ)
      rw [fixedPoint_height]
      exact_mod_cast (Iff.rfl : 2*(∑i,p.2 i)+fixedHeight p.1=k ↔ _))
  let e' : {p:FixedParam // 2*(∑i,p.2 i)+fixedHeight p.1=k} ≃
      Σ r:Fin 4,{a:Fin 4→ℕ // 2*(∑i,a i)+fixedHeight r=k} :=
    {toFun:=fun p=>⟨p.val.1,⟨p.val.2,p.property⟩⟩
     invFun:=fun p=>⟨(p.1,p.2.val),p.2.property⟩
     left_inv:=fun _=>rfl
     right_inv:=fun _=>rfl}
  have (r:Fin 4) : Finite {a:Fin 4→ℕ // 2*(∑i,a i)+fixedHeight r=k} :=
    finite_weighted_shift 4 k (fixedHeight r) 2 (by decide)
  unfold fixedCount
  rw [←Nat.card_congr e,Nat.card_congr e',Nat.card_sigma]
  simp_rw [card_weighted_shift 4 _ _ 2 (by decide)]
  simp [fixedShift,Fin.sum_univ_succ,fixedHeight]
  ac_rfl

end
end ClarkeDilates
