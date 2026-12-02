module
public import SortNetwork
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Find
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Logic.Equiv.Sum
@[expose] public section
namespace MassProduction

def bitCut {n : ℕ} (x : Fin n → Bool) (a : ℕ) : Prop :=
  ∀ i, x i = if i.val<a then false else true

def zeroCount {n : ℕ} (x : Fin n → Bool) : ℕ :=
  (Finset.univ.filter (fun i => x i=false)).card

theorem bitCut_mono {n : ℕ} {x : Fin n→Bool} {a : ℕ} (h:bitCut x a) : Monotone x := by
  intro i j hij
  rw [h i,h j]
  split <;> split <;> simp_all
  exact False.elim (by omega)

theorem mono_bitCut {n : ℕ} {x : Fin n→Bool} (h:Monotone x) :
    ∃ a≤n,bitCut x a := by
  let P : ℕ→Prop := fun k => ∀ i, i.val=k→x i=true
  classical
  have he : ∃ k,P k := ⟨n,fun i hi => False.elim (by omega)⟩
  let a := Nat.find he
  have han : a≤n := Nat.find_min' he (show P n from fun i hi=>False.elim (by omega))
  refine ⟨a,han,?_⟩
  intro i
  by_cases hi : i.val<a
  · rw [ite_eq_left hi]
    by_contra hn
    have ht : x i=true := by cases hx:x i <;> simp_all
    have hp : P i.val := by intro j hj; rw [show j=i from Fin.ext hj,ht]
    exact Nat.find_min he hi hp
  · rw [ite_eq_right hi]
    let j : Fin n := ⟨a,by omega⟩
    have hP : P a := Nat.find_spec he
    have ht : x j=true := hP j rfl
    have hj : j≤i := by change a≤i.val; omega
    have hh := h hj
    rw [ht] at hh
    cases hx:x i <;> simp_all
    exact (by decide : ¬ (true ≤ false)) hh

def bitCutFinEquiv {n : ℕ} (x:Fin n→Bool) {a:ℕ} (ha:a≤n) (h:bitCut x a) :
    {i:Fin n // x i=false} ≃ Fin a where
  toFun i := ⟨i.val.val,by
    have hi := i.property
    rw [h i.val] at hi
    by_contra hn
    simp [hn] at hi⟩
  invFun i := ⟨⟨i.val,by omega⟩,by rw [h]; simp [i.isLt]⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem bitCut_count {n : ℕ} {x : Fin n→Bool} {a:ℕ} (ha:a≤n) (h:bitCut x a) :
    zeroCount x=a := by
  unfold zeroCount
  rw [← Fintype.card_subtype]
  simpa using Fintype.card_congr (bitCutFinEquiv x ha h)

theorem runNet_zeroCount {n : ℕ} (N:Network n) (x:Fin n→Bool) :
    zeroCount (runNet N x)=zeroCount x := by
  obtain ⟨σ,hσ⟩:=runNet_perm N x
  rw [hσ,zeroCount,zeroCount,← Fintype.card_subtype,← Fintype.card_subtype]
  exact Fintype.card_congr (Equiv.subtypeEquiv σ (fun _=>Iff.rfl))

theorem bitCut_run_of_mono {n : ℕ} (N : Network n) (x : Fin n→Bool)
    (h : Monotone (runNet N x)) : bitCut (runNet N x) (zeroCount x) := by
  obtain ⟨a,ha,hc⟩ := mono_bitCut h
  have he:=bitCut_count ha hc
  rw [runNet_zeroCount] at he
  rw [he]
  exact hc

def halfCut {n:ℕ} (x:Fin (2*n)→Bool) (a b:ℕ) : Prop :=
  bitCut (x ∘ leftIndex n) a ∧ bitCut (x ∘ rightIndex n) b

theorem mono_halfCut {n:ℕ} (x:Fin (2*n)→Bool)
    (hl:Monotone (x ∘ leftIndex n)) (hr:Monotone (x ∘ rightIndex n)) :
    ∃ a≤n, ∃ b≤n,halfCut x a b := by
  obtain ⟨a,ha,ha'⟩:=mono_bitCut hl
  obtain ⟨b,hb,hb'⟩:=mono_bitCut hr
  exact ⟨a,ha,b,hb,ha',hb'⟩

def halfEquiv (n:ℕ) : Fin n ⊕ Fin n ≃ Fin (2*n) :=
  finSumFinEquiv.trans (finCongr (by omega))

theorem halfEquiv_left (n:ℕ) (i:Fin n) :
    halfEquiv n (Sum.inl i) = leftIndex n i := by
  apply Fin.ext
  rfl

theorem halfEquiv_right (n:ℕ) (i:Fin n) :
    halfEquiv n (Sum.inr i) = rightIndex n i := by
  apply Fin.ext
  rfl

theorem halfCut_count {n:ℕ} {x:Fin (2*n)→Bool} {a b:ℕ} (ha:a≤n) (hb:b≤n)
    (h:halfCut x a b) : zeroCount x = a+b := by
  have hc : zeroCount x=zeroCount (x ∘ leftIndex n)+zeroCount (x ∘ rightIndex n) := by
    unfold zeroCount
    rw [← Fintype.card_subtype,← Fintype.card_subtype,← Fintype.card_subtype]
    let e : {i:Fin n//(x ∘ leftIndex n) i=false} ⊕ {i:Fin n//(x ∘ rightIndex n) i=false}
        ≃ {i:Fin (2*n)//x i=false} :=
      (Equiv.subtypeSum (p:=fun i:Fin n ⊕ Fin n=>x (Sum.elim (leftIndex n) (rightIndex n) i)=false)).symm.trans (Equiv.subtypeEquiv (p:=fun i:Fin n ⊕ Fin n=>x (Sum.elim (leftIndex n) (rightIndex n) i)=false) (q:=fun i:Fin (2*n)=>x i=false) (halfEquiv n) (by
        intro i
        cases i with
        | inl i => simp [halfEquiv_left]
        | inr i => simp [halfEquiv_right]))
    have he:=Fintype.card_congr e
    simpa using he.symm
  rw [hc,bitCut_count ha h.1,bitCut_count hb h.2]
end MassProduction
