module
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
@[expose] public section
namespace ChromaticLog

def PathColor (s q : ℕ) (a b : Fin q) :=
  {f : Fin (s+1) → Fin q // f 0 = a ∧ f (Fin.last s) = b ∧
    ∀ i : Fin s, f i.castSucc ≠ f i.succ}

noncomputable def pathVals (x : ℝ) : ℕ → ℝ × ℝ
  | 0 => (1,0)
  | s+1 => ((x-1)*(pathVals x s).2, (pathVals x s).1+(x-2)*(pathVals x s).2)

def pathZero (q : ℕ) (a b : Fin q) : PathColor 0 q a b ≃ {_u : Unit // a=b} where
  toFun f := ⟨(), f.property.1.symm.trans f.property.2.1⟩
  invFun u := ⟨fun _ => a, rfl, u.property, fun i => Fin.elim0 i⟩
  left_inv f := Subtype.ext (funext fun i => by rw [show i=0 by apply Fin.ext; omega]; exact f.property.1.symm)
  right_inv _u := Subtype.ext (by simp)

def pathSnoc (s q : ℕ) (a b : Fin q) :
    PathColor (s+1) q a b ≃ (Σ c : {c : Fin q // c ≠ b}, PathColor s q a c.val) where
  toFun f := by
    refine ⟨⟨f.val (Fin.castSucc (Fin.last s)), ?_⟩, ⟨Fin.init f.val, ?_, rfl, ?_⟩⟩
    · have h := f.property.2.2 (Fin.last s)
      rw [Fin.succ_last, f.property.2.1] at h
      exact h
    · exact f.property.1
    · intro i
      exact f.property.2.2 i.castSucc
  invFun z := by
    refine ⟨Fin.snoc (α := fun _ => Fin q) z.2.val b, ?_, Fin.snoc_last _ _, ?_⟩
    · change Fin.snoc (α := fun _ => Fin q) z.2.val b (Fin.castSucc (0:Fin (s+1))) = a
      rw [Fin.snoc_castSucc]
      exact z.2.property.1
    · intro i
      induction i using Fin.lastCases with
      | last =>
        rw [Fin.succ_last, Fin.snoc_castSucc, Fin.snoc_last, z.2.property.2.1]
        exact z.1.property
      | cast i =>
        rw [Fin.snoc_castSucc, ← Fin.castSucc_succ, Fin.snoc_castSucc]
        exact z.2.property.2.2 i
  left_inv f := Subtype.ext (by change Fin.snoc (α := fun _ => Fin q) (Fin.init f.val) b = f.val; exact (congrArg (Fin.snoc (Fin.init f.val)) f.property.2.1.symm).trans (Fin.snoc_init_self f.val))
  right_inv z := by
    rcases z with ⟨⟨c,hc⟩,f⟩
    apply Sigma.ext
    · apply Subtype.ext
      change Fin.snoc (α := fun _ => Fin q) f.val b (Fin.castSucc (Fin.last s)) = c
      rw [Fin.snoc_castSucc]
      exact f.property.2.1
    · apply (Subtype.heq_iff_coe_eq ?_).2
      · change Fin.init (Fin.snoc (α := fun _ => Fin q) f.val b) = f.val
        exact Fin.init_snoc _ _
      · intro x
        change (x 0 = a ∧ x (Fin.last s) = Fin.snoc (α := fun _ => Fin q) f.val b (Fin.castSucc (Fin.last s)) ∧ _) ↔ (x 0 = a ∧ x (Fin.last s) = c ∧ _)
        rw [Fin.snoc_castSucc, f.property.2.1]


noncomputable instance pathColorFintype (s q : ℕ) (a b : Fin q) :
    Fintype (PathColor s q a b) := by
  classical
  unfold PathColor
  infer_instance

theorem card_other (q : ℕ) (b : Fin q) :
    Nat.card {c : Fin q // c ≠ b} = q-1 := by
  classical
  rw [Nat.card_eq_fintype_card]
  simp

theorem path_count (s q : ℕ) (a b : Fin q) (hq : 2≤q) :
    (Nat.card (PathColor s q a b) : ℝ) =
      if a=b then (pathVals q s).1 else (pathVals q s).2 := by
  classical
  induction s generalizing a b with
  | zero =>
    rw [Nat.card_congr (pathZero q a b)]
    by_cases h : a=b
    · subst b
      simp [pathVals, Nat.card_eq_fintype_card]
    · simp [pathVals,h,Nat.card_eq_fintype_card]
  | succ s ih =>
    rw [Nat.card_congr (pathSnoc s q a b), Nat.card_sigma]
    rw [Nat.cast_sum]
    simp_rw [ih]
    have hcast : ((q-1:ℕ):ℝ)=(q:ℝ)-1 := by rw [Nat.cast_sub (by omega : 1≤q)]; norm_num
    by_cases h : a=b
    · subst a
      have hneq : ∀ c : {c : Fin q // c≠b}, b≠c.val := fun c => Ne.symm c.property
      simp [hneq, pathVals, hcast]
    · rw [ite_eq_right h, pathVals]
      let a' : {c : Fin q // c≠b} := ⟨a,h⟩
      have heq : ∀ c : {c : Fin q // c≠b}, a=c.val ↔ c=a' := by
        intro c
        constructor
        · intro h'
          exact Subtype.ext h'.symm
        · rintro rfl
          rfl
      simp_rw [heq]
      calc
        _ = ∑ c : {c : Fin q // c ≠ b}, ((pathVals q s).2 + if c=a' then (pathVals q s).1-(pathVals q s).2 else 0) := by
          apply Finset.sum_congr rfl
          intro c _
          split_ifs <;> ring
        _ = (pathVals q s).1 + ((q:ℝ)-2)*(pathVals q s).2 := by
          rw [Finset.sum_add_distrib]
          simp [hcast]
          ring

end ChromaticLog
