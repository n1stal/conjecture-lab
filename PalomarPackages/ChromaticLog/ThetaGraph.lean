module
public import PathCount
public import Mathlib.Combinatorics.SimpleGraph.Basic
@[expose] public section
namespace ChromaticLog

abbrev ThetaVertex (m s : ℕ) := Bool ⊕ (Fin m × Fin s)

def pathVertex {m s : ℕ} (j : Fin m) : Fin (s+2) → ThetaVertex m s :=
  Fin.cases (Sum.inl false) (Fin.lastCases (Sum.inl true) (fun i => Sum.inr (j,i)))

@[simp] theorem pathVertex_zero {m s : ℕ} (j : Fin m) :
    pathVertex (s:=s) j 0 = Sum.inl false := rfl

@[simp] theorem pathVertex_last {m s : ℕ} (j : Fin m) :
    pathVertex j (Fin.last (s+1)) = Sum.inl true := by
  simp [pathVertex,← Fin.succ_last]

@[simp] theorem pathVertex_inner {m s : ℕ} (j : Fin m) (i : Fin s) :
    pathVertex j i.castSucc.succ = Sum.inr (j,i) := by
  simp [pathVertex]

theorem pathVertex_injective {m s : ℕ} (j : Fin m) :
    Function.Injective (pathVertex (s:=s) j) := by
  intro a b h
  induction a using Fin.cases with
  | zero =>
    induction b using Fin.cases with
    | zero => rfl
    | succ b =>
      induction b using Fin.lastCases <;> simp [Fin.succ_last] at h
  | succ a =>
    induction a using Fin.lastCases with
    | last =>
      induction b using Fin.cases with
      | zero => simp [Fin.succ_last] at h
      | succ b =>
        induction b using Fin.lastCases <;> simp [Fin.succ_last] at h ⊢
    | cast a =>
      induction b using Fin.cases with
      | zero => simp at h
      | succ b =>
        induction b using Fin.lastCases <;> simp [Fin.succ_last] at h ⊢
        exact h

def thetaGraph (m s : ℕ) : SimpleGraph (ThetaVertex m s) where
  Adj u v := ∃ j : Fin m, ∃ i : Fin (s+1),
    (u=pathVertex j i.castSucc ∧ v=pathVertex j i.succ) ∨
    (v=pathVertex j i.castSucc ∧ u=pathVertex j i.succ)
  symm := by
    constructor
    rintro u v ⟨j,i,h⟩
    exact ⟨j,i,h.symm⟩
  loopless := by
    constructor
    rintro u ⟨j,i,h⟩
    have hh := h.elim (fun h => h.1.symm.trans h.2) (fun h => h.1.symm.trans h.2)
    have he := pathVertex_injective j hh
    have hv := congrArg Fin.val he
    simp at hv

def ProperColor {V : Type*} (G : SimpleGraph V) (q : ℕ) :=
  {c : V → Fin q // ∀ u v, G.Adj u v → c u ≠ c v}

noncomputable instance properColorFintype {V : Type*} [Fintype V] (G : SimpleGraph V) (q : ℕ) :
    Fintype (ProperColor G q) := by
  classical
  unfold ProperColor
  infer_instance

def assembleColor {m s q : ℕ} {a b : Fin q} (p : Fin m → PathColor (s+1) q a b) :
    ThetaVertex m s → Fin q :=
  Sum.elim (fun v => if v then b else a) (fun v => (p v.1).val v.2.castSucc.succ)

theorem assemble_path {m s q : ℕ} {a b : Fin q} (p : Fin m → PathColor (s+1) q a b)
    (j : Fin m) (i : Fin (s+2)) :
    assembleColor p (pathVertex j i) = (p j).val i := by
  induction i using Fin.cases with
  | zero => simp [assembleColor,(p j).property.1]
  | succ i =>
    induction i using Fin.lastCases with
    | last => simp [Fin.succ_last,assembleColor,(p j).property.2.1]
    | cast i => simp [assembleColor]

def thetaColorEquiv (m s q : ℕ) :
    ProperColor (thetaGraph m s) q ≃ (Σ a : Fin q, Σ b : Fin q, Fin m → PathColor (s+1) q a b) where
  toFun c := ⟨c.val (Sum.inl false),c.val (Sum.inl true),fun j =>
    ⟨c.val ∘ pathVertex j,by simp,by simp,fun i => c.property _ _ ⟨j,i,Or.inl ⟨rfl,rfl⟩⟩⟩⟩
  invFun p := ⟨assembleColor p.2.2,by
    rintro u v ⟨j,i,h⟩
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rw [assemble_path,assemble_path]
      exact (p.2.2 j).property.2.2 i
    · rw [assemble_path,assemble_path]
      exact Ne.symm ((p.2.2 j).property.2.2 i)⟩
  left_inv c := by
    apply Subtype.ext
    funext v
    cases v with
    | inl v => cases v <;> rfl
    | inr v => simp [assembleColor]
  right_inv p := by
    apply Sigma.ext
    · rfl
    · apply heq_of_eq
      apply Sigma.ext
      · rfl
      · apply heq_of_eq
        funext j
        apply Subtype.ext
        funext i
        exact assemble_path p.2.2 j i

end ChromaticLog
