module
public import ThetaGraph
public import Mathlib.Algebra.Polynomial.Derivative
@[expose] public section
namespace ChromaticLog
open Polynomial
open scoped BigOperators

noncomputable def pathPoly : ℕ → Polynomial ℝ × Polynomial ℝ
  | 0 => (1,0)
  | s+1 => ((X-1)*(pathPoly s).2,(pathPoly s).1+(X-2)*(pathPoly s).2)

noncomputable def thetaPoly (m s : ℕ) : Polynomial ℝ :=
  X * (pathPoly (s+1)).1^m + X*(X-1)*(pathPoly (s+1)).2^m

theorem pathPoly_eval (s : ℕ) (x : ℝ) :
    ((pathPoly s).1.eval x,(pathPoly s).2.eval x)=pathVals x s := by
  induction s with
  | zero => simp [pathPoly,pathVals]
  | succ s ih =>
    have h1 := congrArg Prod.fst ih
    have h2 := congrArg Prod.snd ih
    change (pathPoly s).1.eval x = (pathVals x s).1 at h1
    change (pathPoly s).2.eval x = (pathVals x s).2 at h2
    simp [pathPoly,pathVals,h1,h2]

theorem thetaPoly_eval (m s : ℕ) (x : ℝ) :
    (thetaPoly m s).eval x = x*(pathVals x (s+1)).1^m + x*(x-1)*(pathVals x (s+1)).2^m := by
  have h1 := congrArg Prod.fst (pathPoly_eval (s+1) x)
  have h2 := congrArg Prod.snd (pathPoly_eval (s+1) x)
  change (pathPoly (s+1)).1.eval x = (pathVals x (s+1)).1 at h1
  change (pathPoly (s+1)).2.eval x = (pathVals x (s+1)).2 at h2
  simp [thetaPoly,h1,h2]

theorem theta_count_ge_two (m s q : ℕ) (hq : 2≤q) :
    (thetaPoly m s).eval (q:ℝ) = (Nat.card (ProperColor (thetaGraph m s) q):ℝ) := by
  classical
  rw [thetaPoly_eval,Nat.card_congr (thetaColorEquiv m s q),Nat.card_sigma,Nat.cast_sum]
  simp_rw [Nat.card_sigma,Nat.cast_sum,Nat.card_fun,Nat.cast_pow,path_count _ _ _ _ hq]
  have hsum : ∀ a : Fin q, (∑ b : Fin q, (if a=b then (pathVals (q:ℝ) (s+1)).1 else
      (pathVals (q:ℝ) (s+1)).2)^m) =
      (pathVals (q:ℝ) (s+1)).1^m + ((q:ℝ)-1)*(pathVals (q:ℝ) (s+1)).2^m := by
    intro a
    calc
      _ = ∑ b : Fin q, ((pathVals (q:ℝ) (s+1)).2^m +
          if b=a then (pathVals (q:ℝ) (s+1)).1^m-(pathVals (q:ℝ) (s+1)).2^m else 0) := by
        apply Finset.sum_congr rfl
        intro b _
        by_cases hab : a=b
        · subst b
          simp
        · simp [hab,Ne.symm hab]
      _ = _ := by
        rw [Finset.sum_add_distrib]
        simp
        ring
  simp only [Nat.card_fin]
  simp_rw [hsum]
  simp
  ring

theorem theta_color_empty_zero (m s : ℕ) : IsEmpty (ProperColor (thetaGraph m s) 0) :=
  ⟨fun c => Fin.elim0 (c.val (Sum.inl false))⟩

theorem theta_color_empty_one (m s : ℕ) (hm : 0<m) :
    IsEmpty (ProperColor (thetaGraph m s) 1) := by
  refine ⟨fun c => ?_⟩
  let j : Fin m := ⟨0,hm⟩
  let i : Fin (s+1) := 0
  exact c.property (pathVertex j i.castSucc) (pathVertex j i.succ) ⟨j,i,Or.inl ⟨rfl,rfl⟩⟩ (Subsingleton.elim _ _)

def IsChromatic {V : Type*} [_hV : Fintype V] (G : SimpleGraph V) (P : Polynomial ℝ) : Prop :=
  ∀ q : ℕ, P.eval (q:ℝ) = (Nat.card (ProperColor G q):ℝ)

theorem theta_chromatic (m s : ℕ) (hm : 0<m) :
    IsChromatic (thetaGraph m s) (thetaPoly m s) := by
  intro q
  rcases q with _|q
  · have := theta_color_empty_zero m s
    simp [thetaPoly_eval]
  rcases q with _|q
  · have := theta_color_empty_one m s hm
    have h : (pathVals 1 (s+1)).1=0 := by simp [pathVals]
    simp [thetaPoly_eval,h,zero_pow hm.ne']
  · exact theta_count_ge_two m s (q+2) (by omega)

end ChromaticLog
