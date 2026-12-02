module
public import FMPSplice
public import Mathlib.Data.Fintype.Perm
public import Mathlib.GroupTheory.Perm.Sign
@[expose] public section
namespace FMPShifted
noncomputable section
open Finset
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {n:ℕ}

abbrev PathFamily (src snk:Fin n→Point) (σ:Equiv.Perm (Fin n)) :=
  ∀i:Fin n,NEPath (src i) (snk (σ i))

abbrev WrappedFamily (src snk:Fin n→Point) :=
  Σ σ:Equiv.Perm (Fin n),PathFamily src snk σ

instance (src snk:Fin n→Point):Finite (WrappedFamily src snk):=inferInstance

def Collision {src snk:Fin n→Point} (p:WrappedFamily src snk) (t:ℕ) (i j:Fin n):Prop :=
  i<j ∧ within (src i) (snk (p.1 i)) t ∧ within (src j) (snk (p.1 j)) t ∧
    pathX (src i) (p.2 i).val t=pathX (src j) (p.2 j).val t

def HasCollision {src snk:Fin n→Point} (p:WrappedFamily src snk):Prop :=
  ∃ t i j,Collision p t i j

def DisjointPaths (src snk:Fin n→Point) (F:PathFamily src snk (Equiv.refl _)):Prop :=
  ¬HasCollision (⟨Equiv.refl _,F⟩:WrappedFamily src snk)

theorem family_ext {src snk:Fin n→Point} {p q:WrappedFamily src snk}
    (hp:p.1=q.1) (h:∀i,(p.2 i).val=(q.2 i).val):p=q := by
  rcases p with ⟨σ,P⟩
  rcases q with ⟨τ,Q⟩
  change σ=τ at hp
  subst τ
  have he:P=Q:=by
    funext i
    apply Subtype.ext
    exact h i
  rw [he]

def swappedSteps {src snk:Fin n→Point} (p:WrappedFamily src snk) (t:ℕ)
    (i j k:Fin n):Finset ℕ :=
  if k=i then splice (p.2 i).val (p.2 j).val t
  else if k=j then splice (p.2 j).val (p.2 i).val t else (p.2 k).val

def familySwap {src snk:Fin n→Point} (p:WrappedFamily src snk) (t:ℕ) (i j:Fin n)
    (h:Collision p t i j):WrappedFamily src snk := by
  classical
  have hij:i≠j:=ne_of_lt h.1
  refine ⟨p.1 * Equiv.swap i j,fun k=>⟨swappedSteps p t i j k,?_⟩⟩
  by_cases hk:k=i
  · subst k
    simpa only [Equiv.Perm.mul_apply,Equiv.swap_apply_left,splicePath_val,swappedSteps,ite_true] using
      (splicePath (p.2 i) (p.2 j) t h.2.1 h.2.2.1 h.2.2.2).property
  · by_cases hk':k=j
    · subst k
      simpa only [Equiv.Perm.mul_apply,Equiv.swap_apply_right,splicePath_val,swappedSteps,ite_eq_right hij.symm,ite_true] using
        (splicePath (p.2 j) (p.2 i) t h.2.2.1 h.2.1 h.2.2.2.symm).property
    · simpa only [Equiv.Perm.mul_apply,Equiv.swap_apply_of_ne_of_ne hk hk',swappedSteps,ite_eq_right hk,ite_eq_right hk'] using (p.2 k).property

theorem familySwap_perm {src snk:Fin n→Point} (p:WrappedFamily src snk) (t:ℕ)
    (i j:Fin n) (h:Collision p t i j):
    (familySwap p t i j h).1=p.1*Equiv.swap i j:=rfl

theorem familySwap_val {src snk:Fin n→Point} (p:WrappedFamily src snk) (t:ℕ)
    (i j:Fin n) (h:Collision p t i j) (k:Fin n):
    ((familySwap p t i j h).2 k).val=
      if k=i then splice (p.2 i).val (p.2 j).val t
      else if k=j then splice (p.2 j).val (p.2 i).val t
      else (p.2 k).val := rfl

theorem familySwap_prefixX {src snk:Fin n→Point} (p:WrappedFamily src snk) (t:ℕ)
    (i j:Fin n) (h:Collision p t i j) (k:Fin n) (u:ℕ) (hu:u≤t):
    pathX (src k) ((familySwap p t i j h).2 k).val u=pathX (src k) (p.2 k).val u := by
  rw [familySwap_val]
  split
  · rename_i hk
    subst k
    simp only [pathX,splice_prefix _ _ _ _ hu]
  · split
    · rename_i hk
      subst k
      simp only [pathX,splice_prefix _ _ _ _ hu]
    · rfl

theorem familySwap_prefixWithin {src snk:Fin n→Point} (p:WrappedFamily src snk) (t:ℕ)
    (i j:Fin n) (h:Collision p t i j) (k:Fin n) (u:ℕ) (hu:u≤t):
    within (src k) (snk ((familySwap p t i j h).1 k)) u ↔
      within (src k) (snk (p.1 k)) u := by
  have hi:=h.2.1.2
  have hj:=h.2.2.1.2
  rw [familySwap_perm,Equiv.Perm.mul_apply]
  by_cases hk:k=i
  · subst k
    rw [Equiv.swap_apply_left]
    unfold within at *
    omega
  · by_cases hk':k=j
    · subst k
      rw [Equiv.swap_apply_right]
      unfold within at *
      omega
    · rw [Equiv.swap_apply_of_ne_of_ne hk hk']

theorem familySwap_collision_iff {src snk:Fin n→Point} (p:WrappedFamily src snk) (t:ℕ)
    (i j:Fin n) (h:Collision p t i j) (k l:Fin n) (u:ℕ) (hu:u≤t):
    Collision (familySwap p t i j h) u k l ↔ Collision p u k l := by
  unfold Collision
  rw [familySwap_prefixWithin _ _ _ _ _ k _ hu,familySwap_prefixWithin _ _ _ _ _ l _ hu,
    familySwap_prefixX _ _ _ _ _ k _ hu,familySwap_prefixX _ _ _ _ _ l _ hu]

theorem familySwap_collision {src snk:Fin n→Point} (p:WrappedFamily src snk) (t:ℕ)
    (i j:Fin n) (h:Collision p t i j):Collision (familySwap p t i j h) t i j :=
  (familySwap_collision_iff p t i j h i j t le_rfl).mpr h

theorem familySwap_twice {src snk:Fin n→Point} (p:WrappedFamily src snk) (t:ℕ)
    (i j:Fin n) (h:Collision p t i j):
    familySwap (familySwap p t i j h) t i j (familySwap_collision p t i j h)=p := by
  apply family_ext
  · simp [familySwap_perm,mul_assoc]
  · intro k
    by_cases hk:k=i
    · subst k
      have hij:i≠j:=ne_of_lt h.1
      simp [familySwap_val,hij.symm,splice_twice]
    · by_cases hk':k=j
      · subst k
        simp [familySwap_val,hk,splice_twice]
      · simp [familySwap_val,hk,hk']

end
end FMPShifted
