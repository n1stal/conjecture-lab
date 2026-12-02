module
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.List.GetD
public import Mathlib.Tactic.NormNum
@[expose] public section
namespace Oscillation
open scoped BigOperators

abbrev Perm := List ℕ

/-- Normalized deletion: remove the chosen entry and decrement every larger rank. -/
def delete (p : Perm) (i : ℕ) : Perm :=
  (p.eraseIdx i).map (fun x => if p[i]! < x then x-1 else x)

def children (p : Perm) : List Perm :=
  (List.range p.length).map (delete p)

theorem child_length {p q : Perm} (h : q∈children p) : q.length+1=p.length := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
  have hi' := List.mem_range.mp hi
  simp [delete, List.length_eraseIdx, hi']
  omega

/-- Permutation-pattern order is the closure of normalized single-entry deletion. -/
inductive Occurs (q : Perm) : Perm → Prop
  | refl : Occurs q q
  | step {p r : Perm} : r∈children p → Occurs q r → Occurs q p

theorem occurs_len {p q : Perm} (h : Occurs q p) :
    q.length≤p.length ∧ (q.length=p.length → q=p) := by
  induction h with
  | refl => exact ⟨le_rfl,fun _=>rfl⟩
  | step h _ ih =>
    have hc:=child_length h
    exact ⟨by omega,fun he=>by omega⟩

def downAux : ℕ → Perm → Finset Perm :=
  Nat.rec (motive:=fun _n:ℕ=>Perm→Finset Perm) (fun p=>{p}) (fun _n rec p=>insert p ((children p).toFinset.biUnion rec))

theorem mem_downAux {n : ℕ} {p q : Perm} (hn : p.length≤n) :
    q∈downAux n p ↔ Occurs q p := by
  induction n generalizing p with
  | zero =>
    have hp:p=[] := List.length_eq_zero_iff.mp (by omega)
    subst p
    change q∈({[]} : Finset Perm) ↔ Occurs q []
    simp only [Finset.mem_singleton]
    constructor
    · rintro rfl; exact .refl
    · intro h
      exact (occurs_len h).2 (by have hL: q.length≤([]:Perm).length := (occurs_len h).1; simp at hL ⊢; omega)
  | succ n ih =>
    change q∈insert p ((children p).toFinset.biUnion (downAux n)) ↔ Occurs q p
    simp only [Finset.mem_insert,Finset.mem_biUnion,List.mem_toFinset]
    constructor
    · rintro (rfl|⟨r,hr,hq⟩)
      · exact .refl
      · exact .step hr ((ih (p:=r) (by have:=child_length hr; omega)).mp hq)
    · intro h
      cases h with
      | refl => exact Or.inl rfl
      | step hr hq => exact Or.inr ⟨_,hr,(ih (by have:=child_length hr; omega)).mpr hq⟩

def downset (p : Perm) : Finset Perm := downAux p.length p

theorem mem_downset {p q : Perm} : q∈downset p ↔ Occurs q p := mem_downAux le_rfl

theorem mem_downset_erase_length {p q : Perm} (hq:q∈(downset p).erase p) :
    q.length<p.length := by
  have h := occurs_len (mem_downset.mp (Finset.mem_erase.mp hq).2)
  by_contra hn
  have he : q.length=p.length := by omega
  exact (Finset.mem_erase.mp hq).1 (h.2 he)

def base (p : Perm) : ℤ := if p.length=1 then 1 else 0

/-- Primitive recursion on a fuel bound for the normalized pattern length. -/
noncomputable def muAux : ℕ → Perm → ℤ :=
  Nat.rec (motive:=fun _n:ℕ=>Perm→ℤ) base (fun _n rec p => base p - ∑ q∈(downset p).erase p, rec q)

/-- Principal Möbius function at the singleton, with value zero on the empty permutation. -/
noncomputable def mu (p : Perm) : ℤ := muAux p.length p

theorem muAux_step (n:ℕ) (p:Perm) (hn:p.length≤n) :
    muAux (n+1) p=muAux n p := by
  induction n generalizing p with
  | zero =>
    have hp:p=[]:=List.length_eq_zero_iff.mp (by omega)
    subst p
    simp [muAux,downset,downAux,base]
  | succ n ih =>
    change base p-(∑ q∈(downset p).erase p,muAux (n+1) q)=
      base p-(∑ q∈(downset p).erase p,muAux n q)
    congr 1
    apply Finset.sum_congr rfl
    intro q hq
    have hlt:=mem_downset_erase_length hq
    exact ih q (by omega)

theorem muAux_stable (n:ℕ) (p:Perm) (hn:p.length≤n) :
    muAux n p=mu p := by
  induction n with
  | zero =>
    have hp:p.length=0:=by omega
    simp [mu,hp]
  | succ n ih =>
    by_cases he:p.length=n+1
    · rw [mu,he]
    · have hle:p.length≤n:=by omega
      exact (muAux_step n p hle).trans (ih hle)

theorem mu_sum (p : Perm) : ∑ q∈downset p,mu q = base p := by
  have hp : p∈downset p := mem_downset.mpr .refl
  rw [← Finset.sum_erase_add _ _ hp]
  cases h:p.length with
  | zero =>
    have he:p=[]:=List.length_eq_zero_iff.mp h
    subst p
    simp [downset,downAux,base,mu,muAux]
  | succ n =>
    have he : mu p=base p-∑ q∈(downset p).erase p,mu q := by
      unfold mu
      rw [h]
      change base p-∑ q∈(downset p).erase p,muAux n q = _
      congr 1
      apply Finset.sum_congr rfl
      intro q hq
      have hlt:=mem_downset_erase_length hq
      exact muAux_stable n q (by omega)
    rw [he]
    omega

#print axioms mu_sum
end Oscillation
