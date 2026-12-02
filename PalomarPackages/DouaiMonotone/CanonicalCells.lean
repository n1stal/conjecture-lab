module

public import ActualEhrhartJet
public import Mathlib.Order.PiLex
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Order.WellQuasiOrder

@[expose] public section
namespace DouaiCanonical
open Finset
abbrev Exp (m:ℕ) := Fin m→ℕ

/-- A finite graded presentation by residual objects and degree-one generators.
Translation equality is the only algebraic property used in this module. -/
structure Presentation (A:Type*) (m r:ℕ) where
  eval : Fin r→Exp m→A
  grade : A→ℕ
  residualGrade : Fin r→ℕ
  grade_eval : ∀ b e,grade (eval b e)=residualGrade b+∑ i,e i
  translation : ∀ b c e f, eval b e=eval c f → ∀ g,eval b (e+g)=eval c (f+g)

variable {A:Type*} {m r:ℕ}

noncomputable def key (b:Fin r) (e:Exp m) : Lex (Fin r×Lex (Exp m)) :=
  toLex (b,toLex e)

theorem key_lt_iff (b c:Fin r) (e f:Exp m) :
    key b e < key c f ↔ b<c ∨ b=c ∧ Pi.Lex (· < ·) (· < ·) e f := by
  unfold key
  rw [Prod.Lex.toLex_lt_toLex]
  rfl

theorem key_injective {b c:Fin r} {e f:Exp m} (h:key b e=key c f) : b=c ∧ e=f := by
  unfold key at h
  have hh:=toLex.injective h
  exact ⟨congrArg Prod.fst hh,toLex.injective (congrArg Prod.snd hh)⟩

theorem key_lt_add {b c:Fin r} {e f:Exp m} (h:key b e<key c f) (g:Exp m) :
    key b (e+g)<key c (f+g) := by
  rw [key_lt_iff] at h ⊢
  rcases h with h|⟨hbc,i,he,hi⟩
  · exact Or.inl h
  · refine Or.inr ⟨hbc,i,?_,?_⟩
    · intro j hj
      have hj':e j=f j:=he j hj
      change e j+g j=f j+g j
      rw [hj']
    · exact Nat.add_lt_add_right hi _

def Bad (P:Presentation A m r) (b:Fin r) (e:Exp m) : Prop :=
  ∃ c f,P.eval c f=P.eval b e ∧ key c f<key b e
def Good (P:Presentation A m r) (b:Fin r) (e:Exp m) : Prop := ¬Bad P b e

theorem bad_upward (P:Presentation A m r) (b:Fin r) {e f:Exp m}
    (hef:e≤f) (he:Bad P b e) : Bad P b f := by
  obtain ⟨c,g,hg,hkey⟩ := he
  let d:=f-e
  have hd:e+d=f := by
    ext i
    exact Nat.add_sub_of_le (hef i)
  refine ⟨c,g+d,?_,?_⟩
  · rw [←hd]
    exact P.translation c b g e hg d
  · rw [←hd]
    exact key_lt_add hkey d

theorem good_unique (P:Presentation A m r) {b c:Fin r} {e f:Exp m}
    (he:Good P b e) (hf:Good P c f) (hh:P.eval b e=P.eval c f) : b=c∧e=f := by
  rcases lt_trichotomy (key b e) (key c f) with h|h|h
  · exact (hf ⟨b,e,hh,h⟩).elim
  · exact key_injective h
  · exact (he ⟨c,f,hh.symm,h⟩).elim

theorem eval_fiber_finite (P:Presentation A m r) (x:A) :
    {p:Fin r×Exp m | P.eval p.1 p.2=x}.Finite := by
  classical
  let q:=P.grade x
  let g:Fin r×(Fin m→Fin (q+1))→Fin r×Exp m := fun p=>(p.1,fun i=>(p.2 i:ℕ))
  apply (Set.finite_range g).subset
  rintro ⟨b,e⟩ he
  have h:q=P.residualGrade b+∑ i,e i := by
    rw [←P.grade_eval,he]
  have hle (i:Fin m):e i≤q := by
    have hh:e i≤∑ j,e j:=single_le_sum (fun _ _=>Nat.zero_le _) (mem_univ i)
    omega
  exact ⟨(b,fun i=>⟨e i,by have hh:=hle i;omega⟩),rfl⟩

theorem exists_good (P:Presentation A m r) (x:A)
    (hx:∃ b e,P.eval b e=x) : ∃ b e,Good P b e ∧ P.eval b e=x := by
  classical
  let S:Set (Fin r×Exp m):={p|P.eval p.1 p.2=x}
  have hs:S.Nonempty := by obtain ⟨b,e,he⟩:=hx;exact ⟨(b,e),he⟩
  obtain ⟨⟨b,e⟩,hmin⟩ := (eval_fiber_finite P x).exists_minimalFor
    (fun p:Fin r×Exp m=>key p.1 p.2) S hs
  have he:P.eval b e=x:=hmin.1
  refine ⟨b,e,?_,he⟩
  rintro ⟨c,f,hf,hkey⟩
  exact hmin.not_lt (show (c,f)∈S from hf.trans he) hkey

def MinimalBad (P:Presentation A m r) (b:Fin r) : Set (Exp m) :=
  {e| Bad P b e ∧ ∀ f≤e,Bad P b f→e≤f}

theorem minimalBad_finite (P:Presentation A m r) (b:Fin r) : (MinimalBad P b).Finite := by
  apply WellQuasiOrderedLE.finite_of_isAntichain
  intro e he f hf hne hef
  have hfe:=hf.2 e hef he.1
  exact hne (le_antisymm hef hfe)

theorem exists_minimalBad_le (P:Presentation A m r) (b:Fin r) (e:Exp m)
    (he:Bad P b e) : ∃ f∈MinimalBad P b,f≤e := by
  let S:Set (Exp m):={f|Bad P b f ∧ f≤e}
  have hS:S.Nonempty:=⟨e,he,le_rfl⟩
  obtain ⟨f,hf,hmin⟩:= (wellFounded_lt (α:=Exp m)).has_min S hS
  refine ⟨f,⟨hf.1,?_⟩,hf.2⟩
  intro g hgf hg
  by_contra hng
  exact hmin g ⟨hg,hgf.trans hf.2⟩ (lt_of_le_not_ge hgf hng)

noncomputable def cap (P:Presentation A m r) (b:Fin r) (i:Fin m) : ℕ :=
  (minimalBad_finite P b).toFinset.sup (fun e=>e i)

def clamp (M e:Exp m) : Exp m := fun i=>min (M i) (e i)

theorem clamp_le (M e:Exp m) : clamp M e≤e := fun _=>min_le_right _ _
theorem clamp_le_cap (M e:Exp m) : clamp M e≤M := fun _=>min_le_left _ _

theorem clamp_bad_iff (P:Presentation A m r) (b:Fin r) (e:Exp m) :
    Bad P b (clamp (cap P b) e) ↔ Bad P b e := by
  constructor
  · exact bad_upward P b (clamp_le _ _)
  · intro he
    obtain ⟨f,hf,hfe⟩ := exists_minimalBad_le P b e he
    apply bad_upward P b _ hf.1
    intro i
    exact le_min (le_sup (f:=fun e:Exp m=>e i) (by simpa using hf)) (hfe i)

theorem clamp_good_iff (P:Presentation A m r) (b:Fin r) (e:Exp m) :
    Good P b (clamp (cap P b) e) ↔ Good P b e := not_congr (clamp_bad_iff P b e)

/-- Canonical cells: a clamped exponent vector is good and lies below
the finite cap. Coordinates reaching the cap are the free variables. -/
def Cell (P:Presentation A m r) (b:Fin r) (e:Exp m) : Prop :=
  e≤cap P b ∧ Good P b e

noncomputable def free (P:Presentation A m r) (b:Fin r) (e:Exp m) : Finset (Fin m) :=
  univ.filter fun i=>e i=cap P b i

def extend (e:Exp m) (free:Finset (Fin m)) (g:↥free→ℕ) : Exp m :=
  fun i=>e i+if hi:i∈free then g ⟨i,hi⟩ else 0

theorem clamp_extend (P:Presentation A m r) (b:Fin r) (e:Exp m) (hc:Cell P b e)
    (g:↥(free P b e)→ℕ) :
    clamp (cap P b) (extend e (free P b e) g)=e := by
  classical
  ext i
  unfold clamp extend
  by_cases hi:i∈free P b e
  · have he:(e i)=cap P b i := (mem_filter.mp hi).2
    rw [dite_eq_left hi,he,min_eq_left (by omega)]
  · rw [dite_eq_right hi,add_zero,min_eq_right (hc.1 i)]

theorem extend_good (P:Presentation A m r) (b:Fin r) (e:Exp m) (hc:Cell P b e)
    (g:↥(free P b e)→ℕ) : Good P b (extend e (free P b e) g) := by
  rw [←clamp_good_iff P b]
  rw [clamp_extend P b e hc]
  exact hc.2

theorem extend_inj (e:Exp m) (F:Finset (Fin m)) : Function.Injective (extend e F) := by
  intro g h he
  funext i
  have hh:=congrFun he i.val
  simp only [extend,dite_eq_left i.property] at hh
  exact Nat.add_left_cancel hh

#print axioms exists_good
#print axioms clamp_good_iff
#print axioms extend_good
end DouaiCanonical

