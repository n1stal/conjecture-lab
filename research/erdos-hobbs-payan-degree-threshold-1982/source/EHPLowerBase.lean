module
public import EHPBase
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Union
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Ring

@[expose] public section
namespace ErdosHobbsPayan1982
open Finset
open scoped Classical
namespace Lower

abbrev Label (t:ℕ) := Fin t×(Fin t×Fin (t^3))
abbrev Pair (t:ℕ) := Label t×Label t
abbrev Mode (t:ℕ) := (Fin t×Fin t) ⊕ (Fin t×(Fin t×Fin t))
abbrev Vtx (t:ℕ) := (Label t×Fin (t^8)) ⊕
  ((Pair t) ⊕ ((Mode t×Label t) ⊕ (Mode t×Mode t)))

def pv {t:ℕ} (i:Label t)(k:Fin (t^8)) : Vtx t := Sum.inl (i,k)
def xv {t:ℕ} (p:Pair t) : Vtx t := Sum.inr (Sum.inl p)
def yv {t:ℕ} (Q:Mode t)(i:Label t) : Vtx t := Sum.inr (Sum.inr (Sum.inl (Q,i)))
def zv {t:ℕ} (Q R:Mode t) : Vtx t := Sum.inr (Sum.inr (Sum.inr (Q,R)))

def Endpoint {t:ℕ} (i:Label t)(p:Pair t) : Prop := i=p.1 ∨ i=p.2

def Share {t:ℕ} (p q:Pair t) : Prop := Endpoint p.1 q ∨ Endpoint p.2 q

def SmallChunk {t:ℕ} (g:Fin t×Fin t)(i:Label t) : Prop :=
  i.1=g.1 ∧ i.2.1=g.2

def MacroTriple {t:ℕ} (g:Fin t×(Fin t×Fin t))(i:Label t) : Prop :=
  i.1=g.1 ∨ i.1=g.2.1 ∨ i.1=g.2.2

def InMode {t:ℕ} : Mode t→Pair t→Prop
  | Sum.inl g,p => SmallChunk g p.1 ∨ SmallChunk g p.2
  | Sum.inr g,p => MacroTriple g p.1 ∧ MacroTriple g p.2

/-- Inclusive graph relation, on the four disjoint literal vertex banks.
Ordered pairs and repeated labels only enlarge the available star banks;
no degree or intersection argument depends on removing duplicates. -/
def rel {t:ℕ} : Vtx t→Vtx t→Prop
  | Sum.inl p,Sum.inl q => p.1=q.1
  | Sum.inl p,Sum.inr (Sum.inl q) => Endpoint p.1 q
  | Sum.inr (Sum.inl q),Sum.inl p => Endpoint p.1 q
  | Sum.inl p,Sum.inr (Sum.inr (Sum.inl y)) => p.1=y.2
  | Sum.inr (Sum.inr (Sum.inl y)),Sum.inl p => p.1=y.2
  | Sum.inl _,Sum.inr (Sum.inr (Sum.inr _)) => False
  | Sum.inr (Sum.inr (Sum.inr _)),Sum.inl _ => False
  | Sum.inr (Sum.inl p),Sum.inr (Sum.inl q) => Share p q
  | Sum.inr (Sum.inl p),Sum.inr (Sum.inr (Sum.inl y)) => InMode y.1 p ∨ Endpoint y.2 p
  | Sum.inr (Sum.inr (Sum.inl y)),Sum.inr (Sum.inl p) => InMode y.1 p ∨ Endpoint y.2 p
  | Sum.inr (Sum.inl p),Sum.inr (Sum.inr (Sum.inr z)) => InMode z.1 p ∨ InMode z.2 p
  | Sum.inr (Sum.inr (Sum.inr z)),Sum.inr (Sum.inl p) => InMode z.1 p ∨ InMode z.2 p
  | Sum.inr (Sum.inr _),Sum.inr (Sum.inr _) => True

lemma rel_refl {t:ℕ} (v:Vtx t) : rel v v := by
  rcases v with p|p
  · rfl
  rcases p with p|p
  · exact Or.inl (Or.inl rfl)
  · rcases p <;> trivial

lemma rel_symm {t:ℕ} {v w:Vtx t} (h:rel v w) : rel w v := by
  rcases v with v|(v|(v|v)) <;> rcases w with w|(w|(w|w)) <;>
    simp only [rel,Share,Endpoint] at h ⊢ <;> grind

def graph (t:ℕ) : SimpleGraph (Vtx t) where
  Adj v w := v≠w ∧ rel v w
  symm := ⟨fun _ _ h=>⟨h.1.symm,rel_symm h.2⟩⟩
  loopless := ⟨fun _ h=>h.1 rfl⟩

lemma closed_iff {t:ℕ}(v w:Vtx t) : ClosedAdj (graph t) v w ↔ rel v w := by
  constructor
  · rintro (rfl|h)
    · exact rel_refl _
    · exact h.2
  · intro h
    by_cases he:v=w
    · exact Or.inl he
    · exact Or.inr ⟨he,h⟩

lemma endpoint_share {t:ℕ}{i:Label t}{p q:Pair t}
    (hp:Endpoint i p)(hq:Endpoint i q) : Share p q := by
  rcases hp with h|h
  · exact Or.inl (h ▸ hq)
  · exact Or.inr (h ▸ hq)

lemma share_symm {t:ℕ}{p q:Pair t}(h:Share p q) : Share q p := by
  unfold Share Endpoint at *
  grind

/-- The star-or-triangle property of a family of intersecting pairs;
valid also for ordered pairs and diagonal pairs. -/
lemma pair_clique_modes {t:ℕ}(ht:0<t)(X:Finset (Pair t))
    (h:∀p∈X,∀q∈X,Share p q) :
    ∃Q:Mode t,∀p∈X,InMode Q p := by
  classical
  by_cases hs:∃i:Label t,∀p∈X,Endpoint i p
  · obtain ⟨i,hi⟩:=hs
    refine ⟨Sum.inl (i.1,i.2.1),?_⟩
    intro p hp
    rcases hi p hp with hp|hp
    · exact Or.inl (by simp [SmallChunk,←hp])
    · exact Or.inr (by simp [SmallChunk,←hp])
  push Not at hs
  let i0:Label t := (⟨0,ht⟩,⟨0,ht⟩,⟨0,by positivity⟩)
  obtain ⟨p,hp,_⟩:=hs i0
  let a:=p.1
  let b:=p.2
  obtain ⟨q,hq,hqa⟩:=hs a
  have hqb : Endpoint b q := by
    have hh := h p hp q hq
    exact hh.resolve_left hqa
  obtain ⟨c,hqc⟩ : ∃c:Label t,
      (q.1=b ∧ q.2=c)∨(q.2=b ∧ q.1=c) := by
    rcases hqb with he|he
    · exact ⟨q.2,Or.inl ⟨he.symm,rfl⟩⟩
    · exact ⟨q.1,Or.inr ⟨he.symm,rfl⟩⟩
  have hab:a≠b := by
    intro he
    exact hqa (he ▸ hqb)
  have hac:a≠c := by
    intro he
    apply hqa
    rcases hqc with hqc|hqc
    · exact Or.inr (he.trans hqc.2.symm)
    · exact Or.inl (he.trans hqc.2.symm)
  have hbc:b≠c := by
    intro he
    obtain ⟨r,hr,hrb⟩:=hs b
    have hh := h q hq r hr
    unfold Share at hh
    rcases hqc with hqc|hqc
    · rw [hqc.1,hqc.2,←he] at hh
      exact hrb (hh.resolve_left hrb)
    · rw [hqc.1,hqc.2,←he] at hh
      exact hrb (hh.resolve_left hrb)
  obtain ⟨r,hr,hrb⟩:=hs b
  have hra : Endpoint a r := by
    have hh := h p hp r hr
    exact hh.resolve_right hrb
  have hrc : Endpoint c r := by
    have hh := h q hq r hr
    unfold Share at hh
    rcases hqc with hqc|hqc
    · rw [hqc.1,hqc.2] at hh
      exact hh.resolve_left hrb
    · rw [hqc.1,hqc.2] at hh
      exact hh.resolve_right hrb
  refine ⟨Sum.inr (a.1,b.1,c.1),?_⟩
  intro z hz
  have hzp := h p hp z hz
  have hzq := h q hq z hz
  have hzr := h r hr z hz
  have hends : (z.1=a∨z.1=b∨z.1=c)∧(z.2=a∨z.2=b∨z.2=c) := by
    change (Endpoint a z∨Endpoint b z) at hzp
    simp only [Share,Endpoint] at hzq hzr hra hrc hzp
    rcases hqc with hqc|hqc <;> grind
  rcases hends with ⟨h1,h2⟩
  unfold InMode MacroTriple
  constructor
  · rcases h1 with he|he|he <;> simp [he]
  · rcases h2 with he|he|he <;> simp [he]

end Lower
end ErdosHobbsPayan1982
