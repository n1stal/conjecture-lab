module
public import SSUnifMiddleLower

@[expose] public section
namespace SimonovitsSos
open Finset Erdos272Prior
open scoped Classical

def phLeft (X s : ℕ) : ℕ := (X-s)/2
def phRight (X s : ℕ) : ℕ := (X-3*s)/4
def phSq (a : ℕ) := (range a).product (range a)
def phUnits (X s : ℕ) := (phSq (phLeft X s)).filter (fun p=>p.1+p.2+2*s+1≤X)
def phTwos (X s : ℕ) := phSq (phRight X s)

lemma ph_sq_mem {p : ℕ×ℕ} {a :ℕ} : p∈phSq a ↔ p.1<a ∧ p.2<a := by
  simp [phSq]
lemma ph_sq_card (a:ℕ) : (phSq a).card=a^2 := by
  calc
    _=(range a).card*(range a).card := Finset.card_product _ _
    _=a^2 := by simp [pow_two]

private lemma ph_strict_half (s:ℕ) :
    2*((phSq s).filter (fun p=>p.1<p.2)).card≤s^2 := by
  classical
  let H:=(phSq s).filter (fun p=>p.1<p.2)
  let swap : ℕ×ℕ → ℕ×ℕ := fun p=>(p.2,p.1)
  have hinj : Function.Injective swap := by
    intro x y h
    exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
  have hdis : Disjoint H (H.image swap) := by
    apply disjoint_left.mpr
    intro p hp hp'
    obtain ⟨q,hq,rfl⟩:=mem_image.mp hp'
    have h1:= (mem_filter.mp hp).2
    have h2:= (mem_filter.mp hq).2
    change q.2<q.1 at h1
    omega
  have hsub : H∪H.image swap⊆phSq s := by
    intro x hx
    rcases mem_union.mp hx with h|h
    · exact (mem_filter.mp h).1
    · obtain ⟨y,hy,rfl⟩:=mem_image.mp h
      obtain ⟨h1,h2⟩:=ph_sq_mem.mp (mem_filter.mp hy).1
      exact ph_sq_mem.mpr ⟨h2,h1⟩
  have h:=card_le_card hsub
  rw [card_union_of_disjoint hdis,card_image_of_injective _ hinj,ph_sq_card] at h
  exact (show 2*H.card≤s^2 by omega)

lemma ph_unit_deficit {X s:ℕ} (hx:3*s≤X) :
    2*(phLeft X s)^2 ≤ 2*(phUnits X s).card+s^2 := by
  classical
  let a:=phLeft X s
  let Q:=phSq a
  let B:=Q.filter (fun p=>¬p.1+p.2+2*s+1≤X)
  let H:=(phSq s).filter (fun p=>p.1<p.2)
  have ha : 2*a≤X-s := by dsimp [a,phLeft];omega
  have bounds (p:ℕ×ℕ) (hp:p∈B) : p.1<a ∧ p.2<a ∧
      (a-1-p.1)+(a-1-p.2)+2≤s := by
    obtain ⟨i,j⟩:=ph_sq_mem.mp (mem_filter.mp hp).1
    have hz:¬p.1+p.2+2*s+1≤X := (mem_filter.mp hp).2
    omega
  let f : ℕ×ℕ → ℕ×ℕ := fun p=>(a-1-p.1,s-1-(a-1-p.2))
  have hBH:B.card≤H.card := by
    apply card_le_card_of_injOn f
    · intro p hp
      obtain ⟨i,j,hij⟩:=bounds p hp
      apply mem_filter.mpr
      refine ⟨ph_sq_mem.mpr ⟨?_,?_⟩,?_⟩ <;> dsimp [f] <;> omega
    · intro p hp q hq h
      obtain ⟨pi,pj,hp'⟩:=bounds p hp
      obtain ⟨qi,qj,hq'⟩:=bounds q hq
      have he1:a-1-p.1=a-1-q.1 := congrArg Prod.fst h
      have he2:s-1-(a-1-p.2)=s-1-(a-1-q.2) := congrArg Prod.snd h
      exact Prod.ext (by omega) (by omega)
  have hsplit:(phUnits X s).card+B.card=Q.card :=
    card_filter_add_card_filter_not (s:=Q) _
  have hQ:Q.card=a^2:=ph_sq_card _
  have hhalf:2*H.card≤s^2:=ph_strict_half _
  change 2*a^2≤_
  omega

lemma ph_rounding {X s :ℕ} (hx:3*s≤X) :
    4*(X-s)^2+(X-3*s)^2 ≤
      16*((phUnits X s).card+(phTwos X s).card)+8*s^2+100*(X+1) := by
  have hz:=ph_unit_deficit hx
  let a:=phLeft X s
  let b:=phRight X s
  have h1:X-s≤2*a+1 := by dsimp [a,phLeft];omega
  have h2:X-3*s≤4*b+3 := by dsimp [b,phRight];omega
  have h3:a≤X := by dsimp [a,phLeft];omega
  have h4:b≤X := by dsimp [b,phRight];omega
  have h5:(phTwos X s).card=b^2 := ph_sq_card _
  change 2*a^2≤_ at hz
  rw [h5]
  nlinarith only [hz,h3,h4,Nat.pow_le_pow_left h1 2,Nat.pow_le_pow_left h2 2]

end SimonovitsSos
