module
public import FMPShape
public import FMPBinomial
public import Mathlib.Data.Fintype.EquivFin
@[expose] public section
namespace FMPCoproduct
open Finset Polynomial
noncomputable section
variable {V : Type*} [DecidableEq V] (R : V → V → Prop)

def Maps (U:Finset V) (t:ℕ) :=
  {f : ↥U → Fin t // ∀ x y, R x.val y.val → f x≤f y}

instance mapsFinite (U:Finset V) (t:ℕ) : Finite (Maps R U t) :=
  Finite.of_injective Subtype.val Subtype.val_injective

local instance mapsFintype (U:Finset V) (t:ℕ) : Fintype (Maps R U t) := Fintype.ofFinite _

def count (U:Finset V) (t:ℕ) : ℕ := Nat.card (Maps R U t)

def IsIdeal (U I : Finset V) : Prop :=
  I⊆U ∧ ∀ x∈U, ∀ y∈I, R x y → x∈I

def ideals (U:Finset V) : Finset (Finset V) := by
  classical
  exact U.powerset.filter (IsIdeal R U)

omit [DecidableEq V] in theorem mem_ideals {U I : Finset V} : I∈ideals R U ↔ IsIdeal R U I := by
  classical
  simp only [ideals,mem_filter,mem_powerset]
  exact ⟨And.right,fun h=>⟨h.1,h⟩⟩

def leftSet {U:Finset V} {t s:ℕ} (f:Maps R U (t+s)) : Finset V := by
  classical
  exact U.attach.filter (fun x=> (f.val x:ℕ)<t) |>.image Subtype.val

theorem mem_leftSet {U:Finset V} {t s:ℕ} (f:Maps R U (t+s)) (x:V) :
    x∈leftSet R f ↔ ∃ hx:x∈U,(f.val ⟨x,hx⟩:ℕ)<t := by
  classical
  simp only [leftSet,mem_image,mem_filter,mem_attach,true_and]
  constructor
  · rintro ⟨⟨a,ha⟩,hf,rfl⟩
    exact ⟨ha,hf⟩
  · rintro ⟨hx,hf⟩
    exact ⟨⟨x,hx⟩,hf,rfl⟩

theorem leftIdeal {U:Finset V} {t s:ℕ} (f:Maps R U (t+s)) :
    IsIdeal R U (leftSet R f) := by
  refine ⟨fun x hx=>((mem_leftSet R f x).mp hx).choose,?_⟩
  intro x hx y hy hxy
  obtain ⟨hyu,hf⟩ := (mem_leftSet R f y).mp hy
  exact (mem_leftSet R f x).mpr ⟨hx,lt_of_le_of_lt (f.property ⟨x,hx⟩ ⟨y,hyu⟩ hxy) hf⟩

def leftMap {U:Finset V} {t s:ℕ} (f:Maps R U (t+s)) : Maps R (leftSet R f) t := by
  let get := fun x : ↥(leftSet R f) => ((mem_leftSet R f x.val).mp x.property)
  refine ⟨fun x => ⟨f.val ⟨x.val,(get x).choose⟩,(get x).choose_spec⟩,?_⟩
  intro x y hxy
  exact f.property _ _ hxy

def rightMap {U:Finset V} {t s:ℕ} (f:Maps R U (t+s)) : Maps R (U\leftSet R f) s := by
  let get := fun x : ↥(U\leftSet R f) => (mem_sdiff.mp x.property).1
  have hge (x : ↥(U\leftSet R f)) : t≤(f.val ⟨x.val,get x⟩:ℕ) := by
    by_contra! h
    exact (mem_sdiff.mp x.property).2 ((mem_leftSet R f x.val).mpr ⟨get x,h⟩)
  refine ⟨fun x => ⟨(f.val ⟨x.val,get x⟩:ℕ)-t,?_⟩,?_⟩
  · have h:= (f.val ⟨x.val,get x⟩).isLt
    have hh:=hge x
    omega
  · intro x y hxy
    exact Nat.sub_le_sub_right (f.property ⟨x.val,get x⟩ ⟨y.val,get y⟩ hxy) t

def merge {U I : Finset V} {t s:ℕ} (hI:IsIdeal R U I) (f:Maps R I t)
    (g:Maps R (U\I) s) : Maps R U (t+s) := by
  classical
  refine ⟨fun x => if hx:x.val∈I then ⟨f.val ⟨x.val,hx⟩,by have := (f.val ⟨x.val,hx⟩).isLt; omega⟩
    else ⟨t+(g.val ⟨x.val,mem_sdiff.mpr ⟨x.property,hx⟩⟩:ℕ),by have := (g.val ⟨x.val,mem_sdiff.mpr ⟨x.property,hx⟩⟩).isLt; omega⟩,?_⟩
  intro x y hxy
  by_cases hx:x.val∈I <;> by_cases hy:y.val∈I <;> simp [hx,hy]
  · exact f.property _ _ hxy
  · have hh:=(f.val ⟨x.val,hx⟩).isLt
    omega
  · exact False.elim (hx (hI.2 x.val x.property y.val hy hxy))
  · exact g.property ⟨x.val,mem_sdiff.mpr ⟨x.property,hx⟩⟩ ⟨y.val,mem_sdiff.mpr ⟨y.property,hy⟩⟩ hxy

theorem merge_leftSet {U I:Finset V} {t s:ℕ} (hI:IsIdeal R U I)
    (f:Maps R I t) (g:Maps R (U\I) s) : leftSet R (merge R hI f g)=I := by
  classical
  ext x
  rw [mem_leftSet]
  constructor
  · rintro ⟨hx,hv⟩
    by_contra hn
    simp [merge,hn] at hv
  · intro hx
    refine ⟨hI.1 hx,?_⟩
    simp [merge,hx]

theorem pair_heq {U I J:Finset V} {t s:ℕ} (h:I=J)
    (f:Maps R I t) (g:Maps R (U\I) s) (f':Maps R J t) (g':Maps R (U\J) s)
    (hf:∀ (x:V) (hi:x∈I) (hj:x∈J),f.val ⟨x,hi⟩=f'.val ⟨x,hj⟩)
    (hg:∀ (x:V) (hi:x∈U\I) (hj:x∈U\J),g.val ⟨x,hi⟩=g'.val ⟨x,hj⟩) :
    HEq (f,g) (f',g') := by
  subst J
  have h1:f=f' := Subtype.ext (funext fun x=>hf x.val x.property x.property)
  have h2:g=g' := Subtype.ext (funext fun x=>hg x.val x.property x.property)
  rw [h1,h2]

def splitEquiv (U:Finset V) (t s:ℕ) :
    Maps R U (t+s) ≃ Σ I:↥(ideals R U), Maps R I.val t × Maps R (U\I.val) s := by
  classical
  refine {
    toFun := fun f=>⟨⟨leftSet R f,(mem_ideals R).mpr (leftIdeal R f)⟩,leftMap R f,rightMap R f⟩
    invFun := fun ⟨I,f,g⟩=>merge R ((mem_ideals R).mp I.property) f g
    left_inv := ?_
    right_inv := ?_ }
  · intro f
    apply Subtype.ext
    funext x
    apply Fin.ext
    by_cases hx:x.val∈leftSet R f
    · simp [merge,hx,leftMap]
    · have hh:t≤(f.val x:ℕ):=by
        by_contra! hh
        exact hx ((mem_leftSet R f x.val).mpr ⟨x.property,hh⟩)
      simp [merge,hx,rightMap]
      omega
  · rintro ⟨I,f,g⟩
    have hI:=(mem_ideals R).mp I.property
    have hh:leftSet R (merge R hI f g)=I.val:=merge_leftSet R hI f g
    have he: (⟨leftSet R (merge R hI f g),(mem_ideals R).mpr (leftIdeal R (merge R hI f g))⟩ : ↥(ideals R U))=I := Subtype.ext hh
    apply Sigma.ext he
    change HEq (leftMap R (merge R hI f g),rightMap R (merge R hI f g)) (f,g)
    apply pair_heq R hh
    · intro x hx hy
      apply Fin.ext
      simp [leftMap,merge,hy]
    · intro x hx hy
      apply Fin.ext
      have hn:= (mem_sdiff.mp hy).2
      simp [rightMap,merge,hn]

theorem count_add (U:Finset V) (t s:ℕ) :
    count R U (t+s) = ∑ I∈ideals R U,count R I t * count R (U\I) s := by
  classical
  unfold count
  rw [Nat.card_congr (splitEquiv R U t s)]
  simp only [Nat.card_eq_fintype_card, Fintype.card_sigma, Fintype.card_prod]
  change ∑ I ∈ (ideals R U).attach, Fintype.card (Maps R I.val t) * Fintype.card (Maps R (U\I.val) s) = _
  exact Finset.sum_attach (ideals R U) (fun I=> Fintype.card (Maps R I t) * Fintype.card (Maps R (U\I) s))

omit [DecidableEq V] in theorem count_empty (t:ℕ) : count R ∅ t = 1 := by
  classical
  unfold count
  let : IsEmpty (↥(∅:Finset V)) := ⟨fun x=>notMem_empty x.val x.property⟩
  let : Subsingleton (Maps R (∅:Finset V) t) := by
    apply Subtype.coe_injective.subsingleton
  let : Nonempty (Maps R (∅:Finset V) t) := ⟨⟨fun x=>isEmptyElim x,fun x=>isEmptyElim x⟩⟩
  exact Nat.card_unique

omit [DecidableEq V] in theorem count_zero {U:Finset V} (hU:U.Nonempty) : count R U 0 = 0 := by
  obtain ⟨x,hx⟩:=hU
  let : IsEmpty (Maps R U 0) := ⟨fun f=>Fin.elim0 (f.val ⟨x,hx⟩)⟩
  simp [count,Nat.card_eq_fintype_card]

omit [DecidableEq V] in theorem count_one (U:Finset V) : count R U 1 = 1 := by
  let : Subsingleton (Maps R U 1) := Subtype.coe_injective.subsingleton
  let : Nonempty (Maps R U 1) := ⟨⟨fun _=>0,fun _ _ _=>le_rfl⟩⟩
  exact Nat.card_unique

#print axioms count_add

end
end FMPCoproduct
