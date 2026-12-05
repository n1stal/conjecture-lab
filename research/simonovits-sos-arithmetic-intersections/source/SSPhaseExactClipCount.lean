module
public import SSPhaseTwoCount
public import Mathlib.Algebra.BigOperators.Intervals

@[expose] public section
namespace SimonovitsSos
open Finset
open scoped Classical

/-- The strict triangle of nonnegative deficit positions. -/
def exactTri (m:ℕ) : Finset (ℕ×ℕ) :=
  ((range m).product (range m)).filter (fun p=>p.1+p.2<m)

lemma mem_exactTri {m:ℕ} {p:ℕ×ℕ} : p∈exactTri m ↔ p.1+p.2<m := by
  constructor
  · intro h
    exact (mem_filter.mp h).2
  · intro h
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩,h⟩

lemma exactTri_twice_card (m:ℕ) : 2*(exactTri m).card=m*(m+1) := by
  classical
  let rows (p:ℕ):= (range (m-p)).image (fun q=>(p,q))
  have he : (range m).biUnion rows=exactTri m := by
    ext x
    constructor
    · intro hx
      obtain ⟨p,hp,hx'⟩:=mem_biUnion.mp hx
      obtain ⟨q,hq,rfl⟩:=mem_image.mp hx'
      have hp':=mem_range.mp hp
      have hq':=mem_range.mp hq
      apply mem_exactTri.mpr
      omega
    · intro hx
      have hx':=mem_exactTri.mp hx
      exact mem_biUnion.mpr ⟨x.1,mem_range.mpr (by omega),
        mem_image.mpr ⟨x.2,mem_range.mpr (by omega),by cases x;rfl⟩⟩
  have hd : (↑(range m):Set ℕ).PairwiseDisjoint rows := by
    intro p hp q hq hpq
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨a,ha,he1⟩:=mem_image.mp hx
    obtain ⟨b,hb,he2⟩:=mem_image.mp hy
    exact hpq (congrArg Prod.fst (he1.trans he2.symm))
  have hc (p:ℕ) : (rows p).card=m-p := by
    change ((range (m-p)).image (fun q:ℕ=>(p,q))).card=m-p
    rw [card_image_of_injective _ (fun a b h=>congrArg Prod.snd h),card_range]
  rw [←he,card_biUnion hd]
  simp only [hc]
  clear he hd hc rows
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ]
    have hsum : (∑ p ∈ range m, (m+1-p))=(∑ p ∈ range m, (m-p))+m := by
      calc
        _ = ∑ p∈range m,((m-p)+1) := by
          apply sum_congr rfl
          intro p hp
          have hp':=mem_range.mp hp
          omega
        _ = _ := by simp [sum_add_distrib]
    rw [hsum,show m+1-m=1 by omega]
    nlinarith only [ih]

abbrev ExactCode := (ℕ×ℕ)×(ℕ×ℕ)

def exactCodeBase (m:ℕ) : Finset ExactCode :=
  (exactTri m).product ((range 2).product (range 2))

def exactCutL (m e:ℕ) : Finset ExactCode :=
  (exactCodeBase m).filter (fun p=>p.1.1=0 ∧ p.2.1=1 ∧ e=1)

def exactCutR (m h:ℕ) : Finset ExactCode :=
  (exactCodeBase m).filter (fun p=>p.1.2=0 ∧ p.2.2=1 ∧ h=1)

def exactCodes (m e h:ℕ) : Finset ExactCode :=
  (exactCodeBase m)\(exactCutL m e∪exactCutR m h)

lemma mem_exactCodeBase {m:ℕ} {p:ExactCode} :
    p∈exactCodeBase m ↔ p.1.1+p.1.2<m ∧ p.2.1<2 ∧ p.2.2<2 := by
  simp [exactCodeBase,mem_exactTri]

lemma mem_exactCodes {m e h:ℕ} {p:ExactCode} :
    p∈exactCodes m e h ↔ p.1.1+p.1.2<m ∧ p.2.1<2 ∧ p.2.2<2 ∧
      (p.1.1≠0 ∨ p.2.1≠1 ∨ e≠1) ∧ (p.1.2≠0 ∨ p.2.2≠1 ∨ h≠1) := by
  simp only [exactCodes,mem_sdiff,mem_union,exactCutL,exactCutR,mem_filter,
    mem_exactCodeBase]
  tauto

private lemma exactCodeBase_card (m:ℕ) : (exactCodeBase m).card=2*m*(m+1) := by
  have hb : ((range 2).product (range 2)).card=4 := by
    calc
      _=(range 2).card*(range 2).card:=card_product _ _
      _=4:=by simp
  have hc : (exactCodeBase m).card=(exactTri m).card*4 := by
    calc
      _=(exactTri m).card*((range 2).product (range 2)).card:=card_product _ _
      _=_:=by rw [hb]
  have h:=exactTri_twice_card m
  nlinarith only [h,hc]

private lemma exactCutL_card (m e:ℕ) (he:e≤1) : (exactCutL m e).card=2*m*e := by
  classical
  by_cases h:e=1
  · subst e
    let f : ℕ×ℕ→ExactCode := fun p=>((0,p.1),(1,p.2))
    have hset : ((range m).product (range 2)).image f=exactCutL m 1 := by
      ext p
      constructor
      · intro hp
        obtain ⟨q,hq,rfl⟩:=mem_image.mp hp
        have h1:=mem_range.mp (mem_product.mp hq).1
        have h2:=mem_range.mp (mem_product.mp hq).2
        exact mem_filter.mpr ⟨mem_exactCodeBase.mpr ⟨by dsimp [f];omega,by dsimp [f];omega,h2⟩,rfl,rfl,rfl⟩
      · intro hp
        obtain ⟨hb,ha,hbit,_⟩:=mem_filter.mp hp
        obtain ⟨h1,h2,h3⟩:=mem_exactCodeBase.mp hb
        apply mem_image.mpr
        refine ⟨(p.1.2,p.2.2),mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr h3⟩,?_⟩
        exact Prod.ext (Prod.ext ha.symm rfl) (Prod.ext hbit.symm rfl)
    rw [←hset,card_image_of_injective _ (by
      intro p q hq
      exact Prod.ext (congrArg (fun a:ExactCode=>a.1.2) hq)
        (congrArg (fun a:ExactCode=>a.2.2) hq))]
    calc
      _=(range m).card*(range 2).card:=card_product _ _
      _=2*m*1:=by simp;ring
  · have h0:e=0 := by omega
    subst e
    simp [exactCutL]

private lemma exactCutR_card (m h:ℕ) (hh:h≤1) : (exactCutR m h).card=2*m*h := by
  classical
  by_cases he:h=1
  · subst h
    let f : ℕ×ℕ→ExactCode := fun p=>((p.1,0),(p.2,1))
    have hset : ((range m).product (range 2)).image f=exactCutR m 1 := by
      ext p
      constructor
      · intro hp
        obtain ⟨q,hq,rfl⟩:=mem_image.mp hp
        have h1:=mem_range.mp (mem_product.mp hq).1
        have h2:=mem_range.mp (mem_product.mp hq).2
        exact mem_filter.mpr ⟨mem_exactCodeBase.mpr ⟨by dsimp [f];omega,h2,by dsimp [f];omega⟩,rfl,rfl,rfl⟩
      · intro hp
        obtain ⟨hb,ha,hbit,_⟩:=mem_filter.mp hp
        obtain ⟨h1,h2,h3⟩:=mem_exactCodeBase.mp hb
        apply mem_image.mpr
        refine ⟨(p.1.1,p.2.1),mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr h2⟩,?_⟩
        exact Prod.ext (Prod.ext rfl ha.symm) (Prod.ext rfl hbit.symm)
    rw [←hset,card_image_of_injective _ (by
      intro p q hq
      exact Prod.ext (congrArg (fun a:ExactCode=>a.1.1) hq)
        (congrArg (fun a:ExactCode=>a.2.1) hq))]
    calc
      _=(range m).card*(range 2).card:=card_product _ _
      _=2*m*1:=by simp;ring
  · have h0:h=0 := by omega
    subst h
    simp [exactCutR]

private lemma exactCuts_inter_card (m e h:ℕ) (hm:0<m) (he:e≤1) (hh:h≤1) :
    (exactCutL m e∩exactCutR m h).card=e*h := by
  classical
  by_cases h1:e=1
  · by_cases h2:h=1
    · subst e
      subst h
      have heq : exactCutL m 1∩exactCutR m 1=({((0,0),(1,1))}:Finset ExactCode) := by
        ext p
        constructor
        · intro hp
          obtain ⟨hl,hr⟩:=mem_inter.mp hp
          obtain ⟨_,h0,h1,_⟩:=mem_filter.mp hl
          obtain ⟨_,h0',h1',_⟩:=mem_filter.mp hr
          exact mem_singleton.mpr (Prod.ext (Prod.ext h0 h0') (Prod.ext h1 h1'))
        · intro hp
          rw [mem_singleton.mp hp]
          apply mem_inter.mpr
          exact ⟨mem_filter.mpr ⟨mem_exactCodeBase.mpr ⟨hm,by decide,by decide⟩,rfl,rfl,rfl⟩,
            mem_filter.mpr ⟨mem_exactCodeBase.mpr ⟨hm,by decide,by decide⟩,rfl,rfl,rfl⟩⟩
      simp [heq]
    · have h0:h=0 := by omega
      subst h
      simp [exactCutR]
  · have h0:e=0 := by omega
    subst e
    simp [exactCutL]

/-- Weighted triangular deficit with the two top margin fibers shortened
by their exact parity bits. No limiting estimate is involved. -/
theorem exactCodes_card {m e h:ℕ} (hm:0<m) (he:e≤1) (hh:h≤1) :
    (exactCodes m e h).card+2*m*(e+h)=2*m*(m+1)+e*h := by
  classical
  have hsub : exactCutL m e∪exactCutR m h⊆exactCodeBase m :=
    union_subset (filter_subset _ _) (filter_subset _ _)
  have hsplit:=card_sdiff_add_card_eq_card hsub
  change (exactCodes m e h).card+(exactCutL m e∪exactCutR m h).card=(exactCodeBase m).card at hsplit
  have hu:=card_union_add_card_inter (exactCutL m e) (exactCutR m h)
  rw [exactCutL_card m e he,exactCutR_card m h hh,exactCuts_inter_card m e h hm he hh] at hu
  rw [exactCodeBase_card m] at hsplit
  nlinarith only [hsplit,hu]

end SimonovitsSos
#print axioms SimonovitsSos.exactCodes_card
