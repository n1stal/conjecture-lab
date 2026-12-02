module

public import OboudiCoefficients
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace Oboudi
open Finset
set_option linter.unusedSectionVars false
variable {V:Type*} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj]

def priv (S:Finset V) (d:V) : Finset V :=
  (univ\S).filter fun x=>G.Adj x d ∧ ∀ w∈S,G.Adj x w→w=d

theorem mem_priv {S:Finset V} {d x:V} :
    x∈priv G S d ↔ x∉S ∧ G.Adj x d ∧ ∀ w∈S,G.Adj x w→w=d := by
  simp [priv]

def inducedPairs (S:Finset V) : Finset (V×V) :=
  (S ×ˢ S).filter fun p=>G.Adj p.1 p.2

theorem mem_inducedPairs {S:Finset V} {p:V×V} :
    p∈inducedPairs G S ↔ p.1∈S ∧ p.2∈S ∧ G.Adj p.1 p.2 := by
  simp [inducedPairs,and_assoc]

/-- A minimum dominating set maximizing induced adjacency pairs has an
external private neighbour at every selected vertex. -/
theorem exists_private_min_dom (hI:NoIsolates G) (gamma:ℕ)
    (hmin:∀ S:Finset V,Dom G S → gamma≤S.card)
    (hExists:∃ S:Finset V,Dom G S∧S.card=gamma) :
    ∃ S:Finset V,Dom G S∧S.card=gamma∧∀ d∈S,(priv G S d).Nonempty := by
  classical
  let C:Finset (Finset V):=(domSets G).filter fun S=>S.card=gamma
  have hC:C.Nonempty:=by
    obtain ⟨S,hS,hc⟩:=hExists
    exact ⟨S,mem_filter.mpr ⟨mem_domSets G|>.mpr hS,hc⟩⟩
  obtain ⟨S,hS,hmax⟩:=exists_max_image C (fun T=>(inducedPairs G T).card) hC
  obtain ⟨hs,hcard⟩:=mem_filter.mp hS
  have hdom:= (mem_domSets G).mp hs
  refine ⟨S,hdom,hcard,?_⟩
  intro d hd
  by_contra hn
  have hother:∀ x:V,x∉S→G.Adj x d→∃ w∈S.erase d,G.Adj x w := by
    intro x hx ha
    by_contra! hh
    apply hn
    refine ⟨x,(mem_priv G).mpr ⟨hx,ha,?_⟩⟩
    intro w hw haw
    by_contra hne
    exact hh w (mem_erase.mpr ⟨hne,hw⟩) haw
  have hdelDom (hnd:∃ w∈S.erase d,G.Adj d w) :
      Dom G (S.erase d) := by
    intro x
    by_cases he:x=d
    · subst x
      exact Or.inr hnd
    · rcases hdom x with hx|⟨w,hw,haw⟩
      · exact Or.inl (mem_erase.mpr ⟨he,hx⟩)
      · by_cases hx:x∈S
        · exact Or.inl (mem_erase.mpr ⟨he,hx⟩)
        · by_cases hwd:w=d
          · subst w
            exact Or.inr (hother x hx haw)
          · exact Or.inr ⟨w,mem_erase.mpr ⟨hwd,hw⟩,haw⟩
  have hno (w:V) (hw:w∈S) : ¬G.Adj d w := by
    intro ha
    have hne:w≠d:= (G.ne_of_adj ha).symm
    have hc:=hmin _ (hdelDom ⟨w,mem_erase.mpr ⟨hne,hw⟩,ha⟩)
    rw [card_erase_of_mem hd,hcard] at hc
    have hpos:0<gamma:=hcard ▸ card_pos.mpr ⟨d,hd⟩
    omega
  obtain ⟨x,hax⟩:=hI d
  have hx:x∉S:=fun hx=>hno x hx hax
  obtain ⟨w,hw,haw⟩:=hother x hx (hax.symm)
  let T:=insert x (S.erase d)
  have hTcard:T.card=gamma := by
    unfold T
    rw [card_insert_of_notMem (fun hx' =>hx (mem_erase.mp hx').2),card_erase_of_mem hd,hcard]
    have hpos:0<gamma:=hcard ▸ card_pos.mpr ⟨d,hd⟩
    omega
  have hTdom:Dom G T := by
    intro v
    by_cases hv:v=d
    · subst v
      exact Or.inr ⟨x,mem_insert_self _ _,hax⟩
    · by_cases hvs:v∈S
      · exact Or.inl (mem_insert_of_mem (mem_erase.mpr ⟨hv,hvs⟩))
      · rcases hdom v with h|⟨z,hz,haz⟩
        · exact (hvs h).elim
        · by_cases hzd:z=d
          · subst z
            obtain ⟨y,hy,hay⟩:=hother v hvs haz
            exact Or.inr ⟨y,mem_insert_of_mem hy,hay⟩
          · exact Or.inr ⟨z,mem_insert_of_mem (mem_erase.mpr ⟨hzd,hz⟩),haz⟩
  have hTC:T∈C:=mem_filter.mpr ⟨(mem_domSets G).mpr hTdom,hTcard⟩
  have hsub:inducedPairs G S⊆inducedPairs G T := by
    rintro ⟨u,v⟩ hp
    obtain ⟨hu,hv,ha⟩:=(mem_inducedPairs G).mp hp
    have hune:u≠d:=fun h=>hno v hv (h▸ha)
    have hvne:v≠d:=fun h=>hno u hu (h▸ha.symm)
    exact (mem_inducedPairs G).mpr
      ⟨mem_insert_of_mem (mem_erase.mpr ⟨hune,hu⟩),
       mem_insert_of_mem (mem_erase.mpr ⟨hvne,hv⟩),ha⟩
  have hnew:(x,w)∈inducedPairs G T:= (mem_inducedPairs G).mpr
    ⟨mem_insert_self _ _,mem_insert_of_mem hw,haw⟩
  have hnewnot:(x,w)∉inducedPairs G S:=fun h=>hx ((mem_inducedPairs G).mp h).1
  have hlt:(inducedPairs G S).card<(inducedPairs G T).card:=card_lt_card
    (Finset.ssubset_iff_subset_ne.mpr ⟨hsub,fun he=>hnewnot (he.symm ▸ hnew)⟩)
  exact (not_lt_of_ge (hmax T hTC)) hlt

def privateAll (S:Finset V) : Finset V := S.biUnion (priv G S)
def minGood (S:Finset V) : Finset V := S.filter fun d=>(priv G S d).card=1
def shared (S:Finset V) : Finset V := (univ\S)\privateAll G S

theorem priv_disjoint (S:Finset V) {a b:V} (_ha:a∈S) (hb:b∈S) (hab:a≠b) :
    Disjoint (priv G S a) (priv G S b) := by
  rw [disjoint_left]
  intro x hxa hxb
  have he:=((mem_priv G).mp hxa).2.2 b hb ((mem_priv G).mp hxb).2.1
  exact hab he.symm

theorem privateAll_sub (S:Finset V) : privateAll G S⊆univ\S := by
  intro x hx
  obtain ⟨d,hd,hxd⟩:=mem_biUnion.mp hx
  exact mem_sdiff.mpr ⟨mem_univ _,((mem_priv G).mp hxd).1⟩

theorem privateAll_card (S:Finset V) :
    (privateAll G S).card=∑ d∈S,(priv G S d).card := by
  classical
  unfold privateAll
  apply card_biUnion
  intro a ha b hb hab
  exact priv_disjoint G S ha hb hab

theorem private_good_bound (S:Finset V) (hp:∀ d∈S,(priv G S d).Nonempty) :
    2*S.card≤(privateAll G S).card+(minGood G S).card := by
  classical
  rw [privateAll_card]
  have h: ∀ d∈S,(2:ℕ)≤(priv G S d).card + (if (priv G S d).card=1 then 1 else 0) := by
    intro d hd
    have hh:=card_pos.mpr (hp d hd)
    split <;> omega
  have hh:=sum_le_sum h
  rw [sum_add_distrib,sum_const,smul_eq_mul,show (∑ d∈S,if (priv G S d).card=1 then 1 else 0)=(minGood G S).card by
    rw [sum_boole];rfl] at hh
  omega

theorem shared_card (S:Finset V) :
    (shared G S).card+(privateAll G S).card+S.card=Fintype.card V := by
  classical
  have hsub:=privateAll_sub G S
  have h1: (privateAll G S).card≤(univ\S).card:=card_le_card hsub
  have h2: S.card≤Fintype.card V:=card_le_univ S
  rw [shared,card_sdiff_of_subset hsub,card_sdiff_of_subset (subset_univ S),card_univ] at *
  omega

noncomputable def protect (S:Finset V) (hdom:Dom G S) (x:V) : V :=
  if h:x∉S then Classical.choose ((hdom x).resolve_left h) else x

theorem protect_mem (S:Finset V) (hdom:Dom G S) {x:V} (hx:x∉S) :
    protect G S hdom x∈S := by
  rw [protect,dite_eq_left hx]
  exact (Classical.choose_spec ((hdom x).resolve_left hx)).1

theorem protect_adj (S:Finset V) (hdom:Dom G S) {x:V} (hx:x∉S) :
    G.Adj x (protect G S hdom x) := by
  rw [protect,dite_eq_left hx]
  exact (Classical.choose_spec ((hdom x).resolve_left hx)).2

noncomputable def kept (S:Finset V) (hdom:Dom G S) : Finset V :=
  (shared G S).image (protect G S hdom)

noncomputable def eligible (S:Finset V) (hdom:Dom G S) : Finset V :=
  minGood G S\kept G S hdom

theorem eligible_bound (S:Finset V) (hdom:Dom G S) :
    (minGood G S).card≤(eligible G S hdom).card+(shared G S).card := by
  have hp:(kept G S hdom).card≤(shared G S).card:=card_image_le
  have hi:((kept G S hdom)∩minGood G S).card≤(kept G S hdom).card:=
    card_le_card inter_subset_left
  have hg:((kept G S hdom)∩minGood G S).card≤(minGood G S).card:=
    card_le_card inter_subset_right
  rw [eligible,card_sdiff]
  omega

noncomputable def swap (S:Finset V) (d:V) : V :=
  if h:(priv G S d).Nonempty then Classical.choose (Finset.nonempty_def.mp h) else d

theorem swap_mem (S:Finset V) {d:V} (hp:(priv G S d).Nonempty) :
    swap G S d∈priv G S d := by
  rw [swap,dite_eq_left hp]
  exact Classical.choose_spec (Finset.nonempty_def.mp hp)

theorem swap_inj (S:Finset V) (hp:∀ d∈S,(priv G S d).Nonempty) :
    Set.InjOn (swap G S) ↑S := by
  intro a ha b hb he
  change a∈S at ha
  change b∈S at hb
  have hpa:=swap_mem G S (hp a ha)
  have hpb:=swap_mem G S (hp b hb)
  rw [he] at hpa
  exact ((mem_priv G).mp hpb).2.2 a ha ((mem_priv G).mp hpa).2.1

noncomputable def swappedSet (S X:Finset V) : Finset V := (S\X) ∪ X.image (swap G S)

theorem swap_outside (S X:Finset V) (hp:∀ d∈S,(priv G S d).Nonempty) (hX:X⊆S) :
    Disjoint S (X.image (swap G S)) := by
  rw [disjoint_left]
  intro x hx hxi
  obtain ⟨d,hd,rfl⟩:=mem_image.mp hxi
  exact ((mem_priv G).mp (swap_mem G S (hp d (hX hd)))).1 hx

theorem swappedSet_card (S X:Finset V) (hp:∀ d∈S,(priv G S d).Nonempty) (hX:X⊆S) :
    (swappedSet G S X).card=S.card := by
  classical
  have hdisj:=Disjoint.mono_left (sdiff_subset : S\X⊆S) (swap_outside G S X hp hX)
  have hinj:Set.InjOn (swap G S) ↑X:=fun a ha b hb he=>swap_inj G S hp (hX ha) (hX hb) he
  rw [swappedSet,card_union_of_disjoint hdisj,card_image_iff.mpr hinj,
    card_sdiff_of_subset hX,Nat.sub_add_cancel (card_le_card hX)]

theorem eligible_subset (S:Finset V) (hdom:Dom G S) : eligible G S hdom⊆S :=
  fun _d hd=>(mem_filter.mp (mem_sdiff.mp hd).1).1

theorem swappedSet_dom (S X:Finset V) (hdom:Dom G S)
    (hp:∀ d∈S,(priv G S d).Nonempty) (hX:X⊆eligible G S hdom) :
    Dom G (swappedSet G S X) := by
  classical
  have hXS:X⊆S:=hX.trans (eligible_subset G S hdom)
  intro v
  by_cases hv:v∈S
  · by_cases hvX:v∈X
    · exact Or.inr ⟨swap G S v,mem_union_right _ (mem_image.mpr ⟨v,hvX,rfl⟩),
        ((mem_priv G).mp (swap_mem G S (hp v hv))).2.1.symm⟩
    · exact Or.inl (mem_union_left _ (mem_sdiff.mpr ⟨hv,hvX⟩))
  · by_cases hvp:v∈privateAll G S
    · obtain ⟨d,hd,hpriv⟩:=mem_biUnion.mp hvp
      by_cases hdX:d∈X
      · have hgood:= (mem_sdiff.mp (hX hdX)).1
        have hpc: (priv G S d).card=1:=(mem_filter.mp hgood).2
        obtain ⟨w,hw⟩:=card_eq_one.mp hpc
        have h1:v=w:=mem_singleton.mp (hw▸hpriv)
        have h2:swap G S d=w:=mem_singleton.mp (hw▸swap_mem G S (hp d hd))
        exact Or.inl (mem_union_right _ (mem_image.mpr ⟨d,hdX,h2.trans h1.symm⟩))
      · exact Or.inr ⟨d,mem_union_left _ (mem_sdiff.mpr ⟨hd,hdX⟩),
          ((mem_priv G).mp hpriv).2.1⟩
    · have hs:v∈shared G S:=mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hv⟩,hvp⟩
      have hpr:protect G S hdom v∈kept G S hdom:=mem_image.mpr ⟨v,hs,rfl⟩
      have hnot:protect G S hdom v∉X:=fun h=>(mem_sdiff.mp (hX h)).2 hpr
      exact Or.inr ⟨protect G S hdom v,mem_union_left _ (mem_sdiff.mpr ⟨protect_mem G S hdom hv,hnot⟩),
        protect_adj G S hdom hv⟩

theorem swappedSet_inj (S:Finset V) (hp:∀ d∈S,(priv G S d).Nonempty) :
    Set.InjOn (swappedSet G S) {X:Finset V|X⊆S} := by
  intro X hX Y hY he
  change X⊆S at hX
  change Y⊆S at hY
  have recover (Z:Finset V) (hZ:Z⊆S) : S\(swappedSet G S Z)=Z := by
    have hdisj:=swap_outside G S Z hp hZ
    ext d
    simp only [swappedSet,mem_sdiff,mem_union,not_or]
    constructor
    · rintro ⟨hd,hn,_⟩
      by_contra hdn
      exact hn ⟨hd,hdn⟩
    · intro hd
      exact ⟨hZ hd,fun h=>h.2 hd,fun h=>(disjoint_left.mp hdisj) (hZ hd) h⟩
  rw [←recover X hX,←recover Y hY,he]

theorem min_dom_lower (hI:NoIsolates G) (gamma:ℕ)
    (hmin:∀ S:Finset V,Dom G S → gamma≤S.card)
    (hExists:∃ S:Finset V,Dom G S∧S.card=gamma) :
    d G gamma * 2^(Fintype.card V) ≥ 2^(3*gamma) := by
  classical
  obtain ⟨S,hdom,hcard,hpriv⟩:=exists_private_min_dom G hI gamma hmin hExists
  let E:=eligible G S hdom
  have h1:=private_good_bound G S hpriv
  have h2:=shared_card G S
  have h3:=eligible_bound G S hdom
  have hbound:3*gamma≤Fintype.card V+E.card:=by
    change (minGood G S).card≤E.card+(shared G S).card at h3
    omega
  have hcnt:E.powerset.card≤d G gamma := by
    unfold d
    apply card_le_card_of_injOn (swappedSet G S)
    · intro X hX
      have hx:X⊆E:=mem_powerset.mp hX
      exact mem_filter.mpr ⟨(mem_domSets G).mpr (swappedSet_dom G S X hdom hpriv hx),
        (swappedSet_card G S X hpriv (hx.trans (eligible_subset G S hdom))).trans hcard⟩
    · intro X hX Y hY he
      exact swappedSet_inj G S hpriv ((mem_powerset.mp hX).trans (eligible_subset G S hdom))
        ((mem_powerset.mp hY).trans (eligible_subset G S hdom)) he
  rw [card_powerset] at hcnt
  calc
    2^(3*gamma) ≤ 2^(Fintype.card V+E.card) := Nat.pow_le_pow_right (by decide) hbound
    _ = 2^E.card*2^(Fintype.card V) := by rw [pow_add,mul_comm]
    _ ≤ _ := Nat.mul_le_mul_right _ hcnt

#print axioms min_dom_lower
end Oboudi
