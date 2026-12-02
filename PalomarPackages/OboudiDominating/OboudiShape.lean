module

public import OboudiComponents

@[expose] public section

namespace Oboudi
open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
variable {V:Type*} [hF : Fintype V] [hE : DecidableEq V] (G:SimpleGraph V) [hA : DecidableRel G.Adj]

def Isolated (v:V) : Prop := ∀ w:V,¬G.Adj v w
instance decidableIsolated (v:V) : Decidable (Isolated G v) := by unfold Isolated; infer_instance
def LocalSunlike : Prop := ∀ v:V, Isolated G v ∨ Leaf G v ∨
 (pendants G v).card=1 ∨ (pendants G v).card=2

section Component
variable (C:G.ConnectedComponent) [Fintype ↑C.supp] [DecidableRel (G.induce C.supp).Adj]

theorem leaf_component_iff (x:↑C.supp) :
 Leaf (G.induce C.supp) x ↔ Leaf G x.val := by
 constructor
 · rintro ⟨y,hy,huniq⟩
   refine ⟨y.val,hy,?_⟩
   intro z hz
   have hzC:z∈C.supp := (C.mem_supp_congr_adj hz).mp x.property
   exact congrArg Subtype.val (huniq ⟨z,hzC⟩ hz)
 · rintro ⟨y,hy,huniq⟩
   have hyC:y∈C.supp := (C.mem_supp_congr_adj hy).mp x.property
   exact ⟨⟨y,hyC⟩,hy,fun z hz=>Subtype.ext (huniq z.val hz)⟩

theorem pendants_component_card (x:↑C.supp) :
 (pendants (G.induce C.supp) x).card=(pendants G x.val).card := by
 have he : (pendants (G.induce C.supp) x).map (Function.Embedding.subtype _) = pendants G x.val := by
   ext y
   constructor
   · intro hy
     obtain ⟨z,hz,rfl⟩ := mem_map.mp hy
     have ⟨hL,ha⟩ := (mem_pendants (G.induce C.supp)).mp hz
     exact (mem_pendants G).mpr ⟨(leaf_component_iff G C z).mp hL,ha⟩
   · intro hy
     have ⟨hL,ha⟩ := (mem_pendants G).mp hy
     have hyC := (C.mem_supp_congr_adj ha).mp x.property
     exact mem_map.mpr ⟨⟨y,hyC⟩,(mem_pendants _).mpr ⟨(leaf_component_iff G C _).mpr hL,ha⟩,rfl⟩
 rw [←he,card_map]

theorem component_large_of_nonleaf (x:↑C.supp) (hI:¬Isolated G x.val) (hL:¬Leaf G x.val) :
 3≤Fintype.card ↑C.supp := by
 have h : ∃ y,G.Adj x.val y := by by_contra hh; push Not at hh; exact hI hh
 obtain ⟨y,hy⟩:=h
 have h' : ∃ z,G.Adj x.val z ∧ z≠y := by
   by_contra hh
   push Not at hh
   exact hL ⟨y,hy,hh⟩
 obtain ⟨z,hz,hzy⟩:=h'
 let y' : ↑C.supp := ⟨y,(C.mem_supp_congr_adj hy).mp x.property⟩
 let z' : ↑C.supp := ⟨z,(C.mem_supp_congr_adj hz).mp x.property⟩
 have hxy:x≠y' := by intro he; exact (G.ne_of_adj hy) (congrArg Subtype.val he)
 have hxz:x≠z' := by intro he; exact (G.ne_of_adj hz) (congrArg Subtype.val he)
 have hyz:y'≠z' := by intro he; exact hzy (congrArg Subtype.val he.symm)
 have hc : ({x,y',z'}:Finset ↑C.supp).card=3 := by simp [hxy,hxz,hyz]
 have hle := Finset.card_le_univ ({x,y',z'}:Finset ↑C.supp)
 omega
end Component

theorem component_local_to_global
 (hLocal:∀ (C:G.ConnectedComponent) [hF:Fintype ↑C.supp] [hD:DecidableRel (G.induce C.supp).Adj],
   3≤Fintype.card ↑C.supp→∀ x∈nonleafSet (G.induce C.supp),
   (pendants (G.induce C.supp) x).card=1 ∨ (pendants (G.induce C.supp) x).card=2) :
 LocalSunlike G := by
 classical
 intro v
 by_cases hi:Isolated G v
 · exact Or.inl hi
 by_cases hl:Leaf G v
 · exact Or.inr (Or.inl hl)
 let C:=G.connectedComponentMk v
 let x:↑C.supp := ⟨v,by simp [C,SimpleGraph.ConnectedComponent.mem_supp_iff]⟩
 letI : Fintype ↑C.supp := Fintype.ofFinite _
 have hn := component_large_of_nonleaf G C x hi hl
 have hx: x∈nonleafSet (G.induce C.supp) := (mem_nonleafSet _).mpr (fun h=>hl ((leaf_component_iff G C x).mp h))
 have h:=hLocal C hn x hx
 rw [pendants_component_card G C x] at h
 exact Or.inr (Or.inr h)

def Attached (B I:Finset V) (b:V) : Finset V :=
 (Finset.univ\(B∪I)).filter (G.Adj b)

def Sunlike : Prop :=
 ∃ B I:Finset V, Disjoint B I ∧
 (∀ i∈I, Isolated G i) ∧
 (∀ l∈(Finset.univ\(B∪I)), ∃ b∈B,G.Adj l b ∧ ∀ w,G.Adj l w→w=b) ∧
 (∀ b∈B,(Attached G B I b).card=1 ∨ (Attached G B I b).card=2)

theorem leaf_not_isolated {v:V} (h:Leaf G v) : ¬Isolated G v := by
 intro hI
 exact hI _ (owner_adj G h)

theorem leaf_owner_fixed {v:V} (h:Leaf G v) (hO:Leaf G (owner G v)) :
 owner G (owner G v)=v := by
 rw [owner_leaf G hO]
 exact (leafOwner_unique G _ hO (G.adj_symm (owner_adj G h))).symm

def BasePred (e:V≃Fin (Fintype.card V)) (x:V) : Prop :=
 (¬Leaf G x ∧ ¬Isolated G x) ∨
 (Leaf G x ∧ Leaf G (owner G x) ∧ e x<e (owner G x))

theorem base_not_iso (e:V≃Fin (Fintype.card V)) {x:V} (h:BasePred G e x) :
 ¬Isolated G x := by
 rcases h with h|h
 · exact h.2
 · exact leaf_not_isolated G h.1

theorem base_owner_mem (e:V≃Fin (Fintype.card V)) {l:V}
 (hL:Leaf G l) (hn:¬BasePred G e l) : BasePred G e (owner G l) := by
 by_cases hO:Leaf G (owner G l)
 · have hne : owner G l≠l := (G.ne_of_adj (owner_adj G hL)).symm
   have hneE : e (owner G l)≠e l := fun h=>hne (e.injective h)
   have hlt : ¬ e l<e (owner G l) := fun h=>hn (Or.inr ⟨hL,hO,h⟩)
   have hh : e (owner G l)<e l := lt_of_le_of_ne (le_of_not_gt hlt) hneE
   exact Or.inr ⟨hO,by rw [leaf_owner_fixed G hL hO]; exact hL,
     by rw [leaf_owner_fixed G hL hO]; exact hh⟩
 · exact Or.inl ⟨hO,fun hI=>hI l (G.adj_symm (owner_adj G hL))⟩

theorem no_base_leaf_neighbor (e:V≃Fin (Fintype.card V)) {b l:V}
 (hb:¬Leaf G b) (hl:Leaf G l) (ha:G.Adj b l) : ¬BasePred G e l := by
 intro h
 rcases h with h|h
 · exact h.1 hl
 · have hO : owner G l=b := by rw [owner_leaf G hl]; exact (leafOwner_unique G l hl (G.adj_symm ha)).symm
   exact hb (hO ▸ h.2.1)

theorem local_to_sunlike (hLocal:LocalSunlike G) : Sunlike G := by
 classical
 let e := Fintype.equivFin V
 let B := Finset.univ.filter (BasePred G e)
 let I := Finset.univ.filter (Isolated G)
 have hB : ∀ x:V,x∈B↔BasePred G e x := by intro x; simp [B]
 have hI : ∀ x:V,x∈I↔Isolated G x := by intro x; simp [I]
 have hOut : ∀ l:V,l∈(Finset.univ\(B∪I)) ↔ ¬BasePred G e l ∧ ¬Isolated G l := by
   intro l; simp [hB,hI]
 have houtLeaf : ∀ l∈(Finset.univ\(B∪I)),Leaf G l := by
   intro l hl
   have hh := (hOut l).mp hl
   by_contra hL
   exact hh.1 (Or.inl ⟨hL,hh.2⟩)
 refine ⟨B,I,?_,?_,?_,?_⟩
 · rw [Finset.disjoint_left]
   intro x hx hix
   exact base_not_iso G e ((hB x).mp hx) ((hI x).mp hix)
 · exact fun i hi=>(hI i).mp hi
 · intro l hl
   have hL:=houtLeaf l hl
   have hN:¬BasePred G e l:=((hOut l).mp hl).1
   refine ⟨owner G l,(hB _).mpr (base_owner_mem G e hL hN),owner_adj G hL,?_⟩
   intro w hw
   rw [owner_leaf G hL]
   exact leafOwner_unique G l hL hw
 · intro b hb
   have hbP := (hB b).mp hb
   rcases hbP with h|h
   · have he:Attached G B I b=pendants G b := by
       ext l
       simp only [Attached,mem_filter,mem_pendants]
       constructor
       · rintro ⟨hl,ha⟩
         exact ⟨houtLeaf l hl,ha⟩
       · rintro ⟨hl,ha⟩
         exact ⟨(hOut l).mpr ⟨no_base_leaf_neighbor G e h.1 hl ha,leaf_not_isolated G hl⟩,ha⟩
     rw [he]
     rcases hLocal b with hI|hL|hP
     · exact False.elim (h.2 hI)
     · exact False.elim (h.1 hL)
     · exact hP
   · let l:=owner G b
     have hL:Leaf G l:=h.2.1
     have hLt:e b<e l:=h.2.2
     have hN:¬BasePred G e l := by
       intro hh
       rcases hh with hh|hh
       · exact hh.1 hL
       · have h' := hh.2.2
         change e l<e (owner G l) at h'
         rw [show owner G l=b from leaf_owner_fixed G h.1 hL] at h'
         exact (not_lt_of_ge hLt.le) h'
     have hOutL : l∈(Finset.univ\(B∪I)) := (hOut l).mpr ⟨hN,leaf_not_isolated G hL⟩
     have ha:G.Adj b l := owner_adj G h.1
     have he:Attached G B I b={l} := by
       ext z
       simp only [Attached,mem_filter,mem_singleton]
       constructor
       · rintro ⟨hz,haz⟩
         exact (leafOwner_unique G b h.1 haz).trans (owner_leaf G h.1).symm
       · intro hz; subst z; exact ⟨hOutL,ha⟩
     rw [he]
     exact Or.inl (Finset.card_singleton l)
end Oboudi
#print axioms Oboudi.local_to_sunlike
#print axioms Oboudi.component_local_to_global
