import UniformGeneratingMomentsWF
import GeoSwapWF
import Mathlib.Data.Finset.Powerset
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
namespace FranklWeighted
variable {V:Type} [Fintype V] [DecidableEq V]
variable (F:Finset (Finset V)) {m:ℕ}

def tupleSize (a:Fin m→↥F):ℕ := ∑ j,(a j).val.card

def sizeLayer (m k:ℕ) : Finset (Fin m→↥F) :=
  Finset.univ.filter (fun a=>tupleSize F a=k)

def generatedTuples (L:Finset (Fin m→↥F)) : Finset (Fin m→↥F) := by
  classical
  exact Finset.univ.filter (fun a=>∃ S:Finset (Fin m→↥F),
    S⊆L ∧ S.Nonempty ∧ ∀ j,(a j).val=S.biUnion (fun g=>(g j).val))

theorem layer_subset_generated (L:Finset (Fin m→↥F)) : L⊆generatedTuples F L := by
  classical
  intro a ha
  apply Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
  exact ⟨{a},Finset.singleton_subset_iff.mpr ha,Finset.singleton_nonempty _,by simp⟩

def actualGenerated (L:Finset (Fin m→↥F)) : Finset (Finset (Fin m×V)) :=
  (generatedTuples F L).map (flatEmb F m)

def actualGenerators (L:Finset (Fin m→↥F)) : Finset (Finset (Fin m×V)) :=
  L.map (flatEmb F m)

theorem flat_card_tuple (a:Fin m→↥F): (flat F m a).card=tupleSize F a := by
  rw [flat,Finset.card_filter,←Finset.univ_product_univ,Finset.sum_product]
  unfold tupleSize
  apply Finset.sum_congr rfl
  intro j _
  have he : (Finset.univ : Finset V).filter (fun x=>x∈(a j).val)=(a j).val := by ext x; simp
  rw [←Finset.card_filter,he]

/-- Exact membership in the generated family: a nonempty subfamily of
the equicardinal actual generators, joined by set union. -/
theorem actualGenerated_spec (hF:UnionClosed F) (L:Finset (Fin m→↥F)) (A:Finset (Fin m×V)) :
    A∈actualGenerated F L ↔ ∃ S:Finset (Finset (Fin m×V)),
      S⊆actualGenerators F L ∧ S.Nonempty ∧ S.biUnion id=A := by
  classical
  unfold actualGenerated
  constructor
  · intro h
    obtain ⟨a,ha,rfl⟩:=Finset.mem_map.mp h
    obtain ⟨S,hS,hne,he⟩:=(Finset.mem_filter.mp ha).2
    refine ⟨S.map (flatEmb F m),Finset.map_subset_map.mpr hS,hne.map,?_⟩
    change _=flat F m a
    ext x
    obtain ⟨j,v⟩:=x
    simp only [Finset.mem_biUnion,Finset.mem_map,mem_flat,id_eq]
    constructor
    · rintro ⟨_,⟨b,hb,rfl⟩,hx⟩
      rw [he j]
      exact Finset.mem_biUnion.mpr ⟨b,hb,(mem_flat b (j,v)).mp hx⟩
    · intro hx
      rw [he j] at hx
      obtain ⟨b,hb,hx⟩:=Finset.mem_biUnion.mp hx
      exact ⟨flat F m b,⟨b,hb,rfl⟩,(mem_flat b (j,v)).mpr hx⟩
  · rintro ⟨S,hS,hne,rfl⟩
    let T:=L.filter (fun a=>flat F m a∈S)
    have ht:T.map (flatEmb F m)=S := by
      ext B
      constructor
      · rintro h
        obtain ⟨a,ha,rfl⟩:=Finset.mem_map.mp h
        exact (Finset.mem_filter.mp ha).2
      · intro hB
        obtain ⟨a,ha,rfl⟩:=Finset.mem_map.mp (hS hB)
        exact Finset.mem_map.mpr ⟨a,Finset.mem_filter.mpr ⟨ha,hB⟩,rfl⟩
    have hT:T.Nonempty := by
      obtain ⟨B,hB⟩:=hne
      rw [←ht] at hB
      obtain ⟨a,ha,_⟩:=Finset.mem_map.mp hB
      exact ⟨a,ha⟩
    let a (j:Fin m):↥F := ⟨T.biUnion (fun b=>(b j).val),
      FranklGeo.uc_biUnion F hF T hT _ (fun b _=>(b j).prop)⟩
    refine Finset.mem_map.mpr ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨T,Finset.filter_subset _ _,hT,fun _=>rfl⟩⟩,?_⟩
    change flat F m a=S.biUnion id
    rw [←ht]
    ext x
    obtain ⟨j,v⟩:=x
    simp only [mem_flat,a,Finset.mem_biUnion,Finset.mem_map,id_eq]
    constructor
    · rintro ⟨b,hb,hx⟩
      exact ⟨flat F m b,⟨b,hb,rfl⟩,(mem_flat b (j,v)).mpr hx⟩
    · rintro ⟨_,⟨b,hb,rfl⟩,hx⟩
      exact ⟨b,hb,(mem_flat b (j,v)).mp hx⟩

theorem actualGenerated_uc (hF:UnionClosed F) (L:Finset (Fin m→↥F)) :
    UnionClosed (actualGenerated F L) := by
  classical
  intro A hA B hB
  obtain ⟨S,hS,hs,rfl⟩:=(actualGenerated_spec F hF L A).mp hA
  obtain ⟨T,hT,ht,rfl⟩:=(actualGenerated_spec F hF L B).mp hB
  apply (actualGenerated_spec F hF L _).mpr
  refine ⟨S∪T,Finset.union_subset hS hT,Finset.Nonempty.mono Finset.subset_union_left hs,?_⟩
  ext x
  simp only [Finset.mem_biUnion,Finset.mem_union,id_eq]
  constructor
  · rintro ⟨a,ha,hx⟩
    exact ha.elim (fun h=>Or.inl ⟨a,h,hx⟩) (fun h=>Or.inr ⟨a,h,hx⟩)
  · rintro (⟨a,ha,hx⟩|⟨a,ha,hx⟩)
    · exact ⟨a,Or.inl ha,hx⟩
    · exact ⟨a,Or.inr ha,hx⟩

theorem perm_size (σ:Equiv.Perm (Fin m)) (a:Fin m→↥F):
    tupleSize F (a∘σ)=tupleSize F a := by
  unfold tupleSize
  change (∑ j:Fin m,(a (σ j)).val.card)=∑ j:Fin m,(a j).val.card
  exact Equiv.sum_comp σ (fun j=>(a j).val.card)

theorem generated_perm (σ:Equiv.Perm (Fin m)) (a:Fin m→↥F) (k:ℕ) :
    a∈generatedTuples F (sizeLayer F m k) ↔
      (a∘σ)∈generatedTuples F (sizeLayer F m k) := by
  classical
  have hf (σ:Equiv.Perm (Fin m)) (a:Fin m→↥F)
      (ha:a∈generatedTuples F (sizeLayer F m k)) :
      (a∘σ)∈generatedTuples F (sizeLayer F m k) := by
    obtain ⟨S,hS,hne,he⟩:=(Finset.mem_filter.mp ha).2
    let T:=S.image (fun b:Fin m→↥F=>b∘σ)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨T,?_,hne.image _,?_⟩⟩
    · intro b hb
      obtain ⟨g,hg,rfl⟩:=Finset.mem_image.mp hb
      have hh:tupleSize F g=k := (Finset.mem_filter.mp (hS hg)).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rwa [perm_size]⟩
    · intro j
      rw [Function.comp_apply,he (σ j)]
      ext x
      simp only [T,Finset.mem_biUnion,Finset.mem_image]
      constructor
      · rintro ⟨b,hb,hx⟩
        exact ⟨b∘σ,⟨b,hb,rfl⟩,hx⟩
      · rintro ⟨b,⟨g,hg,rfl⟩,hx⟩
        exact ⟨g,hg,hx⟩
  constructor
  · exact hf σ a
  · intro ha
    have h:=hf σ.symm (a∘σ) ha
    have he:(a∘σ)∘σ.symm=a := by funext j; simp
    rwa [he] at h

theorem generated_perm_sum (k:ℕ) (f:↥F→ℝ) (j l:Fin m) :
    ∑ a∈generatedTuples F (sizeLayer F m k),f (a j) =
      ∑ a∈generatedTuples F (sizeLayer F m k),f (a l) := by
  classical
  let G:=generatedTuples F (sizeLayer F m k)
  let e:=Equiv.swap j l
  let E:=Equiv.arrowCongr e (Equiv.refl ↥F)
  have hg : G=Finset.univ.filter (fun a=>a∈G) := by ext a; simp
  change (∑ a∈G,f (a j))=(∑ a∈G,f (a l))
  rw [hg,Finset.sum_filter,Finset.sum_filter]
  apply Fintype.sum_equiv E
  intro a
  change (if a∈G then f (a j) else 0)=(if (a∘e.symm)∈G then f (a (e.symm l)) else 0)
  have he : a∈G ↔ (a∘e.symm)∈G := generated_perm F e.symm a k
  by_cases ha:a∈G
  · have hb: (a∘e.symm)∈G := he.mp ha
    simp only [ha,hb,ite_true]
    simp [e]
  · have hb: (a∘e.symm)∉G := fun h=>ha (he.mpr h)
    simp [ha,hb]

theorem generated_sum_total (k:ℕ) (f:↥F→ℝ) (j:Fin m) :
    ∑ a∈generatedTuples F (sizeLayer F m k),total f a =
      (m:ℝ)*∑ a∈generatedTuples F (sizeLayer F m k),f (a j) := by
  classical
  unfold total
  rw [Finset.sum_comm]
  calc
    _ = ∑ _l:Fin m,∑ a∈generatedTuples F (sizeLayer F m k),f (a j) :=
      Finset.sum_congr rfl (fun l _=>generated_perm_sum F k f l j)
    _ = _ := by simp

theorem generated_noEmpty (k:ℕ) (hk:0<k) :
    ∅∉actualGenerated F (sizeLayer F m k) := by
  classical
  intro h
  obtain ⟨a,ha,he⟩:=Finset.mem_map.mp h
  obtain ⟨S,hS,hne,hj⟩:=(Finset.mem_filter.mp ha).2
  obtain ⟨b,hb⟩:=hne
  have hzero : flat F m b=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨j,v⟩:=x
    have hm: (j,v)∈flat F m a := (mem_flat a (j,v)).mpr (by rw [hj j]; exact Finset.mem_biUnion.mpr ⟨b,hb,(mem_flat b (j,v)).mp hx⟩)
    have hh:flat F m a=∅ := he
    rw [hh] at hm
    exact Finset.notMem_empty _ hm
  have hb':tupleSize F b=k:=(Finset.mem_filter.mp (hS hb)).2
  rw [←flat_card_tuple F b,hzero,Finset.card_empty] at hb'
  omega

#print axioms actualGenerated_spec
#print axioms generated_perm_sum
#print axioms actualGenerated_uc
end FranklWeighted
