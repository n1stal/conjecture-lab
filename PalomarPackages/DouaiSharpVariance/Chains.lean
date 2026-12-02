module
public import FlagValue
public import Mathlib.LinearAlgebra.Dimension.Finite

@[expose] public section
namespace DouaiBarycentric
open DouaiStellar DouaiStar Finset
variable {D:Type*}

-- Ambient cone is a single finite ray set.
def FaceChain (T:Finset (Finset (LV D))) (s:Finset (LV D)) : Prop :=
  (∀ f∈T,IsFaceOf f s ∧ f.Nonempty) ∧
  (∀ f∈T,∀ g∈T,f⊆g ∨ g⊆f)

noncomputable def sortedFaces (T:Finset (Finset (LV D))) : List (Finset (LV D)) :=
  T.toList.mergeSort (fun f g=>decide (g.card≤f.card))

theorem mem_sortedFaces (T:Finset (Finset (LV D))) (f:Finset (LV D)) :
    f∈sortedFaces T ↔ f∈T :=
  (List.mergeSort_perm T.toList _).mem_iff.trans mem_toList

theorem sortedFaces_nodup (T:Finset (Finset (LV D))) : (sortedFaces T).Nodup :=
  (List.mergeSort_perm T.toList _).nodup_iff.mpr T.nodup_toList

theorem sortedFaces_pairwise {T:Finset (Finset (LV D))} {s:Finset (LV D)}
    (h:FaceChain T s) : (sortedFaces T).Pairwise (fun f g=>g⊂f) := by
  have hs : (sortedFaces T).Pairwise (fun f g=>g.card≤f.card) := by
    apply List.Pairwise.imp (fun h=>of_decide_eq_true h)
    apply List.pairwise_mergeSort
    · intro a b c hab hbc
      exact decide_eq_true (le_trans (of_decide_eq_true hbc) (of_decide_eq_true hab))
    · intro a b
      simp only [Bool.or_eq_true,decide_eq_true_eq]
      exact le_total _ _
  have hd : (sortedFaces T).Pairwise (·≠·) := sortedFaces_nodup T
  have hboth := hs.imp₂ (fun a b hle hne=>And.intro hle hne) hd
  apply hboth.imp_of_mem
  intro a b ha hb hle
  have ha' := (mem_sortedFaces T a).mp ha
  have hb' := (mem_sortedFaces T b).mp hb
  rcases h.2 a ha' b hb' with hab|hba
  · have eq := eq_of_subset_of_card_le hab hle.1
    exact (hle.2 eq).elim
  · exact Finset.ssubset_iff_subset_ne.mpr ⟨hba,Ne.symm hle.2⟩

noncomputable def chainFlag (T:Finset (Finset (LV D))) (c:Finset (LV D)→ℝ) :
    List (Finset (LV D)×ℝ) :=
  (sortedFaces T).map (fun f=>(f,c f))

theorem chainFlag_value (T:Finset (Finset (LV D))) (c:Finset (LV D)→ℝ) :
    flagValue (chainFlag T c)=∑ f∈T,c f • castVec (bary f) := by
  classical
  unfold flagValue chainFlag
  rw [List.map_map]
  change ((sortedFaces T).map (fun f=>c f • castVec (bary f))).sum=_
  have hs : (sortedFaces T).toFinset=T := by ext f;simp [mem_sortedFaces]
  rw [←List.sum_toFinset (fun f=>c f • castVec (bary f)) (sortedFaces_nodup T),hs]

theorem chainFlag_face {T:Finset (Finset (LV D))} {s:Finset (LV D)}
    (h:FaceChain T s) (c:Finset (LV D)→ℝ) (hc:∀ f∈T,0≤c f) :
    ∀ p∈chainFlag T c,IsFaceOf p.1 s ∧ p.1.Nonempty ∧ 0≤p.2 := by
  intro p hp
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hp
  have hmem := (mem_sortedFaces T f).mp hf
  exact ⟨(h.1 f hmem).1,(h.1 f hmem).2,hc f hmem⟩

theorem chainFlag_nested {T:Finset (Finset (LV D))} {s:Finset (LV D)}
    (h:FaceChain T s) (c:Finset (LV D)→ℝ) :
    (chainFlag T c).Pairwise (fun p q=>q.1⊂p.1) := by
  unfold chainFlag
  exact List.pairwise_map.mpr (sortedFaces_pairwise h)

theorem mem_positive_chainFlag_iff {T:Finset (Finset (LV D))}
    {c:Finset (LV D)→ℝ} {f:Finset (LV D)} {t:ℝ} :
    (f,t)∈positiveFlag (chainFlag T c) ↔ f∈T ∧ t=c f ∧ 0<t := by
  unfold positiveFlag chainFlag
  simp only [List.mem_filter,List.mem_map,decide_eq_true_eq,Prod.mk.injEq]
  constructor
  · rintro ⟨⟨g,hg,hgf,hgt⟩,ht⟩
    subst g
    exact ⟨(mem_sortedFaces T f).mp hg,hgt.symm,ht⟩
  · rintro ⟨hf,rfl,ht⟩
    exact ⟨⟨f,(mem_sortedFaces T f).mpr hf,rfl,rfl⟩,ht⟩

variable [Fintype D] [DecidableEq D]

/-- Exact coefficient equality for all nonnegative expressions in two
arbitrary face chains of the original fan. -/
theorem GeneralFan.chain_coeff_eq (F:GeneralFan D)
    {T U:Finset (Finset (LV D))} {s z:Finset (LV D)}
    (hs:s∈F.cones) (hz:z∈F.cones)
    (hT:FaceChain T s) (hU:FaceChain U z)
    (c d:Finset (LV D)→ℝ) (hc:∀ f∈T,0≤c f) (hd:∀ f∈U,0≤d f)
    (he:∑ f∈T,c f • castVec (bary f)=∑ f∈U,d f • castVec (bary f)) :
    ∀ f,(if f∈T then c f else 0)=(if f∈U then d f else 0) := by
  classical
  have eq := F.positiveFlag_unique hs hz (chainFlag T c) (chainFlag U d)
    (chainFlag_face hT c hc) (chainFlag_face hU d hd)
    (chainFlag_nested hT c) (chainFlag_nested hU d)
    (by rw [chainFlag_value,chainFlag_value,he])
  intro f
  have forward : ∀ f∈T,0<c f→f∈U ∧ d f=c f := by
    intro f hf hp
    have hm : (f,c f)∈positiveFlag (chainFlag T c) :=
      mem_positive_chainFlag_iff.mpr ⟨hf,rfl,hp⟩
    rw [eq] at hm
    obtain ⟨hU,hd,_⟩ := mem_positive_chainFlag_iff.mp hm
    exact ⟨hU,hd.symm⟩
  have backward : ∀ f∈U,0<d f→f∈T ∧ c f=d f := by
    intro f hf hp
    have hm : (f,d f)∈positiveFlag (chainFlag U d) :=
      mem_positive_chainFlag_iff.mpr ⟨hf,rfl,hp⟩
    rw [←eq] at hm
    obtain ⟨hT,hc,_⟩ := mem_positive_chainFlag_iff.mp hm
    exact ⟨hT,hc.symm⟩
  by_cases hfc:f∈T ∧ 0<c f
  · obtain ⟨hfu,hdf⟩ := forward f hfc.1 hfc.2
    simp [hfc.1,hfu,hdf]
  · by_cases hfd:f∈U ∧ 0<d f
    · obtain ⟨hft,hcf⟩ := backward f hfd.1 hfd.2
      exact (hfc ⟨hft,hcf.symm ▸ hfd.2⟩).elim
    · have h1 : (if f∈T then c f else 0)=0 := by
        split
        · have h := hc f ‹_›
          by_contra hn
          exact hfc ⟨‹_›,lt_of_le_of_ne h (Ne.symm hn)⟩
        · rfl
      have h2 : (if f∈U then d f else 0)=0 := by
        split
        · have h := hd f ‹_›
          by_contra hn
          exact hfd ⟨‹_›,lt_of_le_of_ne h (Ne.symm hn)⟩
        · rfl
      rw [h1,h2]

#print axioms GeneralFan.chain_coeff_eq
end DouaiBarycentric


