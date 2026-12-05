module
public import ESWeakP7Random
public import ESWeakP7Bands
public import ESWeakP7AnticoncentrationFamily

@[expose] public section
noncomputable section
namespace ErdosSos1986.P7
open Finset
open scoped Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000

/-- Any two actual weighted majority subsets have enough common
weight to exceed every actual independent set. -/
lemma good_weight_family {m:ℕ} {G:Finset (Finset (Vertex m))}
    (hG:Good m G) :
    WeakOK G (weightedFamily m (weightAllowance m)) := by
  classical
  intro S hS T hT _
  have hs:2*weightSum S>weightSum (univ:Finset (Vertex m))+weightAllowance m:=(mem_filter.mp hS).2
  have ht:2*weightSum T>weightSum (univ:Finset (Vertex m))+weightAllowance m:=(mem_filter.mp hT).2
  have he:weightSum (S∪T)+weightSum (S∩T)=weightSum S+weightSum T:=by
    unfold weightSum
    exact sum_union_inter
  have hle:weightSum (S∪T)≤weightSum (univ:Finset (Vertex m)):=weightSum_mono (subset_univ _)
  by_contra! hn
  have hi:Independent G (S∩T):=by intro E hE hsub;exact hn E hE hsub
  have hh:=good_weight_bound hG hi
  linarith

lemma map_family_injective {α β:Type*} [DecidableEq α] [DecidableEq β] (e:α≃β):
    Function.Injective (fun S:Finset α=>S.map e.toEmbedding):=Finset.map_injective _

lemma map_subset_iff {α β:Type*} [DecidableEq α] [DecidableEq β]
    (e:α≃β){A B:Finset α}:A.map e.toEmbedding⊆B.map e.toEmbedding↔A⊆B:=by
  constructor
  · intro h a ha
    obtain ⟨b,hb,he⟩:=mem_map.mp (h (mem_map.mpr ⟨a,ha,rfl⟩))
    exact e.injective he ▸ hb
  · intro h b hb
    obtain ⟨a,ha,rfl⟩:=mem_map.mp hb
    exact mem_map.mpr ⟨a,h ha,rfl⟩

lemma map_inter_eq {α β:Type*} [DecidableEq α] [DecidableEq β]
    (e:α≃β)(A B:Finset α):
    (A∩B).map e.toEmbedding=A.map e.toEmbedding∩B.map e.toEmbedding:=by
  ext a
  constructor
  · intro ha
    obtain ⟨b,hb,rfl⟩:=mem_map.mp ha
    exact mem_inter.mpr ⟨mem_map.mpr ⟨b,(mem_inter.mp hb).1,rfl⟩,
      mem_map.mpr ⟨b,(mem_inter.mp hb).2,rfl⟩⟩
  · intro ha
    obtain ⟨b,hb,hb'⟩:=mem_map.mp (mem_inter.mp ha).1
    obtain ⟨c,hc,hc'⟩:=mem_map.mp (mem_inter.mp ha).2
    have hbc:b=c:=e.injective (hb'.trans hc'.symm)
    subst c
    exact mem_map.mpr ⟨b,mem_inter.mpr ⟨hb,hc⟩,hb'⟩

lemma map_back_eq {α β:Type*} [DecidableEq α] [DecidableEq β]
    (e:α≃β)(S:Finset β):(S.map e.symm.toEmbedding).map e.toEmbedding=S:=by
  ext b
  constructor
  · intro hb
    obtain ⟨a,ha,rfl⟩:=mem_map.mp hb
    obtain ⟨z,hz,he⟩:=mem_map.mp ha
    have hz':e.symm z=a:=he
    change e a ∈ S
    rw [←hz',e.apply_symm_apply]
    exact hz
  · intro hb
    exact mem_map.mpr ⟨e.symm b,mem_map.mpr ⟨b,hb,rfl⟩,e.apply_symm_apply b⟩

/-- Actual relabeling preserves every relevant predicate, including
all induced subsets in the hereditary condition. -/
lemma relabel_good {α β:Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e:α≃β)(C:ℕ){G F:Finset (Finset α)}
    (hU:Uniform 2 G)(hh:HeredSqrt C G)(hF:WeakOK G F):
    let G':=G.image (fun S=>S.map e.toEmbedding)
    let F':=F.image (fun S=>S.map e.toEmbedding)
    Uniform 2 G' ∧ HeredSqrt C G' ∧ WeakOK G' F' ∧ F'.card=F.card := by
  classical
  dsimp
  constructor
  · intro E hE
    obtain ⟨D,hD,rfl⟩:=mem_image.mp hE
    rw [card_map,hU D hD]
  constructor
  · intro S
    let A:=S.map e.symm.toEmbedding
    obtain ⟨I,hI,hInd,hIc⟩:=hh A
    refine ⟨I.map e.toEmbedding,?_,?_,?_⟩
    · rw [←map_back_eq e S]
      exact (map_subset_iff e).mpr hI
    · intro D hD hsub
      obtain ⟨E,hE,rfl⟩:=mem_image.mp hD
      exact hInd E hE ((map_subset_iff e).mp hsub)
    · simpa [A] using hIc
  constructor
  · intro S hS T hT hne
    obtain ⟨A,hA,rfl⟩:=mem_image.mp hS
    obtain ⟨B,hB,rfl⟩:=mem_image.mp hT
    have hn:A≠B:=fun h=>hne (congrArg (fun S=>S.map e.toEmbedding) h)
    obtain ⟨E,hE,hsub⟩:=hF A hA B hB hn
    refine ⟨E.map e.toEmbedding,mem_image_of_mem _ hE,?_⟩
    rw [←map_inter_eq e A B]
    exact (map_subset_iff e).mpr hsub
  · exact card_image_of_injective _ (map_family_injective e)

lemma vertex_card_ge_levels (m:ℕ):m≤Fintype.card (Vertex m):=by
  let f : Fin m → Vertex m := fun i=>⟨i,⟨0,by positivity⟩⟩
  have h:Function.Injective f:=fun i j he=>congrArg Sigma.fst he
  simpa using Fintype.card_le_of_injective f h

/-- Erdős–Sós (1986), Problem 7: the proposed uniform gap below half
is false, even under a single hereditary square-root bound at every
induced subset size. This statement uses the actual graph and weak
intersection, not a proxy weighted-family condition. -/
theorem problem7_hereditary_sqrt_false : P7CounterexampleStatement := by
  classical
  refine ⟨heredConstant,by unfold heredConstant;positivity,?_⟩
  intro t ht
  obtain ⟨m,hm,hlarge⟩:=weighted_family_large t ht
  obtain ⟨G,hG⟩:=exists_good m
  let F:=weightedFamily m (weightAllowance m)
  let n:=Fintype.card (Vertex m)
  let e:Vertex m≃Fin n:=Fintype.equivFin _
  let G':=G.image (fun S=>S.map e.toEmbedding)
  let F':=F.image (fun S=>S.map e.toEmbedding)
  have hr:=relabel_good e heredConstant hG.1 (good_hereditary hG) (good_weight_family hG)
  change Uniform 2 G' ∧ HeredSqrt heredConstant G' ∧ WeakOK G' F' ∧ F'.card=F.card at hr
  have hall:weightAllowance m=512*((Nat.log2 (firstLevel+m):ℚ)+1):=by unfold weightAllowance;push_cast;ring
  have hFlarge:t*2^n≤2*t*F.card+2^n:=by
    change t*2^n≤2*t*(weightedFamily m (weightAllowance m)).card+2^n
    rw [hall]
    exact hlarge
  refine ⟨n,hm.trans (vertex_card_ge_levels m),G',F',hr.1,hr.2.1,hr.2.2.1,?_⟩
  rw [hr.2.2.2]
  exact hFlarge

end ErdosSos1986.P7
#print axioms ErdosSos1986.P7.problem7_hereditary_sqrt_false
