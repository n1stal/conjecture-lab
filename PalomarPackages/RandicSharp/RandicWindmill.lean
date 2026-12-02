module
public import CoreSolution
public import RandicAsymScalar
@[expose] public section
open Finset SimpleGraph
namespace AkbariRandic
abbrev WindmillV (s t:ℕ) := Fin (2*s+t)
def low {s t:ℕ} (v:WindmillV s t) : Prop := v.val<2*s
instance {s t:ℕ} (v:WindmillV s t) : Decidable (low v) := inferInstanceAs (Decidable (v.val<2*s))
def windAdj {s t:ℕ} (v w:WindmillV s t) : Prop :=
  v≠w ∧ ((low v∧low w∧v.val/2=w.val/2)∨(low v∧¬low w)∨(¬low v∧low w))
def windmill (s t:ℕ) : SimpleGraph (WindmillV s t) where
  Adj := windAdj
  symm := ⟨by
    intro a b h
    rcases h with ⟨hn,h|h|h⟩
    · exact ⟨Ne.symm hn,Or.inl ⟨h.2.1,h.1,h.2.2.symm⟩⟩
    · exact ⟨Ne.symm hn,Or.inr (Or.inr ⟨h.2,h.1⟩)⟩
    · exact ⟨Ne.symm hn,Or.inr (Or.inl ⟨h.2,h.1⟩)⟩⟩
  loopless := ⟨by intro a h; exact h.1 rfl⟩
instance {s t:ℕ} : DecidableRel (windmill s t).Adj := fun a b=>by
  change Decidable (windAdj a b)
  unfold windAdj
  infer_instance

def lowE (s t:ℕ) : Fin (2*s) ↪ WindmillV s t :=
  ⟨fun i=>⟨i.val,by omega⟩,fun _ _ h=>Fin.ext (congrArg (fun v:WindmillV s t=>v.val) h)⟩
def highE (s t:ℕ) : Fin t ↪ WindmillV s t :=
  ⟨fun i=>⟨2*s+i.val,by omega⟩,fun i j h=>Fin.ext (by have hh:=congrArg Fin.val h; change 2*s+i.val=2*s+j.val at hh; omega)⟩
@[simp] theorem lowE_val (s t:ℕ) (i:Fin (2*s)) : (lowE s t i).val=i.val := rfl
@[simp] theorem highE_val (s t:ℕ) (i:Fin t) : (highE s t i).val=2*s+i.val := rfl
@[simp] theorem low_lowE (s t:ℕ) (i:Fin (2*s)) : low (lowE s t i) := i.isLt
@[simp] theorem not_low_highE (s t:ℕ) (i:Fin t) : ¬low (highE s t i) := by unfold low; simp
theorem mem_lowE {s t:ℕ} (v:WindmillV s t) : v∈(univ.map (lowE s t)) ↔ low v := by
  rw [mem_map]
  constructor
  · rintro ⟨i,_,rfl⟩; exact low_lowE s t i
  · intro h; exact ⟨⟨v.val,h⟩,mem_univ _,Fin.ext rfl⟩
theorem mem_highE {s t:ℕ} (v:WindmillV s t) : v∈(univ.map (highE s t)) ↔ ¬low v := by
  rw [mem_map]
  constructor
  · rintro ⟨i,_,rfl⟩; exact not_low_highE s t i
  · intro h
    change ¬v.val<2*s at h
    exact ⟨⟨v.val-2*s,by omega⟩,mem_univ _,Fin.ext (by simp; omega)⟩

def mate {s t:ℕ} (v:WindmillV s t) (hv:low v) : WindmillV s t :=
  ⟨if v.val%2=0 then v.val+1 else v.val-1,by
    change v.val<2*s at hv
    split <;> omega⟩
theorem mate_low {s t:ℕ} (v:WindmillV s t) (hv:low v) : low (mate v hv) := by
  unfold low mate
  dsimp
  change v.val<2*s at hv
  split <;> omega
theorem mate_ne {s t:ℕ} (v:WindmillV s t) (hv:low v) : v≠mate v hv := by
  intro h
  have hh:=congrArg Fin.val h
  unfold mate at hh
  dsimp at hh
  split at hh <;> omega
theorem samepair_iff {s t:ℕ} (v w:WindmillV s t) (hv:low v) :
    (v≠w ∧ v.val/2=w.val/2) ↔ w=mate v hv := by
  constructor
  · intro h
    apply Fin.ext
    have hh : v.val≠w.val := fun h' => h.1 (Fin.ext h')
    unfold mate
    dsimp
    split <;> omega
  · intro h
    subst w
    refine ⟨mate_ne v hv,?_⟩
    unfold mate
    dsimp
    split <;> omega

theorem wind_degree_low {s t:ℕ} (v:WindmillV s t) (hv:low v) :
    (windmill s t).degree v=t+1 := by
  have heq : (windmill s t).neighborFinset v=insert (mate v hv) (univ.map (highE s t)) := by
    ext w
    rw [mem_neighborFinset,mem_insert,mem_highE]
    change windAdj v w ↔ _
    unfold windAdj
    simp only [hv,true_and,not_true_eq_false,false_and,or_false]
    constructor
    · rintro ⟨hne,h|h⟩
      · exact Or.inl ((samepair_iff v w hv).1 ⟨hne,h.2⟩)
      · exact Or.inr h
    · rintro (rfl|h)
      · exact ⟨mate_ne v hv,Or.inl ⟨mate_low v hv,((samepair_iff v _ hv).2 rfl).2⟩⟩
      · exact ⟨fun h' => h (h'▸hv),Or.inr h⟩
  rw [SimpleGraph.degree,heq,card_insert_of_notMem]
  · simp
  · rw [mem_highE]
    exact not_not_intro (mate_low v hv)

theorem wind_degree_high {s t:ℕ} (v:WindmillV s t) (hv:¬low v) :
    (windmill s t).degree v=2*s := by
  have heq : (windmill s t).neighborFinset v=(univ.map (lowE s t)) := by
    ext w
    rw [mem_neighborFinset,mem_lowE]
    change windAdj v w ↔ _
    unfold windAdj
    simp only [hv,false_and,false_or,not_false_eq_true,true_and]
    exact ⟨And.right,fun h=>⟨fun h' => hv (h' ▸ h),h⟩⟩
  rw [SimpleGraph.degree,heq,card_map,card_univ,Fintype.card_fin]

def pairE (s t:ℕ) : Fin s ↪ (WindmillV s t×WindmillV s t) :=
  ⟨fun i=>(⟨2*i.val,by omega⟩,⟨2*i.val+1,by omega⟩),fun i j h=>Fin.ext (by have hh:=congrArg (fun p:WindmillV s t×WindmillV s t=>p.1.val) h; change 2*i.val=2*j.val at hh; omega)⟩
def crossE (s t:ℕ) : Fin (2*s)×Fin t ↪ (WindmillV s t×WindmillV s t) :=
  ⟨fun p=>(lowE s t p.1,highE s t p.2),fun _p _q h=>Prod.ext ((lowE s t).injective (congrArg Prod.fst h)) ((highE s t).injective (congrArg Prod.snd h))⟩
@[simp] theorem pairE_val1 (s t:ℕ) (i:Fin s) : (pairE s t i).1.val=2*i.val := rfl
@[simp] theorem pairE_val2 (s t:ℕ) (i:Fin s) : (pairE s t i).2.val=2*i.val+1 := rfl
@[simp] theorem crossE_val1 (s t:ℕ) (p:Fin (2*s)×Fin t) : (crossE s t p).1.val=p.1.val := rfl
@[simp] theorem crossE_val2 (s t:ℕ) (p:Fin (2*s)×Fin t) : (crossE s t p).2.val=2*s+p.2.val := rfl
def pairEdges (s t:ℕ) : Finset (WindmillV s t×WindmillV s t) := univ.map (pairE s t)
def crossEdges (s t:ℕ) : Finset (WindmillV s t×WindmillV s t) := univ.map (crossE s t)

theorem wind_edge_partition (s t:ℕ) :
    edges (windmill s t)=pairEdges s t∪crossEdges s t := by
  ext p
  rcases p with ⟨v,w⟩
  rw [mem_edges,mem_union]
  change (windAdj v w ∧ v<w) ↔ _
  change (windAdj v w ∧ v.val<w.val) ↔ _
  constructor
  · rintro ⟨⟨hne,h|h|h⟩,hlt⟩
    · left
      unfold pairEdges
      have hv : v.val<2*s := h.1
      have hw : w.val<2*s := h.2.1
      have hp : v.val/2=w.val/2 := h.2.2
      let i:Fin s:=⟨v.val/2,by omega⟩
      exact mem_map.mpr ⟨i,mem_univ _,Prod.ext (Fin.ext (by simp [i]; omega)) (Fin.ext (by simp [i]; omega))⟩
    · right
      have hv : v.val<2*s := h.1
      have hw : ¬w.val<2*s := h.2
      exact mem_map.mpr ⟨(⟨v.val,hv⟩,⟨w.val-2*s,by omega⟩),mem_univ _,Prod.ext (Fin.ext rfl) (Fin.ext (by simp; omega))⟩
    · have hh : ¬v.val<2*s := h.1
      have hh' : w.val<2*s := h.2
      omega
  · rintro (h|h)
    · obtain ⟨i,_,hh⟩:=mem_map.mp h
      have h1:= congrArg (fun p:WindmillV s t×WindmillV s t=>p.1.val) hh
      have h2:= congrArg (fun p:WindmillV s t×WindmillV s t=>p.2.val) hh
      simp at h1 h2
      refine ⟨⟨fun h => by have hh:=congrArg Fin.val h; omega,Or.inl ⟨?_,?_,by omega⟩⟩,by omega⟩
      · change v.val<2*s; omega
      · change w.val<2*s; omega
    · obtain ⟨i,_,hh⟩:=mem_map.mp h
      have h1:= congrArg (fun p:WindmillV s t×WindmillV s t=>p.1.val) hh
      have h2:= congrArg (fun p:WindmillV s t×WindmillV s t=>p.2.val) hh
      simp at h1 h2
      refine ⟨⟨fun h => by have hh:=congrArg Fin.val h; omega,Or.inr (Or.inl ⟨?_,?_⟩)⟩,by omega⟩
      · change v.val<2*s; omega
      · change ¬w.val<2*s; omega

theorem wind_edges_disjoint (s t:ℕ) : Disjoint (pairEdges s t) (crossEdges s t) := by
  rw [Finset.disjoint_left]
  intro p hp hq
  obtain ⟨i,_,hi⟩:=mem_map.mp hp
  obtain ⟨j,_,hj⟩:=mem_map.mp hq
  have h := congrArg (fun p:WindmillV s t×WindmillV s t=>p.2.val) (hi.trans hj.symm)
  simp at h
  omega

end AkbariRandic

namespace AkbariRandic
noncomputable section
theorem wind_randic_exact (s t:ℕ) :
    randic (windmill s t) = (s:ℝ)/(t+1)+(2*(s:ℝ)*t)/Real.sqrt ((t+1)*(2*(s:ℝ))) := by
  unfold randic
  rw [wind_edge_partition,sum_union (wind_edges_disjoint s t)]
  have hP : ∑ e∈pairEdges s t,weight (windmill s t) e = (s:ℝ)/(t+1) := by
    unfold pairEdges
    rw [sum_map]
    have hh : ∀ i:Fin s,weight (windmill s t) (pairE s t i)=(↑t+1:ℝ)⁻¹ := by
      intro i
      unfold weight productWeight
      rw [wind_degree_low _ (by change (pairE s t i).1.val<2*s; simp),
        wind_degree_low _ (by change (pairE s t i).2.val<2*s; simp; omega)]
      push_cast
      rw [←sq,Real.sqrt_sq (by positivity)]
    simp [hh,div_eq_mul_inv]
  have hC : ∑ e∈crossEdges s t,weight (windmill s t) e =
      (2*(s:ℝ)*t)/Real.sqrt ((t+1)*(2*(s:ℝ))) := by
    unfold crossEdges
    rw [sum_map]
    have hh : ∀ i:Fin (2*s)×Fin t,weight (windmill s t) (crossE s t i)=(Real.sqrt ((↑t+1)*(2*(s:ℝ))))⁻¹ := by
      intro i
      unfold weight productWeight
      rw [wind_degree_low _ (by change (crossE s t i).1.val<2*s; simp),
        wind_degree_high _ (by change ¬(crossE s t i).2.val<2*s; simp)]
      push_cast
      rfl
    simp [hh,div_eq_mul_inv,mul_assoc]
  rw [hP,hC]

def tailE (s t r:ℕ) (hr:r≤s) : Fin (s-r) ↪ (WindmillV s t×WindmillV s t) :=
  ⟨fun i=>pairE s t ⟨r+i.val,by omega⟩,fun i j h=>Fin.ext (by
    have hh:=congrArg Fin.val ((pairE s t).injective h)
    change r+i.val=r+j.val at hh
    omega)⟩
def headE (s t r:ℕ) (hr:r≤s) (ht:2*r≤t) : Fin (2*r) ↪ (WindmillV s t×WindmillV s t) :=
  ⟨fun i=>crossE s t (⟨i.val,by omega⟩,⟨i.val,by omega⟩),fun i j h=>Fin.ext (by
    have hh:=congrArg (fun p:Fin (2*s)×Fin t=>p.1.val) ((crossE s t).injective h)
    exact hh)⟩
@[simp] theorem tailE_val1 {s t r:ℕ} (hr:r≤s) (i:Fin (s-r)) :
    (tailE s t r hr i).1.val=2*(r+i.val) := rfl
@[simp] theorem tailE_val2 {s t r:ℕ} (hr:r≤s) (i:Fin (s-r)) :
    (tailE s t r hr i).2.val=2*(r+i.val)+1 := rfl
@[simp] theorem headE_val1 {s t r:ℕ} (hr:r≤s) (ht:2*r≤t) (i:Fin (2*r)) :
    (headE s t r hr ht i).1.val=i.val := rfl
@[simp] theorem headE_val2 {s t r:ℕ} (hr:r≤s) (ht:2*r≤t) (i:Fin (2*r)) :
    (headE s t r hr ht i).2.val=2*s+i.val := rfl

def windMatching (s t r:ℕ) (hr:r≤s) (ht:2*r≤t) : Finset (WindmillV s t×WindmillV s t) :=
    (univ.map (tailE s t r hr))∪(univ.map (headE s t r hr ht))
theorem windMatching_sub {s t r:ℕ} (hr:r≤s) (ht:2*r≤t) :
    windMatching s t r hr ht ⊆ edges (windmill s t) := by
  rw [wind_edge_partition]
  intro e he
  rcases mem_union.mp he with h|h
  · obtain ⟨i,_,rfl⟩:=mem_map.mp h
    exact mem_union_left _ (mem_map.mpr ⟨⟨r+i.val,by omega⟩,mem_univ _,rfl⟩)
  · obtain ⟨i,_,rfl⟩:=mem_map.mp h
    exact mem_union_right _ (mem_map.mpr ⟨(⟨i.val,by omega⟩,⟨i.val,by omega⟩),mem_univ _,rfl⟩)

theorem windMatching_valid {s t r:ℕ} (hr:r≤s) (ht:2*r≤t) :
    IsMatching (windmill s t) (windMatching s t r hr ht) := by
  refine ⟨windMatching_sub hr ht,?_⟩
  intro e he f hf hef
  rcases mem_union.mp he with he|he <;> rcases mem_union.mp hf with hf|hf <;>
    obtain ⟨i,_,rfl⟩:=mem_map.mp he <;> obtain ⟨j,_,rfl⟩:=mem_map.mp hf
  · have hij : i.val≠j.val := fun h=>hef (congrArg (tailE s t r hr) (Fin.ext h))
    refine ⟨?_,?_,?_,?_⟩ <;> intro h <;> have hh:=congrArg Fin.val h <;> simp at hh <;> omega
  · refine ⟨?_,?_,?_,?_⟩ <;> intro h <;> have hh:=congrArg Fin.val h <;> simp at hh <;> omega
  · refine ⟨?_,?_,?_,?_⟩ <;> intro h <;> have hh:=congrArg Fin.val h <;> simp at hh <;> omega
  · have hij : i.val≠j.val := fun h=>hef (congrArg (headE s t r hr ht) (Fin.ext h))
    refine ⟨?_,?_,?_,?_⟩ <;> intro h <;> have hh:=congrArg Fin.val h <;> simp at hh <;> omega

theorem windMatching_card {s t r:ℕ} (hr:r≤s) (ht:2*r≤t) :
    (windMatching s t r hr ht).card=s+r := by
  unfold windMatching
  rw [card_union_of_disjoint]
  · simp; omega
  · rw [Finset.disjoint_left]
    intro e he hf
    obtain ⟨i,_,hi⟩:=mem_map.mp he
    obtain ⟨j,_,hj⟩:=mem_map.mp hf
    have h := congrArg (fun p:WindmillV s t×WindmillV s t=>p.1.val) (hi.trans hj.symm)
    simp at h
    omega

theorem matching_twice_card {V:Type*} [Fintype V] [LinearOrder V]
    (G:SimpleGraph V) [DecidableRel G.Adj] {M:Finset (V×V)} (hM:IsMatching G M) :
    2*M.card≤Fintype.card V := by
  let F := fun e:V×V=>({e.1,e.2}:Finset V)
  have hdis : ∀ e∈M,∀ f∈M,e≠f→Disjoint (F e) (F f) := by
    intro e he f hf hn
    obtain ⟨h11,h12,h21,h22⟩:=hM.2 e he f hf hn
    simp [F,Ne.symm h11,Ne.symm h12,Ne.symm h21,Ne.symm h22]
  have heq : (M.biUnion F).card=2*M.card := by
    rw [Finset.card_biUnion hdis]
    calc
      _ = ∑ _e∈M,2 := by
        apply sum_congr rfl
        intro e he
        have hn:=G.ne_of_adj ((mem_edges G e).mp (hM.1 he)).1
        simp [F,hn]
      _ = _ := by simp; omega
  rw [←heq]
  exact card_le_univ _

theorem windMatching_max {s r:ℕ} (hr:r≤s) :
    matchingNumber (windmill s (2*r+1))=s+r := by
  have hM := windMatching_valid (t:=2*r+1) hr (by omega)
  have hm := matchingNumber_max _ hM
  rw [windMatching_card] at hm
  refine le_antisymm ?_ hm
  obtain ⟨M,hM,hc⟩ := matchingNumber_witness (windmill s (2*r+1))
  have h := matching_twice_card _ hM
  rw [hc] at h
  simp [WindmillV] at h
  omega

#print axioms windMatching_max
#print axioms wind_randic_exact
end
end AkbariRandic
