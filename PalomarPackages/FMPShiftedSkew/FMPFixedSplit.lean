module
public import FMPFixedRow
@[expose] public section
open Finset FMP
namespace FMPInverse
noncomputable section
open scoped Classical

def high (P:Finset ℕ)(j:ℕ):Finset ℕ := P.filter (fun v=>j < v)
def low (P:Finset ℕ)(j:ℕ):Finset ℕ := P.filter (fun v=>v < j)
def merge (j:ℕ)(A B:Finset ℕ):Finset ℕ := insert j (A∪B)

theorem split_merge (P:Finset ℕ)(j:ℕ)(hj:j∈P):merge j (high P j) (low P j)=P := by
  ext v
  simp only [merge,high,low,mem_insert,mem_union,mem_filter]
  constructor
  · rintro (rfl|h|h)
    · exact hj
    · exact h.1
    · exact h.1
  · intro hv
    rcases lt_trichotomy v j with h|rfl|h
    · exact Or.inr (Or.inr ⟨hv,h⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨hv,h⟩)

theorem high_merge (j:ℕ)(A B:Finset ℕ)(hA:∀v∈A, j < v)(hB:∀v∈B, v < j):
    high (merge j A B) j=A := by
  ext v
  simp only [high,merge,mem_filter,mem_insert,mem_union]
  constructor
  · rintro ⟨rfl|ha|hb,hv⟩
    · omega
    · exact ha
    · have :=hB v hb;omega
  · intro hv
    exact ⟨Or.inr (Or.inl hv),hA v hv⟩

theorem low_merge (j:ℕ)(A B:Finset ℕ)(hA:∀v∈A, j < v)(hB:∀v∈B, v < j):
    low (merge j A B) j=B := by
  ext v
  simp only [low,merge,mem_filter,mem_insert,mem_union]
  constructor
  · rintro ⟨rfl|ha|hb,hv⟩
    · omega
    · have :=hA v ha;omega
    · exact hb
  · intro hv
    exact ⟨Or.inr (Or.inr hv),hB v hv⟩

theorem merge_card (j:ℕ)(A B:Finset ℕ)(hA:∀v∈A, j < v)(hB:∀v∈B, v < j):
    (merge j A B).card=A.card+1+B.card := by
  have hd:Disjoint A B:=Finset.disjoint_left.mpr (fun v ha hb=>by have:=hA v ha;have:=hB v hb;omega)
  have hj:j∉A∪B:=by
    intro hh
    rcases mem_union.mp hh with ha|hb
    · exact (lt_irrefl j) (hA j ha)
    · exact (lt_irrefl j) (hB j hb)
  rw [merge,card_insert_of_notMem hj,card_union_of_disjoint hd]
  omega

theorem rankGT_high (P:Finset ℕ)(j v:ℕ)(hv:j < v):
    rankGT P v=rankGT (high P j) v := by
  unfold rankGT high
  congr 1
  ext w
  simp only [mem_filter]
  constructor
  · intro hw; exact ⟨⟨hw.1,hv.trans hw.2⟩,hw.2⟩
  · intro hw; exact ⟨hw.1.1,hw.2⟩

theorem rankGT_merge_mid (j:ℕ)(A B:Finset ℕ)(hA:∀v∈A, j < v)(hB:∀v∈B, v < j):
    rankGT (merge j A B) j=A.card := by
  change (high (merge j A B) j).card=A.card
  rw [high_merge _ _ _ hA hB]

theorem rankGT_merge_high (j v:ℕ)(A B:Finset ℕ)(hA:∀v∈A, j < v)(hB:∀v∈B, v < j)
    (hv:v∈A):
    rankGT (merge j A B) v=rankGT A v := by
  rw [rankGT_high _ j v (hA v hv),high_merge _ _ _ hA hB]

theorem rankGT_merge_low (j v:ℕ)(A B:Finset ℕ)(hA:∀v∈A, j < v)(hB:∀v∈B, v < j)
    (hv:v∈B):
    rankGT (merge j A B) v=A.card+1+rankGT B v := by
  have hjv:=hB v hv
  have he:(merge j A B).filter (fun w=>v<w)=merge j A (B.filter (fun w=>v<w)):=by
    ext w
    simp only [merge,mem_filter,mem_insert,mem_union]
    constructor
    · rintro ⟨rfl|hw|hw,hlt⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl hw)
      · exact Or.inr (Or.inr ⟨hw,hlt⟩)
    · rintro (rfl|hw|hw)
      · exact ⟨Or.inl rfl,hjv⟩
      · exact ⟨Or.inr (Or.inl hw),hjv.trans (hA w hw)⟩
      · exact ⟨Or.inr (Or.inr hw.1),hw.2⟩
  unfold rankGT
  rw [he,merge_card _ _ _ hA (fun w hw=>hB w (mem_filter.mp hw).1)]

theorem rankGT_split_low (P:Finset ℕ)(j v:ℕ)(hj:j∈P)(hv:v∈low P j):
    rankGT P v=(high P j).card+1+rankGT (low P j) v := by
  nth_rw 1 [←split_merge P j hj]
  exact rankGT_merge_low _ _ _ _ (fun w hw=>(mem_filter.mp hw).2)
    (fun w hw=>(mem_filter.mp hw).2) hv

theorem low_card (P:Finset ℕ)(j:ℕ)(hj:j∈P):
    (low P j).card=P.card-(high P j).card-1 := by
  have h:=merge_card j (high P j) (low P j)
    (fun w hw=>(mem_filter.mp hw).2) (fun w hw=>(mem_filter.mp hw).2)
  rw [split_merge P j hj] at h
  omega

#print axioms rankGT_split_low
end
end FMPInverse
