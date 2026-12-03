import EcclesColexDigits
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fin.Embedding

/-! Source-only exact bridge from the bit-count colex weight to the
literal initial segment of subsets used in the original conjecture. -/
namespace EcclesDimensionFree
open Finset
open scoped BigOperators

def literalBinaryCode {n : ℕ} (A : Finset (Fin n)) : ℕ := ∑ i∈A,2^i.val

def literalColexInitial (n m : ℕ) : Family (Fin n) :=
  Finset.univ.filter (fun A : Finset (Fin n) => literalBinaryCode A < m)

private def decode (n j : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun i=>j.testBit i.val=true)

private theorem decoded_map {n j : ℕ} (hj : j<2^n) :
    (decode n j).map Fin.valEmbedding=j.bitIndices.toFinset := by
  ext k
  constructor
  · intro h
    obtain ⟨i,hi,he⟩ := Finset.mem_map.mp h
    change i.val=k at he
    rw [←he,List.mem_toFinset,Nat.mem_bitIndices]
    exact (Finset.mem_filter.mp hi).2
  · intro h
    have hm : k∈j.bitIndices := List.mem_toFinset.mp h
    have hk : k<n := by
      by_contra! hkn
      have hpow := Nat.pow_le_pow_right (by decide : 0<2) hkn
      have hh := Nat.two_pow_le_of_mem_bitIndices hm
      omega
    exact Finset.mem_map.mpr ⟨⟨k,hk⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Nat.mem_bitIndices.mp hm⟩,rfl⟩

private theorem decoded_code {n j : ℕ} (hj : j<2^n) :
    literalBinaryCode (decode n j)=j := by
  calc
    _ = ∑ i ∈ (decode n j).map Fin.valEmbedding, (2:ℕ)^i := by
      rw [Finset.sum_map]
      rfl
    _ = j := by rw [decoded_map hj,List.sum_toFinset _ Nat.bitIndices_nodup,Nat.sum_map_two_pow_bitIndices]

private theorem powSum_decoded (S : Finset ℕ) : (∑ i∈S,2^i).bitIndices.toFinset=S := by
  have hsorted : (S.sort).SortedLT := Finset.sortedLT_sort S
  have he : ((S.sort).map (fun i=>2^i)).sum=∑ i∈S,2^i := by
    rw [←List.sum_toFinset _ (Finset.sort_nodup S (·≤·)),Finset.sort_toFinset]
  rw [←he,Nat.bitIndices_sum_map_two_pow hsorted,Finset.sort_toFinset]

private theorem binary_inj (n : ℕ) : Function.Injective (@literalBinaryCode n) := by
  intro A B h
  apply Finset.map_injective Fin.valEmbedding
  have hp : (∑ i∈A.map Fin.valEmbedding,2^i)=(∑ i∈B.map Fin.valEmbedding,2^i) := by
    rw [Finset.sum_map,Finset.sum_map]
    exact h
  rw [←powSum_decoded (A.map Fin.valEmbedding),←powSum_decoded (B.map Fin.valEmbedding),hp]

private theorem literal_colex_image {n m : ℕ} (hm : m≤2^n) :
    (Finset.range m).image (decode n)=literalColexInitial n m := by
  ext A
  constructor
  · intro h
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
    have hjm := Finset.mem_range.mp hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rwa [decoded_code (hjm.trans_le hm)]⟩
  · intro h
    have hh := (Finset.mem_filter.mp h).2
    refine Finset.mem_image.mpr ⟨literalBinaryCode A,Finset.mem_range.mpr hh,?_⟩
    exact binary_inj n (decoded_code (hh.trans_le hm))

private theorem decode_card {n j : ℕ} (hj : j<2^n) :
    (decode n j).card=Elem.bits j := by
  calc
    _ = ((decode n j).map Fin.valEmbedding).card := by simp
    _ = Elem.bits j := by
      rw [decoded_map hj,Elem.bits,List.toFinset_card_of_nodup Nat.bitIndices_nodup]

theorem colex_weight_literal (n m : ℕ) (hm : m≤2^n) :
    weight (literalColexInitial n m)=colexWeight m := by
  rw [←literal_colex_image hm,←Elem.W_eq_colex]
  unfold weight Elem.W
  rw [Finset.sum_image (fun i hi j hj h=>by
    have hci := decoded_code ((Finset.mem_range.mp hi).trans_le hm)
    have hcj := decoded_code ((Finset.mem_range.mp hj).trans_le hm)
    rw [h] at hci
    exact hci.symm.trans hcj)]
  exact Finset.sum_congr rfl (fun j hj=>decode_card ((Finset.mem_range.mp hj).trans_le hm))


#print axioms colex_weight_literal
end EcclesDimensionFree
