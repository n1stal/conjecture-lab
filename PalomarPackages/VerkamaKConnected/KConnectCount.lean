module

public import KConnectBase
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

set_option autoImplicit false
namespace VerkamaOptimal
open SimpleGraph
noncomputable section
open scoped BigOperators

theorem nbr_partition {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (H : Finset (Fin n)) (v : Fin n) :
    (nbr G Finset.univ v).card = (nbr G H v).card + (nbr G (Finset.univ\H) v).card := by
  have he : nbr G Finset.univ v = nbr G H v ∪ nbr G (Finset.univ\H) v := by
    ext x
    simp only [mem_nbr,Finset.mem_union,Finset.mem_univ,true_and,Finset.mem_sdiff]
    tauto
  have hd : Disjoint (nbr G H v) (nbr G (Finset.univ\H) v) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    have hx' := (mem_nbr.mp hx).1
    have hy' := (Finset.mem_sdiff.mp (mem_nbr.mp hy).1).2
    exact hy' hx'
  rw [he,Finset.card_union_of_disjoint hd]

theorem cross_degree_sum {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (U R : Finset (Fin n)) :
    (∑ v ∈ U, (nbr G R v).card) = ∑ w ∈ R, (nbr G U w).card := by
  simp only [nbr,Finset.card_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w hw
  apply Finset.sum_congr rfl
  intro v hv
  by_cases h : G.Adj v w
  · simp [h,h.symm]
  · have h' : ¬G.Adj w v := fun hh => h hh.symm
    simp [h,h']

theorem count_from_good {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (H C U : Finset (Fin n)) (hC : C⊆H) (hU : U⊆H) (hI : H\C⊆U)
    (hcard : C.card=2*k)
    (hdeg : ∀ v, k≤(nbr G Finset.univ v).card)
    (hgood : ∀ v∈U, k+(if v∈C then 0 else 1) ≤ (nbr G H v).card)
    (hout : ∀ v∉H, 1≤(nbr G U v).card) :
    (k+1)*n ≤ (∑ v : Fin n, (nbr G Finset.univ v).card)+2*k := by
  let R := Finset.univ\H
  have hpt (v : Fin n) :
      (k+1)+(if v∈U then (nbr G R v).card else 0) ≤
      (nbr G Finset.univ v).card+(if v∈C then 1 else 0)+(if v∈R then 1 else 0) := by
    by_cases hu : v∈U
    · have hh := hU hu
      have hr : v∉R := by simp [R,hh]
      have hg := hgood v hu
      have hp := nbr_partition G H v
      change _ = _ + (nbr G R v).card at hp
      by_cases hc : v∈C <;> simp [hu,hc,hr] at hg ⊢ <;> omega
    · by_cases hh : v∈H
      · have hc : v∈C := by by_contra h; exact hu (hI (Finset.mem_sdiff.mpr ⟨hh,h⟩))
        have hr : v∉R := by simp [R,hh]
        simp [hu,hc,hr]
        have hd := hdeg v
        omega
      · have hc : v∉C := fun h => hh (hC h)
        have hr : v∈R := by simp [R,hh]
        simp [hu,hc,hr]
        have hd := hdeg v
        omega
  have hs := Finset.sum_le_sum (s:=Finset.univ) (fun v _ => hpt v)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul] at hs
  have hsumC : (∑ v : Fin n, if v∈C then 1 else 0 : ℕ) = C.card := by
    rw [← Finset.sum_filter]; simp
  have hsumR : (∑ v : Fin n, if v∈R then 1 else 0 : ℕ) = R.card := by
    rw [← Finset.sum_filter]; simp
  have hsumU : (∑ v : Fin n, if v∈U then (nbr G R v).card else 0) =
      ∑ v ∈ U, (nbr G R v).card := by
    rw [← Finset.sum_filter]; simp
  rw [hsumC,hsumR,hsumU,hcard,cross_degree_sum G U R] at hs
  have hR : R.card ≤ ∑ v ∈ R, (nbr G U v).card := by
    calc
      R.card = ∑ _v ∈ R, (1:ℕ) := by simp
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro v hv
        exact hout v (Finset.mem_sdiff.mp hv).2
  have hmul : n*k+n*1=(k+1)*n := by ring
  change n*k+n*1 + (∑ w ∈ R, (nbr G U w).card) ≤ (∑ x : Fin n, (nbr G Finset.univ x).card)+2*k+R.card at hs
  rw [hmul] at hs
  omega

end
end VerkamaOptimal
