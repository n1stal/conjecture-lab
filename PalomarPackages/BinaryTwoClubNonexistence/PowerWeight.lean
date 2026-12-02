module
public import PrincipalExpansion
public import Mathlib.Algebra.Order.Ring.GeomSum
@[expose] public section
namespace BinaryTwoClub
open Classical Finset Matrix Polynomial
noncomputable section

theorem nat_weight_injective :
    Function.Injective (fun S : Finset ℕ=>∑i∈S,2^i) := by
  intro S T h
  change (∑i∈S,2^i)=(∑i∈T,2^i) at h
  by_contra hne
  let W:Finset ℕ := (S\T) ∪ (T\S)
  have hW:W.Nonempty := by
    by_contra hW
    rw [not_nonempty_iff_eq_empty] at hW
    apply hne
    ext x
    have hx:x∉W:=by rw [hW];simp
    simp [W] at hx
    tauto
  let m:=W.max' hW
  have hm:m∈W:=max'_mem _ _
  have hmax:∀ x∈W,x≤m:=fun x hx=>le_max' _ _ hx
  have hh:(∑i∈S\T,2^i)=∑i∈T\S,2^i:=by
    have h1: (∑i∈S\T,2^i) + ∑i∈S∩T,2^i=∑i∈S,2^i := by
      have hd:Disjoint (S\T) (S∩T) := by
        rw [disjoint_left];intro i hi hsi;exact (mem_sdiff.mp hi).2 (mem_inter.mp hsi).2
      rw [←sum_union hd]
      congr 1
      ext i; simp
    have h2: (∑i∈T\S,2^i) + ∑i∈S∩T,2^i=∑i∈T,2^i := by
      have hd:Disjoint (T\S) (S∩T) := by
        rw [disjoint_left];intro i hi hsi;exact (mem_sdiff.mp hi).2 (mem_inter.mp hsi).1
      rw [←sum_union hd]
      congr 1
      ext i; simp; tauto
    omega
  rcases mem_union.mp hm with hS|hT
  · have hlt:∀i∈T\S,i<m:=by
      intro i hi
      have hle:=hmax i (mem_union_right _ hi)
      have hne':i≠m:=by
        intro he;subst i
        exact (mem_sdiff.mp hi).2 (mem_sdiff.mp hS).1
      omega
    have hb:=Nat.geomSum_lt (m:=2) (n:=m) (by decide) hlt
    have ha:2^m≤∑i∈S\T,2^i:=single_le_sum (fun _ _=>Nat.zero_le _) hS
    omega
  · have hlt:∀i∈S\T,i<m:=by
      intro i hi
      have hle:=hmax i (mem_union_left _ hi)
      have hne':i≠m:=by
        intro he;subst i
        exact (mem_sdiff.mp hi).2 (mem_sdiff.mp hT).1
      omega
    have hb:=Nat.geomSum_lt (m:=2) (n:=m) (by decide) hlt
    have ha:2^m≤∑i∈T\S,2^i:=single_le_sum (fun _ _=>Nat.zero_le _) hT
    omega

theorem powerWeight_injective (n:ℕ): Function.Injective (@powerWeight n) := by
  intro S T h
  let e:Fin n↪ℕ:=⟨Fin.val,Fin.val_injective⟩
  have hm:(∑ i∈S.map e,2^i)=∑ i∈T.map e,2^i:=by simpa [powerWeight,e] using h
  exact Finset.map_injective e (nat_weight_injective hm)

theorem powerWeight_univ (n:ℕ):powerWeight (univ:Finset (Fin n))=2^n-1 := by
  induction n with
  | zero => simp [powerWeight]
  | succ n ih =>
    unfold powerWeight at *
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero,pow_zero,Fin.val_succ,pow_succ]
    rw [←Finset.sum_mul,ih]
    have h:0<2^n:=pow_pos (by decide) _
    omega

theorem powerWeight_compl {n:ℕ}(S:Finset (Fin n)):
    powerWeight Sᶜ=2^n-1-powerWeight S := by
  have h:powerWeight S+powerWeight Sᶜ=powerWeight (univ:Finset (Fin n)):=by
    unfold powerWeight
    rw [←sum_union disjoint_compl_right,union_compl]
  rw [powerWeight_univ] at h
  omega

theorem dickson_coeff {K:Type*} [CommRing K] {n:ℕ}(A:Matrix (Fin n) (Fin n) K)
    (S:Finset (Fin n)) : (dicksonPolynomial A).coeff (powerWeight Sᶜ)=principal A S := by
  rw [dickson_expansion,Polynomial.finsetSum_coeff]
  simp only [coeff_monomial]
  have h (T:Finset (Fin n)): powerWeight Tᶜ = powerWeight Sᶜ ↔ T=S := by
    constructor
    · intro he
      have h' := powerWeight_injective n he
      simpa using congrArg Compl.compl h'
    · intro h; rw [h]
  simp [Finsupp.single_apply, h]

#print axioms dickson_coeff
end
end BinaryTwoClub
