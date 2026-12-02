module
public import ColoringFidelity

@[expose] public section
open scoped BigOperators
namespace Kravitz

/-- Every non-hook partition has a strictly negative Schur coefficient in the
chromatic symmetric function of a complete multipartite graph of the same order. -/
theorem kravitz_nonhook_schur_negative {n : ℕ} (lam : Fin n → ℕ)
    (hAnt : Antitone lam) (hPos : ∀ i, 0 < lam i)
    (hNonhook : ∃ j : Fin n, 0 < j.val ∧ 2 ≤ lam j) :
    ∃ mu : Fin n → ℕ, (∀ i, 0 < mu i) ∧
      (∑ i, mu i) = (∑ i, lam i) ∧
      schurCoeff (multipartite mu) lam < 0 := by
  classical
  obtain ⟨j,hj,hL⟩ := hNonhook
  let i : Fin n := ⟨j.val-1,by omega⟩
  have hij : i.val+1=j.val := by
    dsimp [i]
    omega
  have hex := exists_valid_nontriv hPos hij hL
  obtain ⟨p,hp,_,_,hOdd⟩ := min_valid_odd hAnt hex
  let mu : Fin n → ℕ := fun i => (alpha lam p i).toNat
  have hm : ∀ i, (mu i:ℤ) = alpha lam p i := fun i =>
    Int.toNat_of_nonneg (le_of_lt (hp i))
  have hmu : ∀ i, 0 < mu i := by
    intro i
    have hh:=hp i
    have he:=hm i
    omega
  have hsum : (∑i,mu i) = ∑i,lam i := by
    suffices he : (∑i, (mu i:ℤ)) = ∑i,(lam i:ℤ) by exact_mod_cast he
    simp only [hm,alpha,Finset.sum_add_distrib,Finset.sum_sub_distrib]
    rw [Equiv.sum_comp p (fun i:Fin n=>(i.val:ℤ))]
    ring
  refine ⟨mu,hmu,hsum,?_⟩
  rw [schurCoeff_sum]
  have hterm : ∀ (q:Equiv.Perm (Fin n)) (f:MultipartiteVertex mu→Fin n),
      term (multipartite mu) lam q f ≤ 0 := by
    intro q f
    by_cases h : Proper (multipartite mu) f ∧ (∀i,(colorWeight f i:ℤ)=alpha lam q i)
    · obtain ⟨hv,he⟩ := weight_energy hmu q f h.1 h.2
      have hep : energy lam q=energy lam p := by
        rw [he,energy]
        simp only [hm]
      rw [term,ite_eq_left h,hOdd q hv hep]
      norm_num
    · simp [term,h]
  let f0 : MultipartiteVertex mu→Fin n := fun v=>v.1
  have hf0 : Proper (multipartite mu) f0 := proper_perm mu (Equiv.refl _)
  have hw0 : ∀ i, (colorWeight f0 i:ℤ)=alpha lam p i := by
    intro i
    change (colorWeight (fun v:MultipartiteVertex mu => (Equiv.refl _) v.1) i:ℤ)=_
    rw [weight_perm]
    exact hm i
  have ht0 : term (multipartite mu) lam p f0 < 0 := by
    rw [term,ite_eq_left (And.intro hf0 hw0),hOdd p hp rfl]
    norm_num
  have hs0 : (∑ f:MultipartiteVertex mu→Fin n,term (multipartite mu) lam p f) < 0 := by
    rw [←Finset.sum_erase_add _ _ (Finset.mem_univ f0)]
    have hle := Finset.sum_nonpos (s := Finset.univ.erase f0)
      (f:=term (multipartite mu) lam p) (fun f _ => hterm p f)
    omega
  rw [←Finset.sum_erase_add _ _ (Finset.mem_univ p)]
  have hle := Finset.sum_nonpos (s:=Finset.univ.erase p)
      (f:=fun q=>∑ f:MultipartiteVertex mu→Fin n,term (multipartite mu) lam q f)
      (fun q _=>Finset.sum_nonpos fun f _=>hterm q f)
  omega

#print axioms kravitz_nonhook_schur_negative
#print axioms coefficient_fidelity
#print axioms chromaticPoly_eq
end Kravitz
