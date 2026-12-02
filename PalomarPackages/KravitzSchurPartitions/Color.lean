module
public import SchurModel
public import Energy
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Card
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section
open scoped BigOperators
namespace Kravitz
variable {n:ℕ}

theorem proper_multipartite {mu:Fin n→ℕ} (hmu:∀i,0<mu i)
    (f:MultipartiteVertex mu→Fin n) (hf:Proper (multipartite mu) f) :
    ∃ p:Equiv.Perm (Fin n), ∀ v, f v=p v.1 := by
  classical
  let rep (i:Fin n) : MultipartiteVertex mu := ⟨i, ⟨0,hmu i⟩⟩
  let g : Fin n→Fin n := fun i=>f (rep i)
  have hi : Function.Injective g := by
    intro i j hij
    by_contra hne
    exact hf (rep i) (rep j) hne hij
  let p : Equiv.Perm (Fin n) := Equiv.ofBijective g ⟨hi,Finite.surjective_of_injective hi⟩
  refine ⟨p, ?_⟩
  intro v
  obtain ⟨j,hj⟩ := p.surjective (f v)
  have he : j = v.1 := by
    by_contra hne
    exact hf (rep j) v hne hj
  rw [he] at hj
  exact hj.symm

theorem proper_perm (mu:Fin n→ℕ) (p:Equiv.Perm (Fin n)) :
    Proper (multipartite mu) (fun v=>p v.1) := by
  intro v w h h'
  exact h (p.injective h')

theorem weight_perm (mu:Fin n→ℕ) (p:Equiv.Perm (Fin n)) (j:Fin n) :
    colorWeight (V:=MultipartiteVertex mu) (fun v=>p v.1) j = mu (p.symm j) := by
  classical
  let S := Finset.univ.filter (fun v:MultipartiteVertex mu=>p v.1=j)
  let e : ↥S ≃ Fin (mu (p.symm j)) := {
    toFun := fun v =>
      let h : v.val.1 = p.symm j := by
        have h' := (Finset.mem_filter.mp v.property).2
        exact (p.eq_symm_apply).2 h'
      Fin.cast (congrArg mu h) v.val.2
    invFun := fun k=>⟨⟨p.symm j,k⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,p.apply_symm_apply j⟩⟩
    left_inv := by
      rintro ⟨⟨i,k⟩,hi⟩
      have he : i=p.symm j := (p.eq_symm_apply).2 ((Finset.mem_filter.mp hi).2)
      subst i
      rfl
    right_inv := by
      intro k
      rfl
  }
  have hc := Fintype.card_congr e
  change S.card = _
  rw [← Fintype.card_coe S]
  simpa using hc

theorem weight_energy {lam mu:Fin n→ℕ} (hmu:∀i,0<mu i)
    (q:Equiv.Perm (Fin n)) (f:MultipartiteVertex mu→Fin n)
    (hf:Proper (multipartite mu) f)
    (hweight:∀i, (colorWeight f i:ℤ)=alpha lam q i) :
    Valid lam q ∧ energy lam q = ∑ i, (mu i:ℤ)^2 := by
  obtain ⟨p,hp⟩ := proper_multipartite hmu f hf
  have he : f = fun v=>p v.1 := funext hp
  have hw : ∀ i, alpha lam q i = (mu (p.symm i):ℤ) := by
    intro i
    rw [← hweight,he,weight_perm]
  refine ⟨?_,?_⟩
  · intro i
    rw [hw]
    exact_mod_cast hmu (p.symm i)
  · unfold energy
    simp only [hw]
    exact Equiv.sum_comp p.symm (fun i=>(mu i:ℤ)^2)

end Kravitz
