module
public import ModularPair
@[expose] public section
namespace DowlingExtensions
open Finset Submodule Module
theorem support_disjoint_pair {n:ℕ} {f g:Vec n} (hf:f≠0) (hg:g≠0)
    (hd:Disjoint (supp f) (supp g)) :
    ∃ p q:Fin n, f p*g q-f q*g p≠0 ∧
      (∀ i:Fin n,∃ r:Fin n,(r=p∨r=q) ∧ ∃c:ZMod 3, f i=c*f r ∧ g i=c*g r) := by
  have hex : ∀ x:Vec n,x≠0→∃ i,x i≠0 := by
    intro x hx
    by_contra h; push Not at h; exact hx (funext h)
  obtain ⟨p,hp⟩:=hex f hf
  obtain ⟨q,hq⟩:=hex g hg
  have hzer : ∀ i, f i≠0→g i=0 := by
    intro i hfi
    by_contra hgi
    exact (Finset.disjoint_left.mp hd) ((mem_supp _ _).mpr hfi) ((mem_supp _ _).mpr hgi)
  have hzer' : ∀ i,g i≠0→f i=0 := by
    intro i hgi
    by_contra hfi
    exact (Finset.disjoint_left.mp hd) ((mem_supp _ _).mpr hfi) ((mem_supp _ _).mpr hgi)
  refine ⟨p,q,?_,?_⟩
  · rw [hzer _ hp,hzer' _ hq]; simp [hp,hq]
  intro i
  by_cases hi:f i=0
  · refine ⟨q,Or.inr rfl,g i/g q,?_,div_mul_cancel₀ _ hq |>.symm⟩
    rw [hi,hzer' _ hq,mul_zero]
  · refine ⟨p,Or.inl rfl,f i/f p,div_mul_cancel₀ _ hp |>.symm,?_⟩
    rw [hzer _ hi,hzer _ hp,mul_zero]
theorem support_same_pair {n:ℕ} {f g:Vec n} (hs:supp f=supp g) (hne:f≠g) (hneg:f≠-g) :
    ∃ p q:Fin n, f p*g q-f q*g p≠0 ∧
      (∀ i:Fin n,∃ r:Fin n,(r=p∨r=q) ∧ ∃c:ZMod 3, f i=c*f r ∧ g i=c*g r) := by
  have hs' : ∀ i, f i≠0↔g i≠0 := by intro i; rw [←mem_supp,←mem_supp,hs]
  have hcases : ∀ i,f i=g i∨f i= -(g i) := by
    intro i
    exact (show ∀ a b:ZMod 3,(a≠0↔b≠0)→a=b∨a= -b by decide) _ _ (hs' i)
  have hp : ∃ i,f i≠ -(g i) := by
    by_contra hh; push Not at hh; exact hneg (funext hh)
  have hq : ∃ i,f i≠g i := by
    by_contra hh; push Not at hh; exact hne (funext hh)
  obtain ⟨p,hp⟩:=hp
  obtain ⟨q,hq⟩:=hq
  have hpg : f p=g p := (hcases p).resolve_right hp
  have hqg : f q= -(g q) := (hcases q).resolve_left hq
  have hp0 : f p≠0 := by
    intro h; exact hp (by rw [h,←hpg,h,neg_zero])
  have hq0 : f q≠0 := by
    intro h
    have : g q=0 := (show ∀ b:ZMod 3,0= -b→b=0 by decide) _ (h ▸ hqg)
    exact hq (h.trans this.symm)
  refine ⟨p,q,?_,?_⟩
  · rw [←hpg,show g q= -f q by rw [hqg,neg_neg]]
    exact (show ∀ a b:ZMod 3,a≠0→b≠0→a*(-b)-b*a≠0 by decide) _ _ hp0 hq0
  intro i
  rcases hcases i with he|he
  · refine ⟨p,Or.inl rfl,f i/f p,(div_mul_cancel₀ _ hp0).symm,?_⟩
    rw [←hpg,div_mul_cancel₀ _ hp0,he]
  · refine ⟨q,Or.inr rfl,f i/f q,(div_mul_cancel₀ _ hq0).symm,?_⟩
    rw [show g q= -f q by rw [hqg,neg_neg],mul_neg,div_mul_cancel₀ _ hq0,he,neg_neg]
end DowlingExtensions
