import HereditaryFinal
import HereditaryDistance

/-! Find an actual support of the least possible dyadic dimension, rather than
a constant-factor support. Used twice by the union-closed shape proof. -/
namespace UCSizeStability.Hered
open Finset EcclesDimensionFree EcclesDimensionFree.Elem
open scoped BigOperators
variable {α : Type*} [DecidableEq α]

theorem exists_dyadic (n m:ℕ) (hm:0<m) (hn:m≤2^n) :
    ∃k:ℕ,k≤n ∧ m≤2^k ∧ 2^k<2*m := by
  induction n with
  | zero => exact ⟨0,le_rfl,hn,by simp only [pow_zero];omega⟩
  | succ n ih =>
    by_cases h:m≤2^n
    · obtain ⟨k,hk,hl,hu⟩:=ih h
      exact ⟨k,by omega,hl,hu⟩
    · exact ⟨n+1,le_rfl,hn,by rw [pow_succ];omega⟩

theorem trim_order (l:List α) (hn:l.Nodup) (k m:ℕ) (hk:k≤l.length) (hm:m≤2^k) :
    ∃t:List α,t.Nodup ∧ t.length=k ∧ t.toFinset⊆l.toFinset ∧ orderedColex l m=orderedColex t m := by
  induction l with
  | nil =>
    have : k=0:=by simpa using hk
    subst k
    exact ⟨[],by simp,rfl,Subset.rfl,rfl⟩
  | cons x l ih =>
    by_cases he:k=(x::l).length
    · exact ⟨x::l,hn,he.symm,Subset.rfl,rfl⟩
    · have hkl:k≤l.length:=by simp only [List.length_cons] at hk he;omega
      obtain ⟨t,ht,hk',hu,hC⟩:=ih (List.nodup_cons.mp hn).2 hkl
      have hpow:=Nat.pow_le_pow_right (by decide : 0<2) hkl
      have hu': t.toFinset⊆(x::l).toFinset := by
        simpa only [List.toFinset_cons] using hu.trans (subset_insert x _)
      exact ⟨t,ht,hk',hu',(ordered_drop_head l (List.nodup_cons.mp hn).1 (hm.trans hpow)).trans hC⟩

theorem localize_fixed [Fintype α] (S:Finset α) {D:Family α} (hD:IsLower D) (hs:support D S)
    (k:ℕ) (hk:k≤S.card) (hm:D.card≤2^k) :
    ∃J:Finset α,J⊆S ∧ J.card=k ∧ (D\J.powerset).card≤scale*deficit D := by
  obtain ⟨l,hn,hl,hh⟩:=hereditary_edge_stability S D hD hs
  have hlen : l.length=S.card := by rw [←hl,List.toFinset_card_of_nodup hn]
  obtain ⟨t,ht,hlen',hsub,hord⟩:=trim_order l hn k D.card (by omega) hm
  refine ⟨t.toFinset,hl ▸ hsub,by rw [List.toFinset_card_of_nodup ht,hlen'],?_⟩
  apply le_trans _ hh
  apply card_le_card
  intro A ha
  obtain ⟨had,hnA⟩:=mem_sdiff.mp ha
  refine mem_sdiff.mpr ⟨had,?_⟩
  rw [hord]
  exact fun h=>hnA (mem_powerset.mpr (mem_ordered.mp h).1)

theorem localize [Fintype α] (S:Finset α) {D:Family α} (hD:IsLower D) (hs:support D S)
    (hp:D.Nonempty) :
    ∃J:Finset α,J⊆S ∧ D.card≤2^J.card ∧ 2^J.card<2*D.card ∧
      (D\J.powerset).card≤scale*deficit D := by
  have hcard : D.card≤2^S.card := by
    simpa only [card_powerset] using card_le_card (show D⊆S.powerset from fun _ ha=>mem_powerset.mpr (hs _ ha))
  obtain ⟨k,hn,hm,hu⟩:=exists_dyadic S.card D.card (card_pos.mpr hp) hcard
  obtain ⟨J,hj,hk,hout⟩:=localize_fixed S hD hs k hn hm
  exact ⟨J,hj,by rw [hk];exact hm,by rw [hk];exact hu,hout⟩

#print axioms localize
end UCSizeStability.Hered
