module
public import GeoCard
public import Mathlib.Data.Fintype.BigOperators
@[expose] public section

namespace ChainChar
open Set
open scoped BigOperators
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

abbrev OrdPair (S : Set V) := Σ x : S, (S \ {x.val} : Set V)

theorem pair_ne {S : Set V} (p : OrdPair S) : p.1.val ≠ p.2.val := by
  intro h
  exact p.2.property.2 (by simp [h])

def pairLine {S : Set V} (p : OrdPair S) : GeoFlat 1 :=
  spanLine p.1.val p.2.val (pair_ne p)

theorem ordPair_card (S : Set V) : Nat.card (OrdPair S) = S.ncard*(S.ncard-1) := by
  classical
  let := Fintype.ofFinite S
  rw [Nat.card_sigma]
  have h (x : S) : Nat.card ↥(S \ {x.val} : Set V) = S.ncard-1 := by
    rw [Nat.card_coe_set_eq,ncard_sdiff_singleton_of_mem x.property]
  simp_rw [h,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [←Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
  simp

abbrev ContainedLines (S : Set V) := {A : GeoFlat 1 // (A.val : Set V) ⊆ S}

noncomputable def linePairMap (S : Set V) :
    (Σ A : ContainedLines S, OrdPair (A.val.val : Set V)) → OrdPair S :=
  fun ⟨A,p⟩ => ⟨⟨p.1.val,A.property p.1.property⟩,
    ⟨p.2.val,A.property p.2.property.1,p.2.property.2⟩⟩

theorem linePairMap_inj (S : Set V) : Function.Injective (linePairMap S) := by
  rintro ⟨A,p⟩ ⟨B,z⟩ h
  have h1 : p.1.val=z.1.val := congrArg (fun x : OrdPair S => x.1.val) h
  have h2 : p.2.val=z.2.val := congrArg (fun x : OrdPair S => x.2.val) h
  have he : A.val=B.val := by
    have hp := spanLine_unique (h:=pair_ne p) p.1.property p.2.property.1
    have hz := spanLine_unique (h:=pair_ne p) (A:=B.val) (h1.symm ▸ z.1.property)
      (h2.symm ▸ z.2.property.1)
    exact hp.symm.trans hz
  have he' : A=B := Subtype.ext he
  subst B
  have hpz : p=z := by
    rcases p with ⟨a,b⟩
    rcases z with ⟨c,d⟩
    have hh : a=c := Subtype.ext h1
    subst c
    have hh : b=d := Subtype.ext h2
    subst d
    rfl
  subst z
  rfl

theorem linePairMap_surj {S : Set V}
    (hc : ∀ x y : V, x∈S → y∈S → ∀ h:x≠y, ((spanLine x y h).val : Set V) ⊆ S) :
    Function.Surjective (linePairMap S) := by
  intro p
  let A : ContainedLines S := ⟨pairLine p,hc _ _ p.1.property p.2.property.1 (pair_ne p)⟩
  let z : OrdPair (A.val.val : Set V) :=
    ⟨⟨p.1.val,spanLine_left _ _ (pair_ne p)⟩,⟨p.2.val,spanLine_right _ _ (pair_ne p),p.2.property.2⟩⟩
  refine ⟨⟨A,z⟩,?_⟩
  rcases p with ⟨x,y⟩
  rfl

theorem line_pair_count {S : Set V}
    (hc : ∀ x y : V, x∈S → y∈S → ∀ h:x≠y, ((spanLine x y h).val : Set V) ⊆ S) :
    Nat.card (ContainedLines S)*(q*(q-1)) = S.ncard*(S.ncard-1) := by
  classical
  have h := Nat.card_congr (Equiv.ofBijective (linePairMap S) ⟨linePairMap_inj S,linePairMap_surj hc⟩)
  rw [ordPair_card] at h
  let := Fintype.ofFinite (ContainedLines S)
  rw [Nat.card_sigma] at h
  have hz (A : ContainedLines S) : Nat.card (OrdPair (A.val.val:Set V)) = q*(q-1) := by
    rw [ordPair_card,geo_card]
    simp
  simp_rw [hz,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
  rw [←Nat.card_eq_fintype_card] at h
  exact h

theorem V_card : Nat.card V = q^4 := by
  rw [Nat.card_eq_fintype_card]
  simp [V,K,F,Fintype.card_prod,ZMod.card]
  ring

theorem K_card : Nat.card K = q^2 := by
  rw [Nat.card_eq_fintype_card]
  simp [K,F,Fintype.card_prod,ZMod.card]
  ring

theorem affine_line_count : Nat.card (GeoFlat 1)*(q*(q-1)) = q^4*(q^4-1) := by
  have h := line_pair_count (S:=(univ:Set V)) (by intros; exact subset_univ _)
  have hc : Nat.card (ContainedLines (univ:Set V)) = Nat.card (GeoFlat 1) := by
    exact Nat.card_congr {
      toFun := Subtype.val
      invFun := fun A => ⟨A,subset_univ _⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rwa [hc,ncard_univ,V_card] at h

theorem affine_line_upper : Nat.card (GeoFlat 1) ≤ 2*q^6 := by
  have h := affine_line_count
  have hh : q^4*(q^4-1) ≤ (2*q^6)*(q*(q-1)) := by decide +kernel
  exact Nat.le_of_mul_le_mul_right (h.trans_le hh) (by decide)

theorem affine_lines_inside_count (P : GeoFlat 2) :
    Nat.card (ContainedLines (P.val:Set V)) = q^2+q := by
  have h := line_pair_count (S:=(P.val:Set V)) (by
    intro x y hx hy hn
    exact spanLine_le hx hy)
  rw [geo_card] at h
  have hh : q^2*(q^2-1) = (q^2+q)*(q*(q-1)) := by decide +kernel
  exact Nat.eq_of_mul_eq_mul_right (by decide) (h.trans hh)

#print axioms affine_line_upper
#print axioms affine_lines_inside_count
end ChainChar
