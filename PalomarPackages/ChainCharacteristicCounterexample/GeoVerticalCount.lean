module
public import GeoCard
public import Mathlib.Data.Fintype.BigOperators
@[expose] public section
namespace ChainChar
open Set
open scoped BigOperators

abbrev VerticalLines := {A:GeoFlat 1 // vertical A}
abbrev VerticalPairs (A:VerticalLines) :=
  Σ p:(A.val.val:Set V), ↥((A.val.val:Set V) \ ({p.val}:Set V))

theorem vertical_pair_card (A:VerticalLines) : Nat.card (VerticalPairs A)=q*(q-1) := by
  classical
  let := Fintype.ofFinite (A.val.val:Set V)
  rw [Nat.card_sigma]
  have h (p:(A.val.val:Set V)) : Nat.card ↥((A.val.val : Set V) \ ({p.val}:Set V))=q-1 := by
    rw [Nat.card_coe_set_eq,ncard_sdiff_singleton_of_mem p.property,geo_card,pow_one]
  simp_rw [h,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [←Nat.card_eq_fintype_card,Nat.card_coe_set_eq,geo_card,pow_one]
  rfl

def verticalPairMap : (Σ A:VerticalLines, VerticalPairs A) → K × K × K :=
  fun ⟨_,p⟩ => (p.1.val.1,p.1.val.2,p.2.val.2)

theorem verticalPairMap_inj : Function.Injective verticalPairMap := by
  rintro ⟨A,p⟩ ⟨B,z⟩ h
  have hfst : p.1.val.1=z.1.val.1 := congrArg (fun x:K×K×K => x.1) h
  have hsnd : p.1.val.2=z.1.val.2 := congrArg (fun x:K×K×K=>x.2.1) h
  have hthird : p.2.val.2=z.2.val.2 := congrArg (fun x:K×K×K=>x.2.2) h
  have h1 : p.1.val=z.1.val := Prod.ext hfst hsnd
  have h2 : p.2.val=z.2.val := Prod.ext
    ((A.property _ _ p.2.property.1 p.1.property).trans
      (hfst.trans (B.property _ _ z.1.property z.2.property.1))) hthird
  have hp : p.1.val ≠ p.2.val := by
    intro he
    exact p.2.property.2 (by simp [he])
  have hA : A.val=B.val := by
    have ha := spanLine_unique (h:=hp) p.1.property p.2.property.1
    have hb := spanLine_unique (h:=hp) (A:=B.val)
      (h1.symm ▸ z.1.property) (h2.symm ▸ z.2.property.1)
    exact ha.symm.trans hb
  have he : A=B := Subtype.ext hA
  subst B
  have hep : p=z := by
    rcases p with ⟨a,b⟩
    rcases z with ⟨c,d⟩
    have hh : a=c := Subtype.ext h1
    subst c
    have hh : b=d := Subtype.ext h2
    subst d
    rfl
  subst z
  rfl

theorem vertical_count_upper : Nat.card VerticalLines ≤ 2*q^4 := by
  classical
  have h := Nat.card_le_card_of_injective verticalPairMap verticalPairMap_inj
  let := Fintype.ofFinite VerticalLines
  rw [Nat.card_sigma] at h
  simp_rw [vertical_pair_card,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
  rw [←Nat.card_eq_fintype_card] at h
  have hK : Nat.card K=q^2 := by
    rw [Nat.card_eq_fintype_card]
    simp [K,F,Fintype.card_prod,ZMod.card,pow_two]
  have hT : Nat.card (K×K×K)=q^6 := by
    calc
      _ = Nat.card K * Nat.card (K×K) := Nat.card_prod K (K×K)
      _ = Nat.card K * (Nat.card K * Nat.card K) := congrArg (Nat.card K * ·) (Nat.card_prod K K)
      _ = _ := by rw [hK]; ring
  rw [hT] at h
  norm_num [q] at h ⊢
  omega

#print axioms vertical_count_upper
end ChainChar
