module
public import AffineCountPairs
@[expose] public section
namespace ChainChar
open Set
open scoped BigOperators
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

abbrev OrdTriple (A : GeoFlat 2) :=
  Σ p : OrdPair (A.val : Set V), ((A.val : Set V) \ ((pairLine p).val : Set V) : Set V)

theorem pairLine_sub_plane (A : GeoFlat 2) (p : OrdPair (A.val:Set V)) :
    ((pairLine p).val : Set V) ⊆ (A.val:Set V) :=
  spanLine_le p.1.property p.2.property.1

theorem ordTriple_card (A : GeoFlat 2) :
    Nat.card (OrdTriple A) = q^2*(q^2-1)*(q^2-q) := by
  classical
  let := Fintype.ofFinite (OrdPair (A.val:Set V))
  rw [Nat.card_sigma]
  have h (p : OrdPair (A.val:Set V)) :
      Nat.card ↥((A.val:Set V) \ ((pairLine p).val:Set V)) = q^2-q := by
    rw [Nat.card_coe_set_eq,Set.ncard_sdiff (pairLine_sub_plane A p),geo_card,geo_card]
    simp
  simp_rw [h,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [←Nat.card_eq_fintype_card,ordPair_card,geo_card]
  norm_num [q]

def planeTripleMap : (Σ A : GeoFlat 2, OrdTriple A) → V×V×V :=
  fun ⟨_,p,z⟩ => (p.1.val,p.2.val,z.val)

theorem planeTripleMap_inj : Function.Injective planeTripleMap := by
  rintro ⟨A,p,z⟩ ⟨B,s,w⟩ h
  have h1 : p.1.val=s.1.val := congrArg Prod.fst h
  have h2 : p.2.val=s.2.val := congrArg (fun v: V×V×V => v.2.1) h
  have h3 : z.val=w.val := congrArg (fun v: V×V×V => v.2.2) h
  have hn : z.val ∉ (spanLine p.1.val p.2.val (pair_ne p)).val := z.property.2
  have hp := spanPlane_unique (h:=pair_ne p) (hz:=hn) p.1.property p.2.property.1 z.property.1
  have hs := spanPlane_unique (h:=pair_ne p) (hz:=hn) (A:=B)
    (h1.symm ▸ s.1.property) (h2.symm ▸ s.2.property.1) (h3.symm ▸ w.property.1)
  have hAB : A=B := hp.symm.trans hs
  clear hp hs
  subst B
  have he : p=s := by
    rcases p with ⟨a,b⟩
    rcases s with ⟨c,d⟩
    have hh : a=c := Subtype.ext h1
    subst c
    have hh : b=d := Subtype.ext h2
    subst d
    rfl
  subst s
  have he : z=w := Subtype.ext h3
  subst w
  rfl

theorem affine_plane_upper : Nat.card (GeoFlat 2) ≤ 2*q^6 := by
  classical
  have h := Nat.card_le_card_of_injective planeTripleMap planeTripleMap_inj
  let := Fintype.ofFinite (GeoFlat 2)
  have hcard : Nat.card (V×V×V) = q^4*(q^4*q^4) := by
    calc
      Nat.card (V×V×V) = Nat.card V * Nat.card (V×V) := Nat.card_prod _ _
      _ = Nat.card V * (Nat.card V * Nat.card V) := by rw [Nat.card_prod (α:=V) (β:=V)]
      _ = _ := by rw [V_card]
  rw [Nat.card_sigma,hcard] at h
  simp_rw [ordTriple_card,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
  rw [←Nat.card_eq_fintype_card] at h
  have hh : q^4*(q^4*q^4) ≤ (2*q^6)*(q^2*(q^2-1)*(q^2-q)) := by decide +kernel
  exact Nat.le_of_mul_le_mul_right (h.trans hh) (by decide)

theorem graphGeo_inj : Function.Injective (fun x : K×K×K => graphGeo x.1 x.2.1 x.2.2) := by
  intro x y h
  have hh := graphPlane_unique (congrArg Subtype.val h)
  exact Prod.ext hh.1 (Prod.ext hh.2.1 hh.2.2)

theorem affine_plane_lower : q^6 ≤ Nat.card (GeoFlat 2) := by
  have h := Nat.card_le_card_of_injective _ graphGeo_inj
  have hcard : Nat.card (K×K×K) = q^2*(q^2*q^2) := by
    calc
      Nat.card (K×K×K) = Nat.card K * Nat.card (K×K) := Nat.card_prod _ _
      _ = Nat.card K * (Nat.card K*Nat.card K) := by rw [Nat.card_prod (α:=K) (β:=K)]
      _ = _ := by rw [K_card]
  rw [hcard] at h
  have hq : q^6 = q^2*(q^2*q^2) := by decide +kernel
  rwa [←hq] at h

#print axioms affine_plane_upper
#print axioms affine_plane_lower
end ChainChar
