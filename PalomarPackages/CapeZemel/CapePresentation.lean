module
public import CapePairLayer
@[expose] public section
open Finset
namespace CapeZemel
noncomputable section
variable {n:ℕ}

def restrictReps (w:Equiv.Perm (Fin n)) (S D:Column n) (r k l:ℕ)
    (Z:Submodule ℚ (Layer S r→ℚ)) :
    Z→ₗ[ℚ](AllowedReps w S D r k l→ℚ) where
  toFun f B:=f.val B.val
  map_add' f g:=by funext B; rfl
  map_smul' c f:=by funext B; rfl

theorem presentation_dimension_lt (w:Equiv.Perm (Fin n)) (S D:Column n) (r k l:ℕ)
    (hkl:k<l) :
    Module.finrank ℚ (supportedLayer w S D r k l)=Fintype.card (AllowedReps w S D r k l) := by
  classical
  let Z:=supportedLayer w S D r k l
  let F:=restrictReps w S D r k l Z
  have hinj:Function.Injective F:=by
    intro f g he
    apply Subtype.ext
    funext B
    by_cases hB:allowedLayer w S D r k l B
    · let X:AllowedReps w S D r k l:=⟨B,hB,Or.inl hkl⟩
      exact congrFun he X
    · exact ((supportedLayer_iff w S D r k l f.val).mp f.property B hB).trans
        ((supportedLayer_iff w S D r k l g.val).mp g.property B hB).symm
  have hsur:Function.Surjective F:=by
    intro g
    let f:Layer S r→ℚ:=fun B=>if hB:allowedLayer w S D r k l B then g ⟨B,hB,Or.inl hkl⟩ else 0
    have hf:f∈Z:=by
      apply (supportedLayer_iff w S D r k l f).mpr
      intro B hB
      exact dite_eq_right hB
    refine ⟨⟨f,hf⟩,?_⟩
    funext B
    change f B.val=g B
    dsimp [f]
    rw [dite_eq_left B.property.1]
  let e:=LinearEquiv.ofBijective F ⟨hinj,hsur⟩
  rw [e.finrank_eq,Module.finrank_fintype_fun_eq_card]

theorem presentation_dimension_eq (w:Equiv.Perm (Fin n)) (S D:Column n) (r k:ℕ)
    (hSD:Disjoint D S) (hk:D.card+r=k) (hS:S.card=2*r) :
    Module.finrank ℚ ↥(supportedLayer w S D r k k⊓complementEig S r hS)=
      Fintype.card (AllowedReps w S D r k k) := by
  classical
  let Z:=supportedLayer w S D r k k⊓complementEig S r hS
  let F:=restrictReps w S D r k k Z
  have hallowed (B:Layer S r) : allowedLayer w S D r k k (complementLayer S r hS B) ↔
      allowedLayer w S D r k k B := allowedLayer_complement w hSD hk hS B
  have hrep (B:Layer S r) : ¬IsRep S k k B.val → IsRep S k k (complementLayer S r hS B).val := by
    intro hn
    have hne:S.Nonempty:=by
      by_contra h0
      have he:S=∅:=not_nonempty_iff_eq_empty.mp h0
      apply hn
      right
      intro a ha _
      exact False.elim (h0 ⟨a,ha⟩)
    exact (rep_complement hne B.val).mpr hn
  have hsquare:(-1:ℚ)^r*(-1:ℚ)^r=1:=by rw [←pow_add,←two_mul,pow_mul]; norm_num
  have hinj:Function.Injective F:=by
    intro f g he
    apply Subtype.ext
    funext B
    by_cases hB:allowedLayer w S D r k k B
    · by_cases hr:IsRep S k k B.val
      · exact congrFun he ⟨B,hB,hr⟩
      · let C:=complementLayer S r hS B
        let X:AllowedReps w S D r k k:=⟨C,(hallowed B).mpr hB,hrep B hr⟩
        have hh:f.val C=g.val C:=congrFun he X
        have h1:=f.property.2 C
        have h2:=g.property.2 C
        change f.val (complementLayer S r hS C)=_ at h1
        change g.val (complementLayer S r hS C)=_ at h2
        rw [complement_invol] at h1 h2
        rw [h1,h2,hh]
    · exact ((supportedLayer_iff w S D r k k f.val).mp f.property.1 B hB).trans
        ((supportedLayer_iff w S D r k k g.val).mp g.property.1 B hB).symm
  have hsur:Function.Surjective F:=by
    intro g
    let f:Layer S r→ℚ:=fun B=>if hB:allowedLayer w S D r k k B then
      if hr:IsRep S k k B.val then g ⟨B,hB,hr⟩ else
        (-1:ℚ)^r*g ⟨complementLayer S r hS B,(hallowed B).mpr hB,hrep B hr⟩
      else 0
    have hf1:f∈supportedLayer w S D r k k:=by
      apply (supportedLayer_iff w S D r k k f).mpr
      intro B hB
      exact dite_eq_right hB
    have hf2:f∈complementEig S r hS:=by
      intro B
      let C:=complementLayer S r hS B
      change f C=(-1:ℚ)^r*f B
      have hC:complementLayer S r hS C=B:=complement_invol S r hS B
      by_cases hb:allowedLayer w S D r k k B
      · have hc:allowedLayer w S D r k k C:=(hallowed B).mpr hb
        by_cases hN:S.Nonempty
        · by_cases hr:IsRep S k k B.val
          · have hcr:¬IsRep S k k C.val:=by
              change ¬IsRep S k k (S\B.val)
              rw [rep_complement hN B.val]
              exact not_not_intro hr
            dsimp only [f]
            rw [dite_eq_left hc,dite_eq_right hcr,dite_eq_left hb,dite_eq_left hr]
            congr 1
            apply congrArg g
            apply Subtype.ext
            exact hC
          · have hcr:IsRep S k k C.val:=hrep B hr
            dsimp only [f]
            rw [dite_eq_left hc,dite_eq_left hcr,dite_eq_left hb,dite_eq_right hr,←mul_assoc,hsquare,one_mul]
        · have he:S=∅:=not_nonempty_iff_eq_empty.mp hN
          have hr0:r=0:=by have hs:=hS; rw [he,card_empty] at hs; omega
          have hb0:B.val=∅:=card_eq_zero.mp ((layer_card B).trans hr0)
          have hc0:C.val=∅:=card_eq_zero.mp ((layer_card C).trans hr0)
          have hCB:C=B:=Subtype.ext (hc0.trans hb0.symm)
          rw [hCB]
          simp [hr0]
      · have hc:¬allowedLayer w S D r k k C:=fun h=>(hb ((hallowed B).mp h))
        dsimp only [f]
        rw [dite_eq_right hb,dite_eq_right hc,mul_zero]
    refine ⟨⟨f,hf1,hf2⟩,?_⟩
    funext B
    change f B.val=g B
    dsimp only [f]
    rw [dite_eq_left B.property.1,dite_eq_left B.property.2]
  let e:=LinearEquiv.ofBijective F ⟨hinj,hsur⟩
  rw [e.finrank_eq,Module.finrank_fintype_fun_eq_card]

#print axioms presentation_dimension_lt
#print axioms presentation_dimension_eq
end
end CapeZemel
