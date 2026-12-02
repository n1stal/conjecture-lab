module
public import QuantumIsometry
@[expose] public section
namespace QuantumCover
noncomputable section
open Finset LinearMap
set_option linter.unusedSectionVars false
variable {E:Type*} [AddCommGroup E] [Module K E] [Module.Finite K E] [Finite E]
def FormPair (B:LinearMap.BilinForm K E) := {p:E×E // B p.1 p.2=1}
instance formPairFinite (B:LinearMap.BilinForm K E) : Finite (FormPair B) :=
  Finite.of_injective Subtype.val Subtype.val_injective
lemma pair_nonzero {B:LinearMap.BilinForm K E} (p:FormPair B) : p.1.1≠0 := by
  intro h
  have he:=p.2
  rw [h,LinearMap.BilinForm.zero_left] at he
  exact zero_ne_one he
def pairMap (e f:E) : K×K→ₗ[K] E :=
  (LinearMap.fst K K K).smulRight e+(LinearMap.snd K K K).smulRight f
lemma pairMap_apply (e f:E) (p:K×K) : pairMap e f p=p.1 • e+p.2 • f := rfl
lemma pairMap_injective (B:LinearMap.BilinForm K E) (ha:B.IsAlt) {e f:E} (h:B e f=1) :
    Function.Injective (pairMap e f) := by
  intro p q hq
  have hd:=congrArg (fun v:E=>B e v) hq
  have hd':=congrArg (fun v:E=>B f v) hq
  have hs:B f e=1:=by rwa [alt_symm B ha]
  simp [pairMap_apply,LinearMap.BilinForm.add_right,ha.self_eq_zero,h,hs] at hd hd'
  exact Prod.ext hd' hd
def pairSpace (e f:E) : Submodule K E := LinearMap.range (pairMap e f)
lemma pairSpace_left (e f:E) : e∈pairSpace e f := ⟨(1,0),by simp [pairMap_apply]⟩
lemma pairSpace_right (e f:E) : f∈pairSpace e f := ⟨(0,1),by simp [pairMap_apply]⟩
lemma pairSpace_dim (B:LinearMap.BilinForm K E) (ha:B.IsAlt) {e f:E} (h:B e f=1) :
    Module.finrank K (pairSpace e f)=2 := by
  unfold pairSpace
  rw [LinearMap.finrank_range_of_inj (pairMap_injective B ha h),Module.finrank_prod]
  simp
lemma pairSpace_nd (B:LinearMap.BilinForm K E) (ha:B.IsAlt) {e f:E} (h:B e f=1) :
    (B.restrict (pairSpace e f)).Nondegenerate := by
  have hs:B f e=1:=by rwa [alt_symm B ha]
  constructor
  · rintro ⟨x,hx⟩ hzero
    obtain ⟨p,rfl⟩:=hx
    have he:=hzero ⟨e,pairSpace_left e f⟩
    have hf:=hzero ⟨f,pairSpace_right e f⟩
    change B (pairMap e f p) e=0 at he
    change B (pairMap e f p) f=0 at hf
    simp [pairMap_apply,ha.self_eq_zero,h,hs] at he hf
    apply Subtype.ext
    simp [pairMap_apply,he,hf]
  · rintro ⟨x,hx⟩ hzero
    obtain ⟨p,rfl⟩:=hx
    have he:=hzero ⟨e,pairSpace_left e f⟩
    have hf:=hzero ⟨f,pairSpace_right e f⟩
    change B e (pairMap e f p)=0 at he
    change B f (pairMap e f p)=0 at hf
    simp [pairMap_apply,LinearMap.BilinForm.add_right,ha.self_eq_zero,h,hs] at he hf
    apply Subtype.ext
    simp [pairMap_apply,he,hf]
lemma complement_nd (B:LinearMap.BilinForm K E) (hB:B.Nondegenerate) (hrefl:B.IsRefl)
    (P:Submodule K E) (hP:(B.restrict P).Nondegenerate) :
    (B.restrict (B.orthogonal P)).Nondegenerate := by
  apply (B.restrict_nondegenerate_iff_isCompl_orthogonal hrefl).mpr
  rw [B.orthogonal_orthogonal hB hrefl]
  exact (B.isCompl_orthogonal_of_restrict_nondegenerate hrefl hP).symm
lemma orthPair_form (B:LinearMap.BilinForm K E) (hrefl:B.IsRefl) (P:Submodule K E)
    (p q:P×B.orthogonal P) :
    B ((p.1:E)+(p.2:E)) ((q.1:E)+(q.2:E)) =
      B.restrict P p.1 q.1+B.restrict (B.orthogonal P) p.2 q.2 := by
  have h1:B p.1 q.2=0:=q.2.2 _ p.1.2
  have h2:B p.2 q.1=0:=hrefl q.1 p.2 (p.2.2 _ q.1.2)
  change _=B p.1 q.1+B p.2 q.2
  simp [LinearMap.BilinForm.add_right,h1,h2]
def extendOrthIso (B:LinearMap.BilinForm K E) (hrefl:B.IsRefl) (P:Submodule K E)
    (hP:(B.restrict P).Nondegenerate) (O:FormIso (B.restrict (B.orthogonal P))) : FormIso B := by
  let W:=B.orthogonal P
  let hC:=B.isCompl_orthogonal_of_restrict_nondegenerate hrefl hP
  let e:=Submodule.prodEquivOfIsCompl P W hC
  let g: (P×W)≃ₗ[K] (P×W) := (LinearEquiv.refl K P).prodCongr O.1
  refine ⟨e.symm.trans (g.trans e),?_⟩
  intro x y
  let xp:=e.symm x
  let yp:=e.symm y
  have hx:(xp.1:E)+(xp.2:E)=x:=e.apply_symm_apply x
  have hy:(yp.1:E)+(yp.2:E)=y:=e.apply_symm_apply y
  change B ((xp.1:E)+(O.1 xp.2:E)) ((yp.1:E)+(O.1 yp.2:E))=B x y
  have h1:=orthPair_form B hrefl P (xp.1,O.1 xp.2) (yp.1,O.1 yp.2)
  dsimp at h1
  rw [h1,O.2,←hx,←hy,orthPair_form B hrefl P xp yp]
lemma extendOrthIso_left (B:LinearMap.BilinForm K E) (hrefl:B.IsRefl) (P:Submodule K E)
    (hP:(B.restrict P).Nondegenerate) (O:FormIso (B.restrict (B.orthogonal P))) (p:P) :
    (extendOrthIso B hrefl P hP O).1 p=p := by
  simp [extendOrthIso,Submodule.coe_prodEquivOfIsCompl']
lemma extendOrthIso_right (B:LinearMap.BilinForm K E) (hrefl:B.IsRefl) (P:Submodule K E)
    (hP:(B.restrict P).Nondegenerate) (O:FormIso (B.restrict (B.orthogonal P))) (w:B.orthogonal P) :
    (extendOrthIso B hrefl P hP O).1 w=O.1 w := by
  simp [extendOrthIso,Submodule.coe_prodEquivOfIsCompl']
lemma extendOrthIso_injective (B:LinearMap.BilinForm K E) (hrefl:B.IsRefl) (P:Submodule K E)
    (hP:(B.restrict P).Nondegenerate) : Function.Injective (extendOrthIso B hrefl P hP) := by
  intro O Q h
  apply Subtype.ext
  ext w
  have he:=congrArg (fun p:FormIso B=>p.1 (w:E)) h
  rw [extendOrthIso_right,extendOrthIso_right] at he
  exact he
#print axioms pairSpace_nd
#print axioms extendOrthIso_injective
end
end QuantumCover
