module
public import QuantumCount
@[expose] public section
namespace QuantumCover
noncomputable section
open Finset LinearMap
set_option linter.unusedSectionVars false
variable {E:Type*} [AddCommGroup E] [Module K E] [Module.Finite K E] [Finite E]
def FormIso (B:LinearMap.BilinForm K E) :=
  {O:E≃ₗ[K] E // ∀ x y,B (O x) (O y)=B x y}
instance formIsoFinite (B:LinearMap.BilinForm K E) : Finite (FormIso B) :=
  Finite.of_injective (fun O:FormIso B=>(O.1:E→E))
    (fun _ _ h=>Subtype.ext (LinearEquiv.ext (congrFun h)))
def isoId (B:LinearMap.BilinForm K E) : FormIso B := ⟨LinearEquiv.refl K E,fun _ _=>rfl⟩
def isoTrans {B:LinearMap.BilinForm K E} (f g:FormIso B) : FormIso B :=
  ⟨f.1.trans g.1,fun x y=>by change B (g.1 (f.1 x)) (g.1 (f.1 y))=B x y;rw [g.2,f.2]⟩
lemma isoTrans_apply {B:LinearMap.BilinForm K E} (f g:FormIso B) (x:E) :
    (isoTrans f g).1 x=g.1 (f.1 x) := rfl
lemma add_self_zmod (x:E) : x+x=0 := by
  rw [←one_smul K x,←add_smul,zmod2_add_self,zero_smul]
lemma alt_symm (B:LinearMap.BilinForm K E) (hB:B.IsAlt) (x y:E) : B x y=B y x := by
  have h:=hB.neg_eq x y
  have he:-B x y=B x y := by
    apply neg_eq_of_add_eq_zero_right
    exact zmod2_add_self _
  rwa [he] at h
def transvectionLin (B:LinearMap.BilinForm K E) (v:E) : E→ₗ[K] E :=
  LinearMap.id + (B v).smulRight v
lemma transvectionLin_apply (B:LinearMap.BilinForm K E) (v x:E) :
    transvectionLin B v x=x+B v x • v := rfl
lemma transvectionLin_inv (B:LinearMap.BilinForm K E) (hB:B.IsAlt) (v x:E) :
    transvectionLin B v (transvectionLin B v x)=x := by
  simp only [transvectionLin_apply,LinearMap.BilinForm.add_right,LinearMap.BilinForm.smul_right,hB.self_eq_zero,mul_zero,add_zero]
  rw [add_assoc,←add_smul,zmod2_add_self,zero_smul,add_zero]
def transvection (B:LinearMap.BilinForm K E) (hB:B.IsAlt) (v:E) : FormIso B :=
  ⟨{ transvectionLin B v with
    invFun:=transvectionLin B v
    left_inv:=transvectionLin_inv B hB v
    right_inv:=transvectionLin_inv B hB v },by
      intro x y
      change B (transvectionLin B v x) (transvectionLin B v y)=B x y
      simp only [transvectionLin_apply,LinearMap.BilinForm.add_left,LinearMap.BilinForm.add_right,
        LinearMap.BilinForm.smul_left,LinearMap.BilinForm.smul_right,hB.self_eq_zero,mul_zero,add_zero]
      rw [alt_symm B hB x v]
      have h:B v x*B v y+B v y*B v x=0:=by rw [mul_comm (B v y),zmod2_add_self]
      rw [add_assoc,h,add_zero]⟩
lemma transvection_apply (B:LinearMap.BilinForm K E) (hB:B.IsAlt) (v x:E) :
    (transvection B hB v).1 x=x+B v x • v := rfl
lemma value_one_of_ne_zero {a:K} (ha:a≠0) : a=1 := by
  exact (show ∀ a:K,a≠0→a=1 by decide) a ha
lemma pairing_one_exists (B:LinearMap.BilinForm K E) (hB:B.Nondegenerate) {x:E} (hx:x≠0) :
    ∃ y,B x y=1 := by
  by_contra! h
  have he:∀ y,B x y=0:=fun y=>by
    by_contra hn
    exact h y (value_one_of_ne_zero hn)
  exact hx (hB.1 x he)
lemma two_pairings_exist (B:LinearMap.BilinForm K E) (hB:B.Nondegenerate)
    {x y:E} (hx:x≠0) (hy:y≠0) : ∃ z,B x z=1 ∧ B y z=1 := by
  obtain ⟨u,hu⟩:=pairing_one_exists B hB hx
  by_cases h:B y u=1
  · exact ⟨u,hu,h⟩
  obtain ⟨v,hv⟩:=pairing_one_exists B hB hy
  by_cases h':B x v=1
  · exact ⟨v,h',hv⟩
  · have h0:B y u=0:=by by_contra hh;exact h (value_one_of_ne_zero hh)
    have h0':B x v=0:=by by_contra hh;exact h' (value_one_of_ne_zero hh)
    exact ⟨u+v,by simp [LinearMap.BilinForm.add_right,hu,h0'],by simp [LinearMap.BilinForm.add_right,h0,hv]⟩
lemma transvection_pair (B:LinearMap.BilinForm K E) (hB:B.IsAlt) {x y:E}
    (h:B x y=1) : (transvection B hB (x+y)).1 x=y := by
  rw [transvection_apply,LinearMap.BilinForm.add_left,hB.self_eq_zero,alt_symm B hB y x,h,
    zero_add,one_smul,←add_assoc,add_self_zmod,zero_add]
lemma symp_transitive_vec (B:LinearMap.BilinForm K E) (hB:B.Nondegenerate) (ha:B.IsAlt)
    {x y:E} (hx:x≠0) (hy:y≠0) : ∃ O:FormIso B,O.1 x=y := by
  by_cases h:B x y=1
  · exact ⟨transvection B ha (x+y),transvection_pair B ha h⟩
  · obtain ⟨z,hxz,hyz⟩:=two_pairings_exist B hB hx hy
    refine ⟨isoTrans (transvection B ha (x+z)) (transvection B ha (z+y)),?_⟩
    rw [isoTrans_apply,transvection_pair B ha hxz,transvection_pair B ha (by rwa [alt_symm B ha])]
lemma transvection_fixes (B:LinearMap.BilinForm K E) (ha:B.IsAlt) {x y z:E}
    (hxy:B x y=1) (hxz:B x z=1) : (transvection B ha (y+z)).1 x=x := by
  rw [transvection_apply,LinearMap.BilinForm.add_left,alt_symm B ha y x,alt_symm B ha z x,hxy,hxz,zmod2_add_self,zero_smul,add_zero]
lemma symp_transitive_second (B:LinearMap.BilinForm K E) (ha:B.IsAlt) {x y z:E}
    (hxy:B x y=1) (hxz:B x z=1) : ∃ O:FormIso B,O.1 x=x ∧ O.1 y=z := by
  by_cases h:B y z=1
  · exact ⟨transvection B ha (y+z),transvection_fixes B ha hxy hxz,transvection_pair B ha h⟩
  · have h0:B y z=0:=by by_contra hn;exact h (value_one_of_ne_zero hn)
    let w:=y+x
    have hxw:B x w=1:=by simp [w,LinearMap.BilinForm.add_right,hxy,ha.self_eq_zero]
    have hyw:B y w=1:=by rw [show B y w=B y y+B y x by simp [w,LinearMap.BilinForm.add_right],ha.self_eq_zero,alt_symm B ha y x,hxy,zero_add]
    have hwz:B w z=1:=by simp [w,h0,hxz]
    refine ⟨isoTrans (transvection B ha (y+w)) (transvection B ha (w+z)),?_,?_⟩
    · rw [isoTrans_apply,transvection_fixes B ha hxy hxw,transvection_fixes B ha hxw hxz]
    · rw [isoTrans_apply,transvection_pair B ha hyw,transvection_pair B ha hwz]
lemma symp_transitive_pair (B:LinearMap.BilinForm K E) (hB:B.Nondegenerate) (ha:B.IsAlt)
    {e f x y:E} (hef:B e f=1) (hxy:B x y=1) :
    ∃ O:FormIso B,O.1 e=x ∧ O.1 f=y := by
  have he:e≠0:=by intro h;rw [h,LinearMap.BilinForm.zero_left] at hef;exact zero_ne_one hef
  have hx:x≠0:=by intro h;rw [h,LinearMap.BilinForm.zero_left] at hxy;exact zero_ne_one hxy
  obtain ⟨O,hO⟩:=symp_transitive_vec B hB ha he hx
  have hxf:B x (O.1 f)=1:=by rw [←hO,O.2,hef]
  obtain ⟨P,hPx,hPy⟩:=symp_transitive_second B ha hxf hxy
  exact ⟨isoTrans O P,by rw [isoTrans_apply,hO,hPx],by rw [isoTrans_apply,hPy]⟩
#print axioms symp_transitive_pair
end
end QuantumCover
