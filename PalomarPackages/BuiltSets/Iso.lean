module
public import Basic
public import Mathlib.Order.Hom.Set
@[expose] public section
open Finset
namespace BuiltSets
variable {L:Type} [Lattice L] [OrderBot L] [DecidableEq L]
variable {F:Finset L} {x:L}

def Coord (F:Finset L):Type := {p:L→L // ∀ f, p f≤if f∈F then f else ⊥}

instance : LE (Coord F) :=⟨fun a b=>∀f,a.val f≤b.val f⟩
instance : PartialOrder (Coord F) where
  le_refl u f :=le_rfl
  le_trans u v w h k f :=(h f).trans (k f)
  le_antisymm u v h k :=Subtype.ext (funext fun f=>le_antisymm (h f) (k f))

def Product (F:Finset L):Type := ∀f:{a:L//a∈F},Set.Iic f.val

instance : LE (Product F) :=⟨fun a b=>∀ f,(a f).val≤(b f).val⟩
instance : PartialOrder (Product F) where
  le_refl u f :=le_rfl
  le_trans u v w h k f :=(h f).trans (k f)
  le_antisymm u v h k :=funext (fun f=>Subtype.ext (le_antisymm (h f) (k f)))

def coordToProd (F:Finset L):Coord F ≃o Product F where
  toFun p f :=⟨p.val f.val,by
    have h:=p.property f.val
    rwa [ite_eq_left f.property] at h⟩
  invFun p :=⟨fun f=>if hf:f∈F then (p ⟨f,hf⟩).val else ⊥,by
    intro f
    by_cases h:f∈F
    · change (if hf:f∈F then (p ⟨f,hf⟩).val else ⊥) ≤ (if f∈F then f else ⊥)
      rw [dite_eq_left h,ite_eq_left h]; exact (p ⟨f,h⟩).property
    · change (if hf:f∈F then (p ⟨f,hf⟩).val else ⊥) ≤ (if f∈F then f else ⊥)
      rw [dite_eq_right h,ite_eq_right h]⟩
  left_inv p :=by
    apply Subtype.ext; funext f
    change (if _hf:f∈F then p.val f else ⊥)=p.val f
    split_ifs with hf
    · rfl
    · have hh:=p.property f
      rw [ite_eq_right hf] at hh
      exact (le_bot_iff.mp hh).symm
  right_inv p :=by funext f;apply Subtype.ext; simp [f.property]
  map_rel_iff' :=by
    intro a b
    change (∀f:{j:L//j∈F},a.val f.val≤b.val f.val) ↔ (∀f,a.val f≤b.val f)
    constructor
    · intro h f
      by_cases hf:f∈F
      · exact h ⟨f,hf⟩
      · have ha:=a.property f
        rw [ite_eq_right hf] at ha
        exact ha.trans bot_le
    · exact fun h f=>h f.val

/-- Literal product of the factor intervals, with canonical join map. -/
def CanonicalDecomp (x:L) (F:Finset L):Prop :=
  (∀f∈F,f≤x) ∧ ∃e:Coord F ≃o Set.Iic x,∀p,(e p).val=F.sup p.val

def BuildingViaIso (G:Finset L):Prop :=
  ⊥∉G ∧ ∀x:L,CanonicalDecomp x (factors G x)

def project (F:Finset L) (z:L):Coord F :=
  ⟨fun f=>if f∈F then z⊓f else ⊥,by intro f;change (if f∈F then z⊓f else ⊥)≤(if f∈F then f else ⊥); split_ifs <;> simp⟩

theorem coord_bound (p:Coord F) {f:L} (hf:f∈F):p.val f≤f:=by
  have h:=p.property f
  rwa [ite_eq_left hf] at h

theorem coord_outside (p:Coord F) {f:L} (hf:f∉F):p.val f=⊥:=by
  have h:=p.property f
  rw [ite_eq_right hf] at h
  exact le_bot_iff.mp h

def decomp_iso (h:Decomp x F):Coord F≃o Set.Iic x where
  toFun p :=⟨F.sup p.val,Finset.sup_le (fun f hf=>(coord_bound p hf).trans (h.1 f hf))⟩
  invFun z :=project F z.val
  left_inv p :=by
    apply Subtype.ext;funext f
    change (if f∈F then (F.sup p.val)⊓f else ⊥)=p.val f
    split_ifs with hf
    · exact h.2.2 p.val (fun g hg=>coord_bound p hg) f hf
    · exact (coord_outside p hf).symm
  right_inv z :=by
    apply Subtype.ext
    change (F.sup fun f=>if f∈F then z.val⊓f else ⊥)=z.val
    calc
      _ = F.sup (fun f=>z.val⊓f) :=by apply sup_congr rfl;intro f hf;rw [ite_eq_left hf]
      _ = z.val :=h.2.1 z.val z.property
  map_rel_iff' :=by
    intro p q
    change F.sup p.val≤F.sup q.val ↔ ∀f,p.val f≤q.val f
    constructor
    · intro hp f
      by_cases hf:f∈F
      · rw [←h.2.2 p.val (fun g hg=>coord_bound p hg) f hf,
            ←h.2.2 q.val (fun g hg=>coord_bound q hg) f hf]
        exact inf_le_inf_right f hp
      · rw [coord_outside p hf,coord_outside q hf]
    · intro hp
      apply Finset.sup_le
      intro f hf
      exact (hp f).trans (le_sup (f:=q.val) hf)

theorem decomp_iff_canonical:Decomp x F ↔ CanonicalDecomp x F :=by
  constructor
  · intro h; exact ⟨h.1,decomp_iso h,fun p=>rfl⟩
  · rintro ⟨hF,e,he⟩
    have proj (p:Coord F) (f:L) (hf:f∈F) : (F.sup p.val)⊓f=p.val f :=by
      let s:Coord F:=⟨fun g=>if g=f then f else ⊥,by
        intro g
        by_cases hg:g=f
        · subst g; simp [hf]
        · simp [hg]⟩
      have hss:F.sup s.val=f :=by
        apply le_antisymm
        · apply Finset.sup_le;intro g hg
          change (if g=f then f else ⊥)≤f
          split_ifs <;> simp
        · have hh:=le_sup (f:=s.val) hf
          simpa [s] using hh
      let z:Set.Iic x:=⟨F.sup p.val⊓f,inf_le_right.trans (hF f hf)⟩
      let r:=e.symm z
      have hr:F.sup r.val=z.val:=by rw [←he,e.apply_symm_apply]
      have hrp:r≤p:=by
        rw [←e.map_rel_iff]
        change e (e.symm z)≤e p
        rw [e.apply_symm_apply]
        change z.val≤(e p).val
        rw [he]
        exact inf_le_left
      have hrs:r≤s:=by
        rw [←e.map_rel_iff]
        change e (e.symm z)≤e s
        rw [e.apply_symm_apply]
        change z.val≤(e s).val
        rw [he,hss]
        exact inf_le_right
      apply le_antisymm
      · change z.val≤p.val f
        rw [←hr]
        apply Finset.sup_le;intro g hg
        by_cases hgf:g=f
        · subst g;exact hrp f
        · have hh:=hrs g
          change r.val g≤(if g=f then f else ⊥) at hh
          rw [ite_eq_right hgf] at hh
          exact hh.trans bot_le
      · exact le_inf (le_sup (f:=p.val) hf) (coord_bound p hf)
    refine ⟨hF,?_,fun p hp f hf=>?_⟩
    · intro z hz
      let zz:Set.Iic x:=⟨z,hz⟩
      let r:=e.symm zz
      have hr:F.sup r.val=z:=by rw [←he,e.apply_symm_apply]
      conv_rhs => rw [←hr]
      apply sup_congr rfl
      intro f hf
      rw [←hr,proj r f hf]
    · let q:Coord F:=⟨fun g=>if g∈F then p g else ⊥,by
        intro g
        change (if g∈F then p g else ⊥)≤(if g∈F then g else ⊥)
        split_ifs with hg
        · exact hp g hg
        · exact le_rfl⟩
      have heq:F.sup q.val=F.sup p:=by
        apply sup_congr rfl;intro g hg;change (if g∈F then p g else ⊥)=p g;rw [ite_eq_left hg]
      have hh:=proj q f hf
      rw [heq] at hh
      change F.sup p⊓f=(if f∈F then p f else ⊥) at hh
      rwa [ite_eq_left hf] at hh

theorem building_iff_iso (G:Finset L):Building G↔BuildingViaIso G :=by
  unfold Building BuildingViaIso
  exact and_congr_right fun _=>forall_congr' (fun _=>decomp_iff_canonical)

#print axioms building_iff_iso
end BuiltSets
