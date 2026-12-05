module
public import SSGraphPatterns
public import Mathlib.Data.Fin.Rev
public import Mathlib.Logic.Equiv.Prod

@[expose] public section
namespace SSGraphIntersections
open scoped Classical

lemma embedded_relabel {n:ℕ} {α:Type} {H:Graph n} {f:α↪Vtx n} {R:α→α→Prop}
    (h:Embedded H f R) (ρ:α≃α)
    (hρ:∀a b,R (ρ a) (ρ b)↔R a b) :
    Embedded H (ρ.toEmbedding.trans f) R := by
  intro u v
  constructor
  · intro huv
    obtain ⟨a,b,ha,hb,hrel⟩:=(h u v).mp huv
    refine ⟨ρ.symm a,ρ.symm b,?_,?_,?_⟩
    · change f (ρ (ρ.symm a))=u
      simpa using ha
    · change f (ρ (ρ.symm b))=v
      simpa using hb
    · apply (hρ _ _).mp
      simpa using hrel
  · rintro ⟨a,b,ha,hb,hrel⟩
    exact (h u v).mpr ⟨ρ a,ρ b,ha,hb,(hρ a b).mpr hrel⟩

def flipSecond (k:ℕ) : (Fin k×Fin k)≃(Fin k×Fin k) :=
  Equiv.prodCongr (Equiv.refl _) Fin.revPerm

def swapAxes (k:ℕ) : (Fin k×Fin k)≃(Fin k×Fin k) :=
  Equiv.prodComm _ _

@[simp] lemma flipSecond_apply {k:ℕ} (a:Fin k×Fin k) :
    flipSecond k a=(a.1,a.2.rev) := rfl

@[simp] lemma swapAxes_apply {k:ℕ} (a:Fin k×Fin k) :
    swapAxes k a=(a.2,a.1) := rfl

lemma pathRel_flip {k:ℕ} (a b:Fin k×Fin k) :
    PathRel k (flipSecond k a) (flipSecond k b)↔PathRel k a b := by
  have ha:=a.2.isLt
  have hb:=b.2.isLt
  simp only [PathRel,LineRel,flipSecond_apply,Fin.val_rev]
  omega

lemma gridRel_flip {k:ℕ} (a b:Fin k×Fin k) :
    GridRel k (flipSecond k a) (flipSecond k b)↔GridRel k a b := by
  simp only [GridRel]
  rw [pathRel_flip]
  simp only [VertRel,flipSecond_apply,Fin.rev_inj]

lemma gridRel_swap {k:ℕ} (a b:Fin k×Fin k) :
    GridRel k (swapAxes k a) (swapAxes k b)↔GridRel k a b := by
  simp [GridRel,PathRel,VertRel,or_comm]

end SSGraphIntersections
