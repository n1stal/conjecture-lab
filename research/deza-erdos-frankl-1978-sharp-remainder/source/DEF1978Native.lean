module
public import DEF1978Product
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section
noncomputable section
namespace DezaErdosFrankl1978

/-- Map an actual family by an injection on its ground elements, preserving
every cardinality and every intersection. -/
def mapFamily {α β : Type*} (e : α ↪ β) (F : Finset (Finset α)) :
    Finset (Finset β) :=
  F.map ⟨Finset.map e,Finset.map_injective e⟩

@[simp] theorem mapFamily_card {α β : Type*} (e : α ↪ β)
    (F : Finset (Finset α)) : (mapFamily e F).card=F.card := by
  simp [mapFamily]

theorem mapFamily_uniform {α β : Type*} (e : α ↪ β)
    {k : ℕ} {F : Finset (Finset α)} (hu : Uniform k F) :
    Uniform k (mapFamily e F) := by
  intro A hA
  obtain ⟨B,hB,rfl⟩ := Finset.mem_map.mp hA
  change (B.map e).card=k
  rw [Finset.card_map]
  exact hu B hB

theorem mapFamily_tripleGood {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ↪ β) {L : Finset ℕ} {F : Finset (Finset α)}
    (hg : TripleGood L F) : TripleGood L (mapFamily e F) := by
  intro A hA B hB C hC hAB hAC hBC
  obtain ⟨A',ha,rfl⟩ := Finset.mem_map.mp hA
  obtain ⟨B',hb,rfl⟩ := Finset.mem_map.mp hB
  obtain ⟨C',hc,rfl⟩ := Finset.mem_map.mp hC
  have hab : A'≠B' := fun h => hAB (congrArg (Finset.map e) h)
  have hac : A'≠C' := fun h => hAC (congrArg (Finset.map e) h)
  have hbc : B'≠C' := fun h => hBC (congrArg (Finset.map e) h)
  change ((A'.map e)∩(B'.map e)).card∈L ∨
    ((A'.map e)∩(C'.map e)).card∈L ∨ ((B'.map e)∩(C'.map e)).card∈L
  simpa only [←Finset.map_inter,Finset.card_map] using hg A' ha B' hb C' hc hab hac hbc

/-- Reindex the actual finite ground by Fin(8+2m); the auxiliary special and
regular block types impose no restriction on the original uniform family. -/
def nativeFamily (m r : ℕ) : Finset (Finset (Fin (8+2*m))) :=
  mapFamily (((Fintype.equivFin (Ground m)).trans (finCongr (ground_card m))).toEmbedding)
    (family m r)

theorem nativeFamily_uniform (m r : ℕ) : Uniform (2*r+2) (nativeFamily m r) :=
  mapFamily_uniform _ (family_uniform m r)

theorem nativeFamily_tripleGood (m r : ℕ) : TripleGood (allowedEven r) (nativeFamily m r) :=
  mapFamily_tripleGood _ (family_tripleGood m r)

@[simp] theorem nativeFamily_card (m r : ℕ) :
    (nativeFamily m r).card=(family m r).card := by simp [nativeFamily]

end DezaErdosFrankl1978
