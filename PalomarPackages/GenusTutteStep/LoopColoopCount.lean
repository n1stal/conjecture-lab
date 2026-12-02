module
public import DualProfile
public import LowerGenus
@[expose] public section
namespace GenusTutteStep
open Classical Finset Matroid
noncomputable section
set_option linter.unusedSectionVars false
variable {E E':Type*} [Fintype E] [DecidableEq E] [Fintype E'] [DecidableEq E']

theorem rankN_singleton_zero_iff (M:Matroid E)(hM:M.E=Set.univ)(e:E):
    rankN M {e}=0 ↔ M.IsLoop e := by
  have hr : M.eRk ({e}:Set E) ≠ ⊤ := ne_top_of_le_ne_top
    ((M.eRank_ne_top_iff).2 inferInstance) (M.eRk_le_eRank _)
  have hzero : (M.eRk ({e}:Set E)).toNat=0 ↔ M.eRk ({e}:Set E)=0 := by
    constructor
    · intro h
      rw [←ENat.natCast_toNat hr,h]; rfl
    · intro h
      rw [h]; rfl
  simpa [rankN,Finset.coe_singleton,Matroid.isLoop_iff] using
    hzero.trans (M.eRk_eq_zero_iff (X:={e}) (by rw [hM]; exact Set.subset_univ _))

def loopEvent (p:Test 1→ℕ×ℕ) : Prop :=
  p (.inl 0)=(1,0)

theorem loop_event_iff (M:Matroid E)(A:Tuple E 1) :
    loopEvent (genusProfile M A) ↔ (A 0).card=1 ∧ rankN M (A 0)=0 := by
  simp [loopEvent,genusProfile,testSet,Prod.mk.injEq]

theorem loop_event_singleton (M:Matroid E)(hM:M.E=Set.univ)
    (A:Tuple E 1)(hA:loopEvent (genusProfile M A)) :
    ∃ e:{e:E // M.IsLoop e}, A 0={e.val} := by
  obtain ⟨h1,h0⟩ := (loop_event_iff M A).mp hA
  obtain ⟨e,he⟩ := card_eq_one.mp h1
  exact ⟨⟨e,(rankN_singleton_zero_iff M hM e).mp (he ▸ h0)⟩,he⟩

def loopEventEquiv (M:Matroid E)(hM:M.E=Set.univ) :
    {e:E // M.IsLoop e} ≃ {A:Tuple E 1 // loopEvent (genusProfile M A)} :=
  Equiv.ofBijective (fun e=>⟨fun _=>{e.val},(loop_event_iff M _).mpr
    ⟨card_singleton _,(rankN_singleton_zero_iff M hM e.val).mpr e.property⟩⟩) (by
    constructor
    · intro e f h
      apply Subtype.ext
      have he:=congrArg (fun A:{A:Tuple E 1 // loopEvent (genusProfile M A)}=>A.val 0) h
      exact singleton_injective he
    · intro A
      obtain ⟨e,he⟩ := loop_event_singleton M hM A.val A.property
      refine ⟨e,Subtype.ext ?_⟩
      funext i
      have hi:i=0:=Subsingleton.elim _ _
      subst i; exact he.symm)

theorem genus_loop_count_eq (M:Matroid E)(M':Matroid E')(hM:M.E=Set.univ)(hM':M'.E=Set.univ)
    {k:ℕ}(hk:0<k)(he:genusTutte M k=genusTutte M' k) :
    Nat.card {e:E // M.IsLoop e}=Nat.card {e:E' // M'.IsLoop e} := by
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show 1≤k by omega)
  subst k
  rw [Nat.card_congr (loopEventEquiv M hM),Nat.card_congr (loopEventEquiv M' hM')]
  exact lower_event_eq M M' hM hM' 1 d (by omega) he loopEvent

theorem genus_coloop_count_eq (M:Matroid E)(M':Matroid E')(hM:M.E=Set.univ)(hM':M'.E=Set.univ)
    {k:ℕ}(hk:0<k)(he:genusTutte M k=genusTutte M' k) :
    Nat.card {e:E // M.IsColoop e}=Nat.card {e:E' // M'.IsColoop e} := by
  exact genus_loop_count_eq M✶ M'✶ (by simpa) (by simpa) hk (genus_dual_eq M M' hM hM' hk he)

#print axioms genus_loop_count_eq
#print axioms genus_coloop_count_eq
end
end GenusTutteStep
