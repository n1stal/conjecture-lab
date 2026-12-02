module
public import QuantumNumbers
@[expose] public section
namespace QuantumCover
noncomputable section
open Finset LinearMap
set_option linter.unusedSectionVars false
universe u
variable {V:Type u} [fV:Fintype V] [dV:DecidableEq V]

def completeCoverN (G:SimpleGraph V) (k:ℕ):Prop :=
  ∃ m:Fin k→Setting V,(⨆ i,graphTest G (m i))=⊤

def completeTwoFamily {k:ℕ} (m:Fin k→Setting V):Prop :=
  ∀ v,∃ a b:Fin 3,∀ i,m i v=a∨m i v=b

def completeTwoCoverN (G:SimpleGraph V) (k:ℕ):Prop :=
  ∃ m:Fin k→Setting V,(⨆ i,graphTest G (m i))=⊤ ∧ completeTwoFamily m

theorem coverN_complete_iff (G:SimpleGraph V) (k:ℕ):
    coverN G k ↔ completeCoverN G k := by
  constructor
  · rintro ⟨m,hm⟩
    refine ⟨fun i=>fillDefault (m i),?_⟩
    apply top_unique
    rw [←hm]
    apply iSup_mono
    intro i
    apply partial_extend_mono
    intro v t h
    simp [fillDefault,h]
  · rintro ⟨m,hm⟩
    exact ⟨fun i=>allComplete (m i),by simpa only [partialTest_complete] using hm⟩

theorem twoCoverN_complete_iff (G:SimpleGraph V) (k:ℕ):
    twoCoverN G k ↔ completeTwoCoverN G k := by
  classical
  constructor
  · rintro ⟨m,hm,h⟩
    let a:V→Fin 3:=fun v=>Classical.choose (h v)
    let b:V→Fin 3:=fun v=>Classical.choose (Classical.choose_spec (h v))
    have hab:∀v i t,m i v=some t→t=a v∨t=b v:=
      fun v=>Classical.choose_spec (Classical.choose_spec (h v))
    let M:Fin k→Setting V:=fun i v=>(m i v).getD (a v)
    refine ⟨M,?_,?_⟩
    · apply top_unique
      rw [←hm]
      apply iSup_mono
      intro i
      apply partial_extend_mono
      intro v t ht
      simp [M,ht]
    · intro v
      refine ⟨a v,b v,?_⟩
      intro i
      cases hmi:m i v with
      | none=>simp [M,hmi]
      | some t=>simpa [M,hmi] using hab v i t hmi
  · rintro ⟨m,hm,h⟩
    refine ⟨fun i=>allComplete (m i),by simpa only [partialTest_complete] using hm,?_⟩
    intro v
    obtain ⟨a,b,hab⟩:=h v
    refine ⟨a,b,?_⟩
    intro i t ht
    have he:m i v=t:=by simpa [allComplete] using ht
    rw [←he]
    exact hab i

theorem localCoverNumber_complete (G:SimpleGraph V):
    localCoverNumber G=sInf {k|completeCoverN G k} := by
  unfold localCoverNumber
  congr 1
  ext k
  exact coverN_complete_iff G k

theorem localTwoCoverNumber_complete (G:SimpleGraph V):
    localTwoCoverNumber G=sInf {k|completeTwoCoverN G k} := by
  unfold localTwoCoverNumber
  congr 1
  ext k
  exact twoCoverN_complete_iff G k

#print axioms localCoverNumber_complete
#print axioms localTwoCoverNumber_complete
end
end QuantumCover
