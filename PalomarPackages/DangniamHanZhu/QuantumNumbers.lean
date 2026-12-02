module
public import QuantumPartial
public import Mathlib.Order.SupIndep
@[expose] public section
namespace QuantumCover
noncomputable section
open Finset LinearMap
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
universe u
variable {V:Type u} [fV:Fintype V] [dV:DecidableEq V]

def coverN (G:SimpleGraph V) (k:ℕ):Prop :=
  ∃ m:Fin k→PartialSetting V, (⨆ i, partialTest G (m i))=⊤

def twoFamily {k:ℕ} (m:Fin k→PartialSetting V):Prop :=
  ∀ v,∃ a b:Fin 3,∀ i t,m i v=some t→t=a∨t=b

def twoCoverN (G:SimpleGraph V) (k:ℕ):Prop :=
  ∃ m:Fin k→PartialSetting V,(⨆ i,partialTest G (m i))=⊤ ∧ twoFamily m

def localCoverNumber (G:SimpleGraph V):ℕ:=sInf {k|coverN G k}
def localTwoCoverNumber (G:SimpleGraph V):ℕ:=sInf {k|twoCoverN G k}

def generatorSetting (v:V):Setting V:=fun w=>if w=v then 0 else 1

theorem graphAction_delta (G:SimpleGraph V) (v w:V):graphAction G (delta v) w=adjWeight G w v := by
  classical
  simp [graphAction_apply,delta,Pi.single_apply,mul_ite]

theorem delta_covered (G:SimpleGraph V) (v:V):delta v∈graphTest G (generatorSetting v) := by
  apply (mem_pairTest _ _ _ _).2
  intro w
  change axis (generatorSetting v w) (delta v w) (graphAction G (delta v) w)=0
  by_cases h:w=v
  · subst w
    rw [graphAction_delta]
    simp [axis,generatorSetting,adjWeight]
  · simp [axis,generatorSetting,h,delta]

theorem twoCover_exists (G:SimpleGraph V):twoCoverN G (Fintype.card V) := by
  classical
  let e:=Fintype.equivFin V
  let m:Fin (Fintype.card V)→PartialSetting V:=fun i=>allComplete (generatorSetting (e.symm i))
  refine ⟨m,?_,?_⟩
  · apply top_unique
    intro x _
    rw [vec_linear_expansion x]
    apply Submodule.sum_mem
    intro v _
    apply Submodule.smul_mem
    apply (le_iSup (fun i=>partialTest G (m i)) (e v))
    simp only [m,Equiv.symm_apply_apply,partialTest_complete]
    exact delta_covered G v
  · intro v
    refine ⟨0,1,?_⟩
    intro i t ht
    have he:t=generatorSetting (e.symm i) v:=by simpa [m,allComplete,eq_comm] using ht
    rw [he]
    unfold generatorSetting
    split <;> simp

theorem cover3_of_triple (G:SimpleGraph V) (a b c:PartialSetting V) (h:PartialCovers G a b c):
    coverN G 3 := by
  let m:Fin 3→PartialSetting V:=fun i=>if i=0 then a else if i=1 then b else c
  refine ⟨m,?_⟩
  rw [iSup_fin_three]
  simpa [m,PartialCovers] using h

def padFamily {k l:ℕ} (m:Fin k→PartialSetting V):Fin l→PartialSetting V :=
  fun i=>if h:i.val<k then m ⟨i.val,h⟩ else fun _=>none

theorem pad_at {k l:ℕ} (m:Fin k→PartialSetting V) (h:k≤l) (i:Fin k):
    padFamily (l:=l) m ⟨i.val,lt_of_lt_of_le i.isLt h⟩=m i := by
  simp [padFamily,i.isLt]

theorem pad_cover {k l:ℕ} (G:SimpleGraph V) (m:Fin k→PartialSetting V) (h:k≤l)
    (hc:(⨆ i,partialTest G (m i))=⊤) :
    (⨆ j,partialTest G (padFamily (l:=l) m j))=⊤ := by
  apply top_unique
  rw [←hc]
  apply iSup_le
  intro i
  have hp:=le_iSup (fun j:Fin l=>partialTest G (padFamily m j)) ⟨i.val,lt_of_lt_of_le i.isLt h⟩
  rw [pad_at m h i] at hp
  exact hp

theorem pad_two {k l:ℕ} (m:Fin k→PartialSetting V) (h:twoFamily m):
    twoFamily (padFamily (l:=l) m) := by
  intro v
  obtain ⟨a,b,hab⟩:=h v
  refine ⟨a,b,?_⟩
  intro i t hi
  unfold padFamily at hi
  split at hi
  · exact hab _ t hi
  · contradiction

theorem iSup_fin2_eq {A:Type*} [CompleteLattice A] (f:Fin 2→A):
    (⨆ i,f i)=f 0⊔f 1 := by
  apply le_antisymm
  · apply iSup_le
    intro i
    fin_cases i
    · exact le_sup_left
    · exact le_sup_right
  · exact sup_le (le_iSup f 0) (le_iSup f 1)

theorem coverN_ge3 (G:SimpleGraph V)
    (hno:∀ a b,partialTest G a⊔partialTest G b≠⊤) (k:ℕ) (h:coverN G k):
    3≤k := by
  by_contra hn
  have hk:k≤2:=by omega
  obtain ⟨m,hm⟩:=h
  have hp:=pad_cover G m hk hm
  rw [iSup_fin2_eq] at hp
  exact hno _ _ hp

theorem twoCoverN_ge4 (G:SimpleGraph V)
    (hno:∀ a b c,PartialTwoBasis a b c→¬PartialCovers G a b c) (k:ℕ) (h:twoCoverN G k):
    4≤k := by
  by_contra hn
  have hk:k≤3:=by omega
  obtain ⟨m,hm,ht⟩:=h
  have hp:=pad_cover G m hk hm
  have hpt:=pad_two (l:=3) m ht
  rw [iSup_fin_three] at hp
  apply hno (padFamily (l:=3) m 0) (padFamily (l:=3) m 1) (padFamily (l:=3) m 2) _ hp
  intro v
  obtain ⟨a,b,hab⟩:=hpt v
  refine ⟨a,b,?_⟩
  intro t ht'
  rcases ht' with h0|h1|h2
  · exact hab 0 t h0
  · exact hab 1 t h1
  · exact hab 2 t h2

theorem cover_number_separation (G:SimpleGraph V)
    (h3:∃a b c,PartialCovers G a b c)
    (h2:∀a b,partialTest G a⊔partialTest G b≠⊤)
    (hno:∀a b c,PartialTwoBasis a b c→¬PartialCovers G a b c):
    localCoverNumber G=3 ∧ 4≤localTwoCoverNumber G := by
  obtain ⟨a,b,c,ha⟩:=h3
  have hN:coverN G 3:=cover3_of_triple G a b c ha
  have h1:localCoverNumber G≤3:=Nat.sInf_le hN
  have hM:coverN G (localCoverNumber G):=by
    exact Nat.sInf_mem (s:={k|coverN G k}) ⟨3,hN⟩
  have h3':3≤localCoverNumber G:=coverN_ge3 G h2 _ hM
  have hTwo:twoCoverN G (localTwoCoverNumber G):=by
    exact Nat.sInf_mem (s:={k|twoCoverN G k}) ⟨_,twoCover_exists G⟩
  exact ⟨le_antisymm h1 h3',twoCoverN_ge4 G hno _ hTwo⟩

variable {d:ℕ}
theorem numbers_from_event_bounds (hd:24000000≤d)
    (hP:∀i T,Nat.card {O:DotIso (Site d) // badProjection O i T}≤2^(projectionExp d))
    (hB:∀m i j,Nat.card {O:DotIso (Site d) // BalancedEvent O m i j}≤2^(balancedExp d)):
    ∃ G:SimpleGraph (Site d),localCoverNumber G=3 ∧ 4≤localTwoCoverNumber G := by
  obtain ⟨G,h3,h2,hno⟩:=partial_graph_from_event_bounds hd hP hB
  exact ⟨G,cover_number_separation G h3 h2 hno⟩

#print axioms numbers_from_event_bounds
end
end QuantumCover
