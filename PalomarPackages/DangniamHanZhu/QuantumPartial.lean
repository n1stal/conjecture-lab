module
public import QuantumExistence
@[expose] public section
namespace QuantumCover
noncomputable section
open Finset LinearMap
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
universe u
variable {V:Type u} [fV:Fintype V] [dV:DecidableEq V]

abbrev PartialSetting (V:Type u) := V→Option (Fin 3)

def inactive (m:PartialSetting V):Finset V := univ.filter fun v=>m v=none

def fillDefault (m:PartialSetting V):Setting V := fun v=>(m v).getD axisZero

-- At inactive sites the stabilizer must be identity (both binary components
-- vanish). At active sites precisely the selected Pauli axis is allowed.
def partialTest (G:SimpleGraph V) (m:PartialSetting V):Submodule K (Vec V) :=
  graphTest G (fillDefault m)⊓supportSpace (inactive m)ᶜ⊓
    (supportSpace (inactive m)ᶜ).comap (graphAction G)

def IsExtension (m:PartialSetting V) (c:Setting V):Prop :=
  ∀ v t,m v=some t→c v=t

theorem partial_extend_mono (G:SimpleGraph V) (m:PartialSetting V)
    (c:Setting V) (h:IsExtension m c) : partialTest G m≤graphTest G c := by
  intro x hx
  change x∈(graphTest G (fillDefault m)⊓supportSpace (inactive m)ᶜ) ∧
    graphAction G x∈supportSpace (inactive m)ᶜ at hx
  apply (mem_pairTest _ _ _ _).2
  intro v
  cases hm:m v with
  | none=>
    have hv:v∉(inactive m)ᶜ:=by simp [inactive,hm]
    have hxv: x v=0:=(mem_supportSpace _ _).1 hx.1.2 v hv
    have hzv:graphAction G x v=0:=(mem_supportSpace _ _).1 hx.2 v hv
    change axis (c v) (x v) (graphAction G x v)=0
    simp [axis,hxv,hzv]
  | some t=>
    have hv:=h v t hm
    have htest: x∈graphTest G (fillDefault m):=hx.1.1
    have he:fillDefault m v=t:=by simp [fillDefault,hm]
    have hh:axis (fillDefault m v) (x v) (graphAction G x v)=0:=
      (mem_pairTest _ _ _ _).1 htest v
    change axis (c v) (x v) (graphAction G x v)=0
    rwa [he,←hv] at hh

def allComplete (m:Setting V):PartialSetting V:=fun v=>some (m v)

theorem partialTest_complete (G:SimpleGraph V) (m:Setting V):
    partialTest G (allComplete m)=graphTest G m := by
  apply le_antisymm
  · apply partial_extend_mono
    intro v t h
    simpa [allComplete] using h
  · intro x hx
    change x∈(graphTest G (fillDefault (allComplete m))⊓supportSpace (inactive (allComplete m))ᶜ) ∧
      graphAction G x∈supportSpace (inactive (allComplete m))ᶜ
    have he:inactive (allComplete m)=∅:=by ext v;simp [inactive,allComplete]
    have htop:supportSpace (univ:Finset V)=⊤:=by
      ext x
      simp [mem_supportSpace]
    rw [he,compl_empty,htop]
    exact ⟨⟨hx,Submodule.mem_top⟩,Submodule.mem_top⟩

def PartialTwoBasis (a b c:PartialSetting V):Prop :=
  ∀ v,∃ i j:Fin 3,∀ t,a v=some t ∨ b v=some t ∨ c v=some t→t=i∨t=j

def PartialCovers (G:SimpleGraph V) (a b c:PartialSetting V):Prop :=
  partialTest G a⊔partialTest G b⊔partialTest G c=⊤

def twoBasisGeneric (a b c:Setting V):Prop :=
  ∀v,a v=b v∨a v=c v∨b v=c v

theorem complete_two_partial (a b c:PartialSetting V) (h:PartialTwoBasis a b c):
    ∃ A B C:Setting V,IsExtension a A ∧ IsExtension b B ∧ IsExtension c C ∧ twoBasisGeneric A B C := by
  classical
  let i:V→Fin 3:=fun v=>Classical.choose (h v)
  let j:V→Fin 3:=fun v=>Classical.choose (Classical.choose_spec (h v))
  have hij:∀v t,a v=some t∨b v=some t∨c v=some t→t=i v∨t=j v:=
    fun v=>Classical.choose_spec (Classical.choose_spec (h v))
  let A:Setting V:=fun v=>(a v).getD (i v)
  let B:Setting V:=fun v=>(b v).getD (i v)
  let C:Setting V:=fun v=>(c v).getD (i v)
  refine ⟨A,B,C,?_,?_,?_,?_⟩
  · intro v t h;simp [A,h]
  · intro v t h;simp [B,h]
  · intro v t h;simp [C,h]
  · intro v
    have hA:A v=i v∨A v=j v:=by
      cases ha:a v with
      | none=>simp [A,ha]
      | some t=>simpa [A,ha] using hij v t (Or.inl ha)
    have hB:B v=i v∨B v=j v:=by
      cases hb:b v with
      | none=>simp [B,hb]
      | some t=>simpa [B,hb] using hij v t (Or.inr (Or.inl hb))
    have hC:C v=i v∨C v=j v:=by
      cases hc:c v with
      | none=>simp [C,hc]
      | some t=>simpa [C,hc] using hij v t (Or.inr (Or.inr hc))
    rcases hA with hA|hA <;> rcases hB with hB|hB <;> rcases hC with hC|hC
    all_goals simp [hA,hB,hC]

theorem no_partial_two_cover (G:SimpleGraph V)
    (h:∀ a b c,twoBasisGeneric a b c→¬graphCovers G a b c):
    ∀ a b c,PartialTwoBasis a b c→¬PartialCovers G a b c := by
  intro a b c ht hc
  obtain ⟨A,B,C,hA,hB,hC,hTwo⟩:=complete_two_partial a b c ht
  apply h A B C hTwo
  unfold graphCovers PartialCovers at *
  apply top_unique
  rw [←hc]
  exact sup_le_sup (sup_le_sup (partial_extend_mono G a A hA)
    (partial_extend_mono G b B hB)) (partial_extend_mono G c C hC)

theorem partial_duplicate_two (a b:PartialSetting V):PartialTwoBasis a b b := by
  intro v
  refine ⟨(a v).getD 0,(b v).getD 0,?_⟩
  intro t h
  rcases h with h|h|h
  · exact Or.inl (by simp [h])
  · exact Or.inr (by simp [h])
  · exact Or.inr (by simp [h])

theorem no_partial_two_settings (G:SimpleGraph V)
    (h:∀ a b c,PartialTwoBasis a b c→¬PartialCovers G a b c):
    ∀ a b,partialTest G a⊔partialTest G b≠⊤ := by
  intro a b hab
  apply h a b b (partial_duplicate_two a b)
  unfold PartialCovers
  rwa [sup_assoc,sup_idem]

variable {d:ℕ}
theorem partial_graph_from_event_bounds (hd:24000000≤d)
    (hP:∀i T,Nat.card {O:DotIso (Site d) // badProjection O i T}≤2^(projectionExp d))
    (hB:∀m i j,Nat.card {O:DotIso (Site d) // BalancedEvent O m i j}≤2^(balancedExp d)):
    ∃ G:SimpleGraph (Site d), (∃ a b c,PartialCovers G a b c) ∧
      (∀ a b,partialTest G a⊔partialTest G b≠⊤) ∧
      ∀ a b c,PartialTwoBasis a b c→¬PartialCovers G a b c := by
  obtain ⟨G,⟨a,b,c,habc⟩,hno⟩:=graph_from_event_bounds hd hP hB
  have hn:=no_partial_two_cover G hno
  refine ⟨G,⟨allComplete a,allComplete b,allComplete c,?_⟩,no_partial_two_settings G hn,hn⟩
  unfold PartialCovers
  rw [partialTest_complete,partialTest_complete,partialTest_complete]
  exact habc

#print axioms partial_graph_from_event_bounds
end
end QuantumCover
