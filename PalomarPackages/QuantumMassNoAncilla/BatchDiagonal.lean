module
public import BatchPhaseData
public import QuantumCompile
public import BatchCompile
@[expose] public section
namespace MassProduction
noncomputable section

theorem record_size (m:ℕ):2^(m+1)=RSize m:=by rw [pow_succ];ring

def batchNet (m:ℕ):Network (RSize m) :=
  liftNet (castIndex (record_size m)) (sortNet (m+1))

theorem batchNet_distinct (m:ℕ):∀p∈batchNet m,p.1≠p.2:=by
  intro p hp
  obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hp
  exact (castIndex_inj (record_size m)).ne (sort_distinct (m+1) q hq)

theorem batchNet_sorted (m:ℕ) (x:Fin (RSize m)→ℕ):Monotone (runNet (batchNet m) x) := by
  have hm:=sort_sorted (m+1) (x ∘ castIndex (record_size m))
  rw [← runNet_lift _ (castIndex_inj (record_size m))] at hm
  intro i j hij
  exact hm (show castIndex (record_size m).symm i≤castIndex (record_size m).symm j from hij)

theorem batchNet_length (m:ℕ):(batchNet m).length≤(m+1)*(m+1)*2^(m+1):=by
  rw [batchNet,liftNet_length]
  exact sort_length (m+1)

def rawRanks (m:ℕ):List (RevBitGates.Gate (BatchWire (RSize m))) :=
  initFlip m ++ routeRanks (m+1) (batchNet m)

def batchRev (m:ℕ):List (RevBitGates.Gate (DataWire m⊕AncillaWire m)) :=
  (rawRanks m).map (RevBitGates.Gate.rename (dataAncillaEquiv m).symm)

theorem rawRanks_good (m:ℕ):∀g∈rawRanks m,g.good:=by
  intro g hg
  rcases List.mem_append.mp hg with h|h
  · exact initFlip_good m g h
  · exact routeRanks_good _ _ (batchNet_distinct m) g h

theorem batchRev_good (m:ℕ):∀g∈batchRev m,g.good:=by
  intro g hg
  obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hg
  exact RevBitGates.Gate.rename_good (dataAncillaEquiv m).symm.injective _ (rawRanks_good m q hq)

theorem batchRev_cost (m:ℕ):RevBitGates.cost (batchRev m)≤(70*(m+1)+1)*((m+1)*(m+1)*2^(m+1)):=by
  rw [batchRev,RevBitGates.rename_cost,rawRanks,RevBitGates.cost_append,initFlip_cost,zero_add,routeRanks_cost]
  exact Nat.mul_le_mul_left _ (batchNet_length m)

def revPerm {W:Type} [DecidableEq W] (gs:List (RevBitGates.Gate W)) (hg:∀g∈gs,g.good) :
    (W→Bool) ≃ (W→Bool) where
  toFun := RevBitGates.run gs
  invFun := RevBitGates.run gs.reverse
  left_inv := RevBitGates.reverse_run gs hg
  right_inv := by
    intro s
    have h:=RevBitGates.reverse_run gs.reverse (by intro g h;exact hg g (by simpa using h)) s
    simpa using h

theorem batchRev_eval (m:ℕ) (x:DataWire m→Bool) :
    RevBitGates.run (batchRev m) (QuantumGate.joinZero x) ∘ (dataAncillaEquiv m).symm =
      batchState (runNet (batchNet m) (keys (inputValues x)))
        (fun i=>(netPerm (batchNet m) (keys (inputValues x))).symm i |>.val)
        (finalFlags (batchNet m) (keys (inputValues x)) 0 (fun _=>false)) := by
  rw [batchRev,RevBitGates.rename_run (dataAncillaEquiv m).symm.injective,rawRanks,RevBitGates.run_append]
  change RevBitGates.run (routeRanks _ _) (RevBitGates.run (initFlip m) (cleanDataBits x))=_
  rw [prepared_initial,routeRanks_eval _ _ (batchNet_distinct m) _ (keys_bound _) (by rw [record_size])]

theorem phase_batchRev (m:ℕ) (f:(Fin m→Bool)→ℂ) (hf:∀x,Complex.normSq (f x)=1)
    (x:DataWire m→Bool) :
    phaseWeight (phaseCircle f hf)
      (revPerm (batchRev m) (batchRev_good m) (QuantumGate.joinZero x)) =
      ∏ i:Fin (DSize m),f (inputWord x i) := by
  let σ:=netPerm (batchNet m) (keys (inputValues x))
  have hs:Monotone (keys (inputValues x) ∘ σ) := by
    rw [← runNet_eq_perm]
    exact batchNet_sorted m _
  have hz:∀i:Fin (RSize m),(σ.symm i).val<2^(m+1):=by
    intro i
    rw [record_size]
    exact (σ.symm i).isLt
  have he:=batchRev_eval m x
  have hp:∀i:Fin (RSize m),∀j:ℕ,
      revPerm (batchRev m) (batchRev_good m) (QuantumGate.joinZero x)
        ((dataAncillaEquiv m).symm (.reg true i j)) =
        (σ.symm i).val.testBit j := by
    intro i j
    exact congrFun he (.reg true i j)
  rw [phaseWeight_positions _ _ (fun i=>(σ.symm i).val) hz hp]
  have h:=phase_sorted_ranks_at (Nat.two_pow_pos m) (phaseCircle f hf) (inputValues x) σ hs
  rw [← h]
  change Circle.coeHom (∏ i:Fin (DSize m), phaseCircle f hf (inputValues x i))=_
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro i hi
  change f (valueWord (wordValue (inputWord x i)))=_
  exact congrArg f ((wordEquiv m).left_inv (inputWord x i))

theorem batchRev_cost_bound (m:ℕ):2*RevBitGates.cost (batchRev m)≤284*2^m*(m+1)^3:=by
  have h:=batchRev_cost m
  have hh:70*(m+1)+1≤71*(m+1):=by omega
  calc
    _ ≤ 2*((70*(m+1)+1)*((m+1)*(m+1)*2^(m+1))):=Nat.mul_le_mul_left _ h
    _ ≤ 2*((71*(m+1))*((m+1)*(m+1)*2^(m+1))):=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hh)
    _ = _ := by rw [pow_succ];ring

theorem diagonal_bound (m:ℕ) :
    QuantumGate.DiagonalBound (2^m) m (284*2^m*(m+1)^3) (AncillaWire m) := by
  classical
  intro f hf
  let gs:=batchRev m
  let phases:=batchPhaseGates (phaseCircle f hf)
  let forward:=QuantumPrimitive.compile gs
  let backward:=QuantumPrimitive.compile gs.reverse
  have hg:∀g∈gs,g.good:=batchRev_good m
  have hgr:∀g∈gs.reverse,g.good:=by intro g h;exact hg g (List.mem_reverse.mp h)
  let hp:=revPerm gs hg
  refine ⟨forward++phases++backward,?_,?_,?_⟩
  · intro g h
    rcases List.mem_append.mp h with h|h
    · rcases List.mem_append.mp h with h|h
      · exact QuantumPrimitive.compile_valid gs hg g h
      · exact batchPhase_valid _ g h
    · exact QuantumPrimitive.compile_valid gs.reverse hgr g h
  · rw [QuantumGate.cost_append,QuantumGate.cost_append]
    have h1:=QuantumPrimitive.compile_cost gs
    have h2:=QuantumPrimitive.compile_cost gs.reverse
    rw [RevBitGates.cost_reverse] at h2
    have h0:QuantumGate.cost phases=0:=batchPhase_cost _
    have h3:=batchRev_cost_bound m
    change QuantumGate.cost forward≤RevBitGates.cost gs at h1
    change QuantumGate.cost backward≤RevBitGates.cost gs at h2
    change 2*RevBitGates.cost gs≤284*2^m*(m+1)^3 at h3
    change QuantumGate.cost forward + QuantumGate.cost phases + QuantumGate.cost backward≤_
    omega
  · apply QuantumGate.clean_phase_sandwich forward backward phases hp (phaseWeight (phaseCircle f hf)) (fun x=>∏i:Fin (DSize m),f (inputWord x i))
    · intro p
      funext x
      exact QuantumPrimitive.compile_eval gs hg p x
    · intro p
      funext x
      rw [show backward=QuantumPrimitive.compile gs.reverse from rfl,QuantumPrimitive.compile_eval _ hgr _ _,List.reverse_reverse]
      rfl
    · intro p
      exact batchPhase_eval _ p
    · exact phase_batchRev m f hf

#print axioms diagonal_bound
end
end MassProduction
