module
public import PhaseGeneral
public import BatchInit
public import QuantumPhase
@[expose] public section
namespace MassProduction
noncomputable section
open QuantumGate

def phaseCircle {m:ℕ} (f:(Fin m→Bool)→ℂ) (hf:∀x,Complex.normSq (f x)=1)
    (v:Fin (DSize m)):Circle :=
  ⟨f (valueWord v),mem_sphere_zero_iff_norm.2 (by
    have h:=hf (valueWord v)
    rw [Complex.normSq_eq_norm_sq] at h
    nlinarith [norm_nonneg (f (valueWord v))])⟩

def phasePairs {m:ℕ} (f:Fin (DSize m)→Circle) :
    List ((DataWire m ⊕ AncillaWire m) × ℂ) :=
  (List.ofFn (fun v:Fin (DSize m) =>
    List.ofFn (fun j:Fin (m+1) =>
      ((dataAncillaEquiv m).symm (.reg true (leftIndex (DSize m) v) j.val),
       (((phaseRatioAt f v)^(2^j.val):Circle):ℂ))))).flatten

def batchPhaseGates {m:ℕ} (f:Fin (DSize m)→Circle):List (Gate (DataWire m⊕AncillaWire m)) :=
  .one ((dataAncillaEquiv m).symm (.flag 0))
    (scalarMat ((phaseConstantAt (Nat.two_pow_pos m) f:Circle):ℂ)) ::
    phaseList (phasePairs f)

def phaseWeight {m:ℕ} (f:Fin (DSize m)→Circle) (s:DataWire m⊕AncillaWire m→Bool):ℂ :=
  ((phaseConstantAt (Nat.two_pow_pos m) f:Circle):ℂ) *
  ∏ v:Fin (DSize m),∏ j:Fin (m+1),
    if s ((dataAncillaEquiv m).symm (.reg true (leftIndex (DSize m) v) j.val))
    then (((phaseRatioAt f v)^(2^j.val):Circle):ℂ) else 1

theorem phasePairs_eval {m:ℕ} (f:Fin (DSize m)→Circle) (s:DataWire m⊕AncillaWire m→Bool) :
    ((phasePairs f).map (fun q=>if s q.1 then q.2 else 1)).prod =
    ∏ v:Fin (DSize m),∏ j:Fin (m+1),
     if s ((dataAncillaEquiv m).symm (.reg true (leftIndex (DSize m) v) j.val))
     then (((phaseRatioAt f v)^(2^j.val):Circle):ℂ) else 1 := by
  unfold phasePairs
  rw [List.map_flatten,List.prod_flatten]
  simp only [Function.comp_apply,List.map_ofFn,List.prod_ofFn]

theorem batchPhase_eval {m:ℕ} (f:Fin (DSize m)→Circle) (ψ:State (DataWire m⊕AncillaWire m)):
    eval (batchPhaseGates f) ψ = fun s=>phaseWeight f s * ψ s := by
  rw [batchPhaseGates,eval,scalar_gate_eval,phaseList_eval]
  funext s
  rw [phasePairs_eval,phaseWeight]
  ring

theorem batchPhase_cost {m:ℕ} (f:Fin (DSize m)→Circle):
    cost (batchPhaseGates f)=0 := by
  change 0+cost (phaseList (phasePairs f))=0
  simp [phaseList_cost]

theorem phasePairs_norm {m:ℕ} (f:Fin (DSize m)→Circle) (p:(DataWire m⊕AncillaWire m)× ℂ)
    (hp:p∈phasePairs f):Complex.normSq p.2=1 := by
  unfold phasePairs at hp
  obtain ⟨L,hL,hp⟩:=List.mem_flatten.mp hp
  obtain ⟨v,rfl⟩:=List.mem_ofFn.mp hL
  obtain ⟨j,rfl⟩:=List.mem_ofFn.mp hp
  exact Circle.normSq_coe _

theorem batchPhase_valid {m:ℕ} (f:Fin (DSize m)→Circle):
    ∀ g∈batchPhaseGates f,g.valid := by
  intro g hg
  rw [batchPhaseGates,List.mem_cons] at hg
  rcases hg with rfl|hg
  · exact scalarMat_valid _ (Circle.normSq_coe _)
  · obtain ⟨p,hp,rfl⟩:=List.mem_map.mp hg
    exact phaseMat_valid _ (phasePairs_norm f p hp)

theorem phaseWeight_positions {m:ℕ} (f:Fin (DSize m)→Circle)
    (s:DataWire m⊕AncillaWire m→Bool)
    (z:Fin (RSize m)→ℕ) (hz:∀i,z i<2^(m+1))
    (hs:∀i j,s ((dataAncillaEquiv m).symm (.reg true i j))=(z i).testBit j):
    phaseWeight f s =
      ((phaseConstantAt (Nat.two_pow_pos m) f *
        ∏ v:Fin (DSize m),phaseRatioAt f v ^ z (leftIndex (DSize m) v):Circle):ℂ) := by
  unfold phaseWeight
  rw [Circle.coe_mul]
  congr 1
  change _ = Circle.coeHom _
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro v hv
  simp only [hs]
  calc
    _ = Circle.coeHom (∏ j:Fin (m+1),if (z (leftIndex (DSize m) v)).testBit j.val then
      (phaseRatioAt f v)^(2^j.val) else 1) := by
      rw [map_prod]
      apply Finset.prod_congr rfl
      intro j hj
      split <;> rfl
    _ = _ := by rw [prod_bit_pow _ _ _ (hz _)]

#print axioms phaseWeight_positions
end
end MassProduction
