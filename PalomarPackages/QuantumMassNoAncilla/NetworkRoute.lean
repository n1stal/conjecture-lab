module
public import NetworkWire
@[expose] public section
namespace MassProduction
open RevBitGates

def batchState {n:ℕ} (x z:Fin n→ℕ) (f:ℕ→Bool):BState n
  | .reg false i j=>Nat.testBit (x i) j
  | .reg true i j=>Nat.testBit (z i) j
  | .carry _=>false
  | .flag j=>f j

theorem valueReg_key {n:ℕ} (w:ℕ) (x z:Fin n→ℕ) (f:ℕ→Bool) (i:Fin n) (h:x i<2^w):
    valueReg w false (batchState x z f) i=x i := testBit_value _ _ h

def routeStep {n:ℕ} (w:ℕ) (p:Fin n×Fin n) (k:ℕ):List (Gate (BatchWire n)) :=
  compareGate w p k ++ swapRegs false p k w

theorem routeStep_cost {n:ℕ} (w:ℕ) (p:Fin n×Fin n) (k:ℕ):
    cost (routeStep w p k)=60*w+1 := by simp [routeStep];omega

theorem routeStep_good {n:ℕ} (w:ℕ) (p:Fin n×Fin n) (hp:p.1≠p.2) (k:ℕ):
    ∀ g∈routeStep w p k,g.good := by
  intro g hg
  rcases List.mem_append.mp hg with h|h
  · exact compareGate_good w p hp k g h
  · exact swapRegs_good false p hp k w g h

def stepFlags {n:ℕ} (p:Fin n×Fin n) (x:Fin n→ℕ) (k:ℕ) (f:ℕ→Bool):ℕ→Bool :=
  Function.update f k (decide (x p.2<x p.1))

theorem routeStep_compare {n:ℕ} (w:ℕ) (p:Fin n×Fin n) (hp:p.1≠p.2)
    (k:ℕ) (x z:Fin n→ℕ) (f:ℕ→Bool) (hx:∀i,x i<2^w) (hf:f k=false):
    run (compareGate w p k) (batchState x z f)=batchState x z (stepFlags p x k f) := by
  rw [compareGate_eval w p hp k _ (fun _=>rfl),valueReg_key _ _ _ _ _ (hx _),valueReg_key _ _ _ _ _ (hx _)]
  funext t
  cases t with
  | reg a i j=>cases a <;> simp [batchState]
  | carry j=>simp [batchState]
  | flag j=>by_cases h:j=k <;> simp [batchState,stepFlags,h,hf]

theorem keySwap_step {n:ℕ} (w:ℕ) (p:Fin n×Fin n) (hp:p.1≠p.2)
    (k:ℕ) (x z:Fin n→ℕ) (f:ℕ→Bool) (hx:∀i,x i<2^w)
    (hf:f k=decide (x p.2<x p.1)):
    run (swapRegs false p k w) (batchState x z f)=batchState (comparator p x) z f := by
  rw [swapRegs_eval false p hp]
  funext t
  cases t with
  | flag j=>rfl
  | carry j=>rfl
  | reg b i j=>
    cases b
    · by_cases hc:x p.2<x p.1
      · by_cases hj:j<w
        · simp [swapAction,batchState,comparator,hf,hc,hj]
        · have h1:x i<2^j:=lt_of_lt_of_le (hx i) (Nat.pow_le_pow_right (by decide) (by omega))
          have h2:x (Equiv.swap p.1 p.2 i)<2^j:=lt_of_lt_of_le (hx _) (Nat.pow_le_pow_right (by decide) (by omega))
          simp [swapAction,batchState,comparator,hf,hc,hj,Nat.testBit_lt_two_pow h1,Nat.testBit_lt_two_pow h2]
      · simp [swapAction,batchState,comparator,hf,hc]
    · rfl

theorem routeStep_eval {n:ℕ} (w:ℕ) (p:Fin n×Fin n) (hp:p.1≠p.2)
    (k:ℕ) (x z:Fin n→ℕ) (f:ℕ→Bool) (hx:∀i,x i<2^w) (hf:f k=false):
    run (routeStep w p k) (batchState x z f)=batchState (comparator p x) z (stepFlags p x k f) := by
  rw [routeStep,RevBitGates.run_append,routeStep_compare w p hp k x z f hx hf]
  exact keySwap_step w p hp k x z _ hx (Function.update_self _ _ _)

theorem payloadSwap_step {n:ℕ} (w:ℕ) (p:Fin n×Fin n) (hp:p.1≠p.2)
    (k:ℕ) (x z:Fin n→ℕ) (f:ℕ→Bool) (hz:∀i,z i<2^w)
    (u:Fin n→ℕ) (hf:f k=decide (u p.2<u p.1)):
    run (swapRegs true p k w) (batchState x z f)=batchState x (z ∘ cmpPerm p u) f := by
  rw [swapRegs_eval true p hp]
  funext t
  cases t with
  | flag j=>rfl
  | carry j=>rfl
  | reg b i j=>
    cases b
    · rfl
    · by_cases hc:u p.2<u p.1
      · by_cases hj:j<w
        · simp [swapAction,batchState,cmpPerm,hf,hc,hj]
        · have h1:z i<2^j:=lt_of_lt_of_le (hz i) (Nat.pow_le_pow_right (by decide) (by omega))
          have h2:z (Equiv.swap p.1 p.2 i)<2^j:=lt_of_lt_of_le (hz _) (Nat.pow_le_pow_right (by decide) (by omega))
          simp [swapAction,batchState,cmpPerm,hf,hc,hj,Nat.testBit_lt_two_pow h1,Nat.testBit_lt_two_pow h2]
      · simp [swapAction,batchState,cmpPerm,hf,hc]

def route {n:ℕ} (w:ℕ):Network n→ℕ→List (Gate (BatchWire n))
  | [],_=>[]
  | p::ps,k=>routeStep w p k ++ route w ps (k+1)

def payloadBack {n:ℕ} (w:ℕ):Network n→ℕ→List (Gate (BatchWire n))
  | [],_=>[]
  | p::ps,k=>payloadBack w ps (k+1) ++ swapRegs true p k w

theorem route_cost {n:ℕ} (w:ℕ) (N:Network n) (k:ℕ):
    cost (route w N k)=(60*w+1)*N.length := by
  induction N generalizing k with
  | nil=>simp [route]
  | cons p ps ih=>rw [route,cost_append,routeStep_cost,ih,List.length_cons,Nat.mul_succ,Nat.add_comm]

theorem payloadBack_cost {n:ℕ} (w:ℕ) (N:Network n) (k:ℕ):
    cost (payloadBack w N k)=10*w*N.length := by
  induction N generalizing k with
  | nil=>simp [payloadBack]
  | cons p ps ih=>rw [payloadBack,cost_append,ih,swapRegs_cost,List.length_cons,Nat.mul_succ]

theorem route_good {n:ℕ} (w:ℕ) (N:Network n) (hN:∀ p∈N,p.1≠p.2) (k:ℕ):
    ∀ g∈route w N k,g.good := by
  induction N generalizing k with
  | nil=>simp [route]
  | cons p ps ih=>
    intro g hg
    rcases List.mem_append.mp hg with h|h
    · exact routeStep_good w p (hN p (by simp)) k g h
    · exact ih (fun p hp => hN p (by simp [hp])) (k+1) g h

theorem payloadBack_good {n:ℕ} (w:ℕ) (N:Network n) (hN:∀ p∈N,p.1≠p.2) (k:ℕ):
    ∀ g∈payloadBack w N k,g.good := by
  induction N generalizing k with
  | nil=>simp [payloadBack]
  | cons p ps ih=>
    intro g hg
    rcases List.mem_append.mp hg with h|h
    · exact ih (fun p hp => hN p (by simp [hp])) (k+1) g h
    · exact swapRegs_good true p (hN p (by simp)) k w g h

def finalFlags {n:ℕ}:Network n→(Fin n→ℕ)→ℕ→(ℕ→Bool)→ℕ→Bool
  | [],_,_,f=>f
  | p::ps,x,k,f=>finalFlags ps (comparator p x) (k+1) (stepFlags p x k f)

theorem finalFlags_past {n:ℕ} (N:Network n) (x:Fin n→ℕ) (k:ℕ) (f:ℕ→Bool)
    (j:ℕ) (hj:j<k):finalFlags N x k f j=f j := by
  induction N generalizing x k f with
  | nil=>rfl
  | cons p ps ih=>
    rw [finalFlags,ih _ _ _ (by omega),stepFlags,Function.update_of_ne (by omega)]

theorem cmpPerm_symm {n:ℕ} (p:Fin n×Fin n) (x:Fin n→ℕ):
    (cmpPerm p x).symm=cmpPerm p x := by unfold cmpPerm;split <;> simp

theorem route_eval {n:ℕ} (w:ℕ) (N:Network n) (hN:∀ p∈N,p.1≠p.2) (k:ℕ)
    (x z:Fin n→ℕ) (f:ℕ→Bool) (hx:∀i,x i<2^w)
    (hf:∀j≥k,f j=false):
    run (route w N k) (batchState x z f)=batchState (runNet N x) z (finalFlags N x k f) := by
  induction N generalizing k x f with
  | nil=>rfl
  | cons p ps ih=>
    rw [route,RevBitGates.run_append,routeStep_eval w p (hN p (by simp)) k x z f hx (hf k le_rfl)]
    have hxc:∀i,comparator p x i<2^w:=by rw [comparator_eq_perm];intro i;exact hx _
    have hfc:∀j≥k+1,stepFlags p x k f j=false:=by
      intro j hj
      rw [stepFlags,Function.update_of_ne (by omega)]
      exact hf j (by omega)
    rw [ih (fun p hp=>hN p (by simp [hp])) _ _ _ hxc hfc]
    rfl

theorem payloadBack_eval {n:ℕ} (w:ℕ) (N:Network n) (hN:∀ p∈N,p.1≠p.2) (k:ℕ)
    (x y z:Fin n→ℕ) (f:ℕ→Bool) (hz:∀i,z i<2^w):
    run (payloadBack w N k) (batchState y z (finalFlags N x k f)) =
      batchState y (z ∘ (netPerm N x).symm) (finalFlags N x k f) := by
  induction N generalizing k x f z with
  | nil=>rfl
  | cons p ps ih=>
    rw [payloadBack,RevBitGates.run_append,finalFlags]
    rw [ih (fun p hp=>hN p (by simp [hp])) _ _ _ _ hz]
    have hzr:∀i,(z ∘ (netPerm ps (comparator p x)).symm) i<2^w:=fun i=>hz _
    have hf':finalFlags ps (comparator p x) (k+1) (stepFlags p x k f) k=decide (x p.2<x p.1):=by
      rw [finalFlags_past _ _ _ _ _ (by omega),stepFlags,Function.update_self]
    rw [payloadSwap_step w p (hN p (by simp)) _ _ _ _ hzr x hf',netPerm,Equiv.symm_trans,cmpPerm_symm]
    rfl

def routeRanks {n:ℕ} (w:ℕ) (N:Network n):List (Gate (BatchWire n)) :=
  route w N 0 ++ payloadBack w N 0

theorem routeRanks_cost {n:ℕ} (w:ℕ) (N:Network n):
    cost (routeRanks w N)=(70*w+1)*N.length := by
  rw [routeRanks,cost_append,route_cost,payloadBack_cost]
  ring

theorem routeRanks_good {n:ℕ} (w:ℕ) (N:Network n) (hN:∀ p∈N,p.1≠p.2):
    ∀ g∈routeRanks w N,g.good := by
  intro g hg
  rcases List.mem_append.mp hg with h|h
  · exact route_good w N hN 0 g h
  · exact payloadBack_good w N hN 0 g h

theorem routeRanks_eval {n:ℕ} (w:ℕ) (N:Network n) (hN:∀ p∈N,p.1≠p.2)
    (x:Fin n→ℕ) (hx:∀i,x i<2^w) (hn:n≤2^w):
    run (routeRanks w N) (batchState x (fun i=>i.val) (fun _=>false)) =
      batchState (runNet N x) (fun i=>(netPerm N x).symm i |>.val) (finalFlags N x 0 (fun _=>false)) := by
  rw [routeRanks,RevBitGates.run_append,route_eval w N hN _ _ _ _ hx (by simp)]
  exact payloadBack_eval w N hN _ _ _ _ _ (fun i=>lt_of_lt_of_le i.isLt hn)

#print axioms routeRanks_eval
end MassProduction
