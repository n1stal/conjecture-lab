module
public import PhaseTelescoping
public import BitEncoding
public import RevBitSwap
@[expose] public section
namespace MassProduction
open RevBitGates

theorem merge_distinct (k:ℕ) : ∀ p∈mergeNet k,p.1≠p.2 := by
  induction k with
  | zero => simp [mergeNet]
  | succ k ih =>
    intro p hp
    simp only [mergeNet,List.mem_append] at hp
    rcases hp with (hp|hp)|hp
    · obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hp
      exact (even_inj _).ne ((castIndex_inj _).ne (ih q hq))
    · obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hp
      exact (odd_inj _).ne ((castIndex_inj _).ne (ih q hq))
    · obtain ⟨i,_,rfl⟩:=List.mem_map.mp hp
      intro he
      have hh:=congrArg Fin.val he
      change 2*i.val+1=2*i.val+2 at hh
      omega

theorem sort_distinct (k:ℕ) : ∀ p∈sortNet k,p.1≠p.2 := by
  induction k with
  | zero => simp [sortNet]
  | succ k ih =>
    intro p hp
    simp only [sortNet,List.mem_append] at hp
    rcases hp with (hp|hp)|hp
    · obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hp
      exact (castIndex_inj (show 2*2^k=2^(k+1) by rw [pow_succ];omega)).ne ((left_inj _).ne (ih q hq))
    · obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hp
      exact (castIndex_inj (show 2*2^k=2^(k+1) by rw [pow_succ];omega)).ne ((right_inj _).ne (ih q hq))
    · obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hp
      exact (castIndex_inj (show 2*2^k=2^(k+1) by rw [pow_succ];omega)).ne (merge_distinct k q hq)

inductive BatchWire (n:ℕ)
  | reg (payload:Bool) (i:Fin n) (j:ℕ)
  | carry (j:ℕ)
  | flag (j:ℕ)
deriving DecidableEq

abbrev BState (n:ℕ):=BatchWire n→Bool

def compareWire {n:ℕ} (p:Fin n×Fin n) (k:ℕ):RevBitGates.Wire→BatchWire n
  | .a j=>.reg false p.1 j
  | .b j=>.reg false p.2 j
  | .carry j=>.carry j
  | .flag=>.flag k

theorem compareWire_inj {n:ℕ} (p:Fin n×Fin n) (hp:p.1≠p.2) (k:ℕ):
    Function.Injective (compareWire p k) := by
  intro a b h
  cases a <;> cases b <;> simp_all [compareWire,Ne.symm hp]

def compareGate {n:ℕ} (w:ℕ) (p:Fin n×Fin n) (k:ℕ):List (Gate (BatchWire n)) :=
  (comparison w).map (Gate.rename (compareWire p k))

theorem compareGate_good {n:ℕ} (w:ℕ) (p:Fin n×Fin n) (hp:p.1≠p.2) (k:ℕ):
    ∀ g∈compareGate w p k,g.good := by
  intro g hg
  obtain ⟨h,hh,rfl⟩:=List.mem_map.mp hg
  exact Gate.rename_good (compareWire_inj p hp k) h (comparison_good w h hh)

@[simp] theorem compareGate_cost {n:ℕ} (w:ℕ) (p:Fin n×Fin n) (k:ℕ):
    cost (compareGate w p k)=50*w+1 := by simp [compareGate,comparison_cost]

def valueReg {n:ℕ} (w:ℕ) (b:Bool) (s:BState n) (i:Fin n):ℕ :=
  keyValue (fun j=>s (.reg b i j)) w

theorem compareGate_eval {n:ℕ} (w:ℕ) (p:Fin n×Fin n) (hp:p.1≠p.2) (k:ℕ)
    (s:BState n) (hc:∀j,s (.carry j)=false):
    run (compareGate w p k) s =
      Function.update s (.flag k) (s (.flag k) ^^ decide (valueReg w false s p.2<valueReg w false s p.1)) := by
  let a:ℕ→Bool:=fun j=> s (.reg false p.1 j)
  let b:ℕ→Bool:=fun j=> s (.reg false p.2 j)
  have hs:s ∘ compareWire p k=init a b (s (.flag k)) := by
    funext t
    cases t <;> simp [compareWire,init,a,b,hc]
  have he:=rename_run (compareWire_inj p hp k) (comparison w) s
  rw [hs,comparison_eval] at he
  funext t
  by_cases ht:t∈Set.range (compareWire p k)
  · obtain ⟨v,rfl⟩:=ht
    have hv:=congrFun he v
    cases v with
    | a i => simpa [compareGate,compareWire,init,a,b,valueReg] using hv
    | b i => simpa [compareGate,compareWire,init,a,b,valueReg] using hv
    | carry i => simpa [compareGate,compareWire,init,a,b,valueReg,hc] using hv
    | flag =>
      simp [compareGate,compareWire,init,a,b,valueReg] at hv ⊢
      exact hv
  · have hh:=rename_untouched (compareWire p k) (comparison w) s t (by intro i h;exact ht ⟨i,h.symm⟩)
    rw [compareGate,hh]
    exact (Function.update_of_ne (show t≠BatchWire.flag k from fun h=>ht ⟨.flag,h.symm⟩) _ _).symm

def swapRegs {n:ℕ} (b:Bool) (p:Fin n×Fin n) (k:ℕ):ℕ→List (Gate (BatchWire n))
  | 0=>[]
  | w+1=> swapRegs b p k w ++ cswap (.flag k) (.reg b p.1 w) (.reg b p.2 w)

@[simp] theorem swapRegs_cost {n:ℕ} (b:Bool) (p:Fin n×Fin n) (k w:ℕ):
    cost (swapRegs b p k w)=10*w := by
  induction w with
  | zero=>rfl
  | succ w ih=>rw [swapRegs,cost_append,ih,cswap_cost];omega

theorem swapRegs_good {n:ℕ} (b:Bool) (p:Fin n×Fin n) (hp:p.1≠p.2) (k w:ℕ):
    ∀ g∈swapRegs b p k w,g.good := by
  induction w with
  | zero=>simp [swapRegs]
  | succ w ih=>
    intro g hg
    rw [swapRegs,List.mem_append] at hg
    exact hg.elim (ih g) (cswap_good _ _ _ (by simp) (by simp) (by simpa using hp) g)

def swapAction {n:ℕ} (b:Bool) (p:Fin n×Fin n) (k w:ℕ) (s:BState n):BState n
  | .reg c i j=> if b=c ∧ j<w ∧ s (.flag k) then s (.reg c (Equiv.swap p.1 p.2 i) j) else s (.reg c i j)
  | .flag j=>s (.flag j)
  | .carry j=>s (.carry j)

theorem swapRegs_eval {n:ℕ} (b:Bool) (p:Fin n×Fin n) (hp:p.1≠p.2)
    (k w:ℕ) (s:BState n):run (swapRegs b p k w) s=swapAction b p k w s := by
  induction w with
  | zero=>funext t;cases t <;> simp [swapRegs,swapAction]
  | succ w ih=>
    rw [swapRegs,RevBitGates.run_append,ih,cswap_eval _ _ _ (by simp) (by simp) (by simpa using hp)]
    funext t
    cases t with
    | flag j=>cases hflag:s (.flag k) <;> simp [swapAction,hflag]
    | carry j=>cases hflag:s (.flag k) <;> simp [swapAction,hflag]
    | reg c i j=>
      by_cases hflag:s (.flag k)=true
      · simp only [swapAction,hflag,ite_true,and_true]
        by_cases hc:b=c
        · subst c
          by_cases hj:j=w
          · subst j
            by_cases hi:i=p.1
            · subst i; simp [hp]
            · by_cases hi':i=p.2
              · subst i; simp
              · simp [Function.update,hi,hi',Equiv.swap_apply_of_ne_of_ne hi hi',swapAction]
          · have hrel:j<w+1 ↔ j<w:=by omega
            simp [Function.update,hj,hrel,swapAction,hflag]
        · simp [Function.update,Ne.symm hc,hc,swapAction]
      · have hf:s (.flag k)=false:=by cases hh:s (.flag k) <;> simp_all
        simp [swapAction,hf]

#print axioms swapRegs_eval
end MassProduction
