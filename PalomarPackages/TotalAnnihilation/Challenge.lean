module
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Max

@[expose] public section
namespace TotalAnnihilation
open Finset
set_option linter.unusedSectionVars false

variable {V : Type*} [hF:Fintype V] [hL:LinearOrder V]

noncomputable def simpleTD (G:SimpleGraph V):ℕ:=
  sInf {n|∃D:Finset V,(∀v,∃u∈D,G.Adj v u)∧D.card=n}

noncomputable def simpleAnn (G:SimpleGraph V)[hAdj:DecidableRel G.Adj]:ℕ:=by
  classical
  exact ((univ : Finset V).powerset.filter
    (fun A=>∑v∈A,G.degree v≤G.edgeFinset.card)).sup Finset.card

universe u

theorem desormeaux_haynes_henning_conjecture {V:Type u} [hF:Fintype V] [hL:LinearOrder V]
    (G:SimpleGraph V) [hAdj:DecidableRel G.Adj] (hc:G.Connected) (hn:2≤Fintype.card V):
    simpleTD G≤simpleAnn G+1 := by sorry

theorem graffiti299_simple {V:Type u} [hF:Fintype V] [hL:LinearOrder V] (G:SimpleGraph V)
    [hAdj:DecidableRel G.Adj](hc:G.Connected)(hn:3≤Fintype.card V) :
    simpleTD G ≤ simpleAnn G+((univ:Finset V).filter fun v=>G.degree v=2).card := by sorry

universe v

def fourNext (i:Fin 4):Fin 4 := ⟨(i.val+1)%4,Nat.mod_lt _ (Nat.zero_lt_succ 3)⟩

noncomputable def simpleHasFourCycle {V:Type v}(G:SimpleGraph V):Prop:=
  ∃f:Fin 4→V,Function.Injective f∧∀i,G.Adj (f i) (f (fourNext i))

noncomputable def simpleC4FreeCharacteristic {V:Type v}(G:SimpleGraph V):ℕ:=by
  classical
  exact if simpleHasFourCycle G then 0 else 1

theorem graffiti298_simple {V:Type u} [hF:Fintype V] [hL:LinearOrder V] (G:SimpleGraph V)
    [hAdj:DecidableRel G.Adj](hc:G.Connected)(hn:3≤Fintype.card V):
    simpleTD G≤simpleAnn G+simpleC4FreeCharacteristic G := by sorry

end TotalAnnihilation
