module
public import TDSource
public import TDLeafFinal
public import TDGraffiti299
public import TDFourCycle
public import TDMultipleCycle

@[expose] public section
namespace TotalAnnihilation

universe u

theorem desormeaux_haynes_henning_conjecture {V:Type u} [hF:Fintype V] [hL:LinearOrder V]
    (G:SimpleGraph V) [hAdj:DecidableRel G.Adj] (hc:G.Connected) (hn:2≤Fintype.card V):
    simpleTD G≤simpleAnn G+1 :=
  simple_from_vizing (fun S E d h hd hmax=>bounded_vizing S E d h hd hmax) G hc hn

#print axioms desormeaux_haynes_henning_conjecture
end TotalAnnihilation
